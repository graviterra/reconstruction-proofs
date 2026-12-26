#!/bin/bash
set -euo pipefail
export LC_ALL=C
export LEAN_NUM_THREADS=1
base=$(dirname "$(realpath "$0")")
src=$base/lean
h=$base/verification/tools/build_lean_project_bounded.py
cache=$(realpath "${1:?pass path to a populated .lake/packages directory matching lean/lake-manifest.json}")
test -f "$cache/mathlib/lakefile.lean"
check_packages() {
  local name rev actual
  jq -er '.packages[] | [.name,.rev] | @tsv' "$src/lake-manifest.json" |
  while read -r name rev;do
    [[ $name =~ ^[[:alnum:]_-]+$ && $rev =~ ^[0-9a-f]{40}$ ]]
    actual=$(git -C "$cache/$name" rev-parse HEAD)
    test "$actual" = "$rev" || { echo "Unexpected dependency revision for $name" >&2; return 1; }
    printf '%s\t%s\n' "$name" "$actual"
  done
}
check_packages
(cd "$base"; sha256sum --quiet -c SHA256SUMS)
lane=$(mktemp -d "${TMPDIR:-/tmp}/graviterra-audit-XXXXXXXX")
echo "Fresh lane $lane"
cd "$lane"
mkdir -p .lake TetraStereo evidence
git init -q
ln -s "$cache" .lake/packages
cp "$src"/{lakefile.lean,lean-toolchain,lake-manifest.json} .
args=()
for path in "$src"/TetraStereo/*.lean;do
 mod=$(basename "$path" .lean)
 [[ $mod =~ ^[A-Za-z0-9_]+$ ]]
 cp "$src/TetraStereo/$mod.lean" "TetraStereo/"
 args+=(--module "TetraStereo.$mod")
done
git add -- TetraStereo
python3 -B "$h" --project-root . --check "${args[@]}" > plan
head -3 plan
systemd-run --user --scope --expand-environment=no -p MemoryMax=6G -p MemorySwapMax=0 bash -eu -c '
g=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
test "$(cat "$g/memory.max")" = 6442450944
test "$(cat "$g/memory.swap.max")" = 0
echo "enforced $(cat "$g/memory.max") bytes, swap $(cat "$g/memory.swap.max")"
h=$1; shift
python3 -B "$h" --project-root . --check "$@" | cmp - plan
python3 -B "$h" --project-root . "$@"
' bash "$h" "${args[@]}" |& tee evidence/build.log
bash "$base/replay.sh" "$lane" "$lane/evidence"
cmp "$base/evidence/release/sources.sha256" evidence/sources.sha256
cmp "$base/evidence/release/requested.list" evidence/observed.list
grep 'Graviterra audit complete' evidence/build.log
cat evidence/verified.txt
