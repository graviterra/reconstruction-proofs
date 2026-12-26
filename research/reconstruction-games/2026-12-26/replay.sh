#!/bin/bash
set -euo pipefail
export LC_ALL=C
[[ $# = 2 ]]
lane=$1
out=$(realpath "$2")
cd "$lane"
sha256sum TetraStereo/*.lean lakefile.lean lean-toolchain lake-manifest.json >"$out/sources.sha256"
sha256sum .lake/build/lib/lean/TetraStereo/*.olean .lake/build/lib/lean/TetraStereo/*.olean.server .lake/build/lib/lean/TetraStereo/*.olean.private >"$out/objects.sha256"
export LEAN_NUM_THREADS=1
systemd-run --user --scope --expand-environment=no -p MemoryMax=6G -p MemorySwapMax=0 bash -eu -c '
g=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
test "$(cat "$g/memory.max")" = 6442450944
test "$(cat "$g/memory.swap.max")" = 0
echo "enforced $(cat "$g/memory.max") bytes, swap $(cat "$g/memory.swap.max")"
mapfile -t mods < <(sed -n "s/^  \\(TetraStereo\\.[A-Za-z0-9_]*\\)$/\\1/p" plan)
test "${#mods[@]}" -gt 0
date -u
lake env leanchecker -v TetraStereo

date -u' >"$out/checker.log" 2>&1
sed -n 's/^  \(TetraStereo\..*\)$/\1/p' plan | LC_ALL=C sort >"$out/requested.list"
sed -n 's/^replaying //p' "$out/checker.log" | LC_ALL=C sort >"$out/observed.list"
cmp "$out/requested.list" "$out/observed.list"
test "$(wc -l <"$out/requested.list")" = "$(LC_ALL=C sort -u "$out/requested.list" | wc -l)"
cp plan "$out/"
sha256sum --quiet -c "$out/sources.sha256"
sha256sum --quiet -c "$out/objects.sha256"
for ext in .lean .olean .olean.server .olean.private;do
  if [[ "$ext" == .lean ]];then dir=TetraStereo;else dir=.lake/build/lib/lean/TetraStereo;fi
  for src in "$dir"/*"$ext";do
    s=${src##*/}; echo "TetraStereo.${s%"$ext"}"
  done | LC_ALL=C sort | cmp - "$out/requested.list"
done
printf '%s\n' 'Plan, source, object components and LeanChecker trace agree. Hashes stable.' >"$out/verified.txt"
cat "$out/checker.log" | tail -3

