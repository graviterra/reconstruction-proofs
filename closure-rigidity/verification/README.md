# Graviterra · Verification record

On 25 December 2026 the local run rebuilt all 29 project modules in a fresh directory with the pinned dependency cache retained. The [plan](plan.txt) came from a bounded build precheck. The build and Comparator ran in an 8 GiB aggregate memory scope. A separate 5 GiB scope replayed all 29 modules and `Solution` one at a time with `leanchecker -v`. Both scopes disabled swap.

- [Source manifest](source.sha256) pins the proof sources, challenge, configuration, toolchain and Lake files. Run `sha256sum -c verification/source.sha256` from the project root. The outer [package manifest](../SHA256SUMS) also covers guides and evidence.
- [Comparator report](report.json) records sandboxed acceptance, statement comparison, the axiom check and three successful kernel reports. [Build log](standard.log) contains the tool digests. [Replay log](checker.log) records all 30 replay successes.
- [Selected targets](targets.txt) and [source links](../THEOREMS.md) identify 93 declarations. The axiom allowlist is `propext`, `Classical.choice` and `Quot.sound`. Con-Ron accepted 11,209 exported declarations. Its diagnostic records a dependency-order adjustment for `Nat.mul._f` and `Nat.mul`.
- Each `sorry` in [Challenge](../Challenge.lean) is a statement-only Comparator placeholder. The report consequently contains 93 challenge warnings. [Solution](../Solution.lean) imports only the proof modules, with no placeholders, new axioms or native decision shortcuts. The solution build emitted no warnings. A separate source review compared the 67 definition, structure and abbreviation headers and bodies used in the challenge. They are not counted as additional Comparator targets.

## Reproduction

Use the [pinned toolchain](../lean-toolchain) and [dependency manifest](../lake-manifest.json) in an isolated checkout. The local run used `lake comparator --config "$config" --json` with the [effective configuration](effective.json) set to the matching Nanoda and Con-Ron executables. Replace `@LEAN_BIN@` with their installation directory. Keep all statement names and the axiom list unchanged. The [portable configuration](../comparator.json) follows the other projects' Nanoda convention. To repeat the additional replay, use the project's compiled import path, run `leanchecker -v` once per module in [plan order](plan.txt), then repeat for `Solution`. Enforce an aggregate process-tree memory limit and check the plan before building.

The public evidence substitutes `@LEAN_BIN@` and `@RUN@` for machine-local directories and omits systemd job identifiers. The raw report's SHA-256 was `9af0aa64d57890a6269230b0c08538b7c2296b7754227cac74baa7bb3bbf4133`. The corresponding line in the build log refers to the raw report. Use the package manifest for the public copy. Checker outcomes, selected declarations and tool digests are unchanged.

This is a local Comparator and Lean replay. The build precheck in this directory concerns the module plan. The formal record does not establish historical priority, editorial acceptance or an independent review of the prose.
