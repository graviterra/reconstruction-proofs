# Graviterra · Local verification record

The independent specifications in Challenge.lean contain intentional statement holes. The proof modules reached through Solution.lean use the three permitted Lean axioms or a subset. The two modules compile in separate environments.

- [Inputs](source.sha256) records the files checked before and after the run. [Build plan](plan.txt) identifies the local proof modules.
- [Comparator](report.json) records dependency resolution, both builds, both exports, statement comparison, the axiom check and the three kernel results. [Effective configuration](local.json) supplies the two local checker paths. The root configuration is portable. The local paths belong to the original machine.
- [Bounded build and Comparator log](standard.log) includes the tool hashes, process group memory cap and peak. [Replay](checker.log) records a separate leanchecker invocation on each local module and Solution. Its dependency cache was retained.

The run used the toolchain pinned in lean-toolchain. The sandboxed command was `lake comparator --config "$w/effective.json" --json`. The effective configuration is preserved as [local.json](local.json). Reproduction requires rebuilding in a separate working copy, configuring matching external kernels and observing local build safety controls. No Palomar registration, external review or publication follows from a local comparison.


The [port inventory](modules.csv) describes the original archive. For this run use [the dependency plan](plan.txt) and [the checker log](checker.log).
