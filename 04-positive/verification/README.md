# Graviterra · Local verification record

The independent specifications in Challenge.lean contain intentional statement holes. The proof modules reached through Solution.lean use the three permitted Lean axioms or a subset. The two modules compile in separate environments.

- [Inputs](source.sha256) records the files checked before and after the run. [Build plan](plan.txt) identifies the local proof modules.
- [Comparator](report.json) records dependency resolution, both builds, both exports, statement comparison, the axiom check and the three kernel results. [Effective configuration](local.json) supplies the two local checker paths. The root configuration is portable. Replace `@LEAN_BIN@` with the matching toolchain binary directory.
- [Bounded build and Comparator log](standard.log) includes the tool hashes, process group memory cap and peak. [Replay](checker.log) records a separate leanchecker invocation on each local module and Solution. Its dependency cache was retained.

The run used the toolchain pinned in lean-toolchain. The sandboxed command was `lake comparator --config "$protected_config" --json`. Reproduction requires rebuilding in a separate working copy, configuring matching external kernels and observing local build safety controls. No Palomar registration, external review or publication follows from a local comparison.

The 25 December 2026 run selected the ten erasure results in [targets.txt](targets.txt). Both local modules were rebuilt with the dependency cache retained. Separate Lean replay checked both modules and Solution. Five positive-length results in [Proof.lean](../TetraStereo/Proof.lean) remain supporting lemmas. The [earlier comparison](https://github.com/graviterra/reconstruction-proofs/tree/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/verification) selected all fifteen.

The published logs replace machine directories with `@LEAN_BIN@` and `@RUN@` and omit local job identifiers. The raw report digest in the build log was `42132407eb6caee3e7afbfc2e8c08ac8e1848f5bd48be24f0c7a6ed4fa5beb4b`. Use the package manifest to check the public copy.
