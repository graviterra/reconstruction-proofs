# Graviterra · The least determining budget and decoding from any full clique

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

The first budget R with a strict win and a full span of winning directions at every true profile exists for every irredundant basis. The least determining budget lies between R and 2R. Any full clique at R gives linear equations with unique solutions recovering the list, even against shorter competitors. With spare capacity the determining budget equals the largest minimum cost among the required facet normals and strict wins.

Sections 8–9. Exact budget characterization, arbitrary-clique decoder, factor-two inequality and minimum costs under spare capacity.

The capacity-k theorem uses indexed lists and recovers equality up to permutation. The spare-capacity theorem uses finite sets and matches all future observations. The panel includes the zero vector whose value is zero for all nonempty lists. Each facet cost is minimized over integral representatives, and every minimizer is proved primitive. The earlier sharp family is separate.

## Named statements

- [Graviterra.Budgets.full_iff](TetraStereo/BudgetRank.lean)
- [Graviterra.Budgets.rank_necessary](TetraStereo/BudgetRank.lean)
- [Graviterra.Budgets.eventual_ready](TetraStereo/BudgetRank.lean)
- [Graviterra.Budgets.joint_equality](TetraStereo/Clique.lean)
- [Graviterra.Budgets.has_clique](TetraStereo/Clique.lean)
- [Graviterra.Budgets.clique_assignment](TetraStereo/Clique.lean)
- [Graviterra.Budgets.decode_any](TetraStereo/Clique.lean)
- [Graviterra.Budgets.doubled_suffices](TetraStereo/Clique.lean)
- [Graviterra.Budgets.least_budgets](TetraStereo/Clique.lean)
- [Graviterra.Budgets.primitive_minimum](TetraStereo/Spare.lean)
- [Graviterra.Budgets.prices_finite](TetraStereo/Spare.lean)
- [Graviterra.Budgets.spare_at](TetraStereo/Spare.lean)
- [Graviterra.Budgets.spare_budget](TetraStereo/Spare.lean)

See [Challenge](Challenge.lean), the [solution imports](Solution.lean) and [metadata](formalization.yaml). No registration or external review is claimed.
