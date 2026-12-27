# Kernel axiom audit

Lean reported dependencies for 20 distinct declarations in 20 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 5.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `J1J2NeelLRO.theorem_1_1_gaussian_domination` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `J1J2NeelLRO.theorem_1_1_infrared_bound` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `J1J2NeelLRO.theorem_1_1_reflection_positivity` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `J1J2NeelLRO.theorem_1_1_setting` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `J1J2NeelLRO.theorem_1_1_unique_ground_state` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `J1J2NeelLRO.theorem_1_2_bernstein_certificate` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `J1J2NeelLRO.theorem_1_2_continuum_limit` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `J1J2NeelLRO.theorem_1_2_finite_torus_bound` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `J1J2NeelLRO.theorem_1_2_geometric_remainder` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `J1J2NeelLRO.theorem_1_2_hat_profile` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `J1J2NeelLRO.theorem_1_2_interpolation_constants` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `J1J2NeelLRO.theorem_1_2_inverse_energy_integral` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `J1J2NeelLRO.theorem_1_2_laplace_reflection_positivity` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `J1J2NeelLRO.theorem_1_3_diagonal_ferromagnetism` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `J1J2NeelLRO.theorem_1_3_ground_state_signs` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `J1J2NeelLRO.theorem_1_3_near_linear_sign_loss` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `J1J2NeelLRO.theorem_1_3_strict_local_signs` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `J1J2NeelLRO.theorem_1_4_neel_order` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `J1J2NeelLRO.theorem_3_by_3_anchor` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `J1J2NeelLRO.theorem_energy_ceilings` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
