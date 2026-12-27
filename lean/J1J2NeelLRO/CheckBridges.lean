-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import J1J2NeelLRO.MainTheorems
public import J1J2NeelLRO.Witness.NormalForm
public import J1J2NeelLRO.Strip.RoundedCert

/-!
# End-to-end theorems from the finite computer checks

The three compared theorems `theorem_energy_ceilings`, `theorem_1_3_diagonal_ferromagnetism`, and
`theorem_1_4_neel_order` in `MainTheorems.lean` directly take the rounded strip checks
(`RoundedRotatedStrip`, `RoundedNarrowStrip`) and the normal-form coupled witness
(`NormalFormCoupledWitness`). This module keeps the explicit aliases `*_of_rounded` and `*_of_checks`.
-/

public section

namespace J1J2NeelLRO

/-- Alias for `theorem_energy_ceilings` (energy ceilings from the rounded strip checks). -/
theorem theorem_energy_ceilings_of_rounded :
    (RoundedRotatedStrip → IsEnergyCeiling (-0.6679209412) 0.4061558609) ∧
    (RoundedRotatedStrip → IsEnergyCeiling (-0.6679122292) 0.4061696555) ∧
    (RoundedNarrowStrip → IsEnergyCeiling (-0.6649709172) 0.3965521250) :=
  theorem_energy_ceilings

/-- Alias for `theorem_1_3_diagonal_ferromagnetism` (Theorem 1.3 (3) from the rounded strip checks). -/
theorem theorem_1_3_diagonal_ferromagnetism_of_rounded
    (h512 : RoundedNarrowStrip) (h3072 : RoundedRotatedStrip) :
    (∃ c > (1 / 1500 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ g : ℝ, 0 ≤ g → g ≤ 1 / 3 →
      c ≤ (groundMean (hamiltonian L g) (spin 0 (0, 0) * spin 0 (1, 1))).re) ∧
    (∃ c > (1 / 30 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ g : ℝ, 0 ≤ g → g ≤ 0.1045 →
      c ≤ (groundMean (hamiltonian L g) (spin 0 (0, 0) * spin 0 (1, 1))).re) ∧
    (∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ g : ℝ, 0 ≤ g → g ≤ 0.10 →
      energyDefect (groundState L g) ≤ 0.2981 * g) :=
  theorem_1_3_diagonal_ferromagnetism h512 h3072

/-- Alias for `theorem_1_4_neel_order` (Theorem 1.4 from the normal-form dual check and rounded strip check). -/
theorem theorem_1_4_neel_order_of_checks
    (hW : NormalFormCoupledWitness) (h3072 : RoundedRotatedStrip) :
    (∀ g : ℝ, 0 ≤ g →
      (g ≤ 1 / 50000 → NeelOrderAbove g (7.6554 / 10 ^ 5)) ∧ (g ≤ 1 / 25000 → NeelOrderAbove g (3.1841 / 10 ^ 5)) ∧
      (g ≤ 1 / 20000 → NeelOrderAbove g (9.476 / 10 ^ 6)) ∧ (g ≤ 54 / 1000000 → NeelOrderAbove g (5.29 / 10 ^ 7))) ∧
    (∀ g : ℝ, 0 ≤ g →
      (g ≤ 1 / 50000 → NeelOrderAbove g (6.2482 / 10 ^ 5)) ∧ (g ≤ 1 / 25000 → NeelOrderAbove g (1.7769 / 10 ^ 5)) ∧
      (g ≤ 47 / 1000000 → NeelOrderAbove g (2.11 / 10 ^ 6))) :=
  theorem_1_4_neel_order hW h3072

end J1J2NeelLRO
