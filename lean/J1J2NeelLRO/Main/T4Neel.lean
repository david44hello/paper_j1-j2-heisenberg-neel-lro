-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Witness.Limit
public import J1J2NeelLRO.Strip.Ceiling
public import J1J2NeelLRO.Defs
import all J1J2NeelLRO.Witness.Limit

/-!
# Theorem 1.4
-/

public section

open Filter

namespace J1J2NeelLRO

/-- `orderNumerator` decreases in `g`. -/
private theorem orderNumerator_anti {g b : ℝ} (hg : 0 ≤ g) (hgb : g ≤ b) (hb : b < 1 / 2) : orderNumerator b ≤ orderNumerator g := by
  have hb0 : 0 ≤ b := hg.trans hgb
  have h1 : 2 * g * 0.018905342 / (1 - 2 * g) ≤ 2 * b * 0.018905342 / (1 - 2 * b) := by
    apply div_le_div₀ (by positivity) (by nlinarith) (by linarith) (by linarith)
  have h2 : g ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hg hgb 2
  have h3 : g ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hg hgb 3
  have h4 : g ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hg hgb 4
  have h5 : g ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hg hgb 5
  unfold orderNumerator
  linarith

/-- One row of the table for the ceiling of the witness itself. -/
private theorem rotated_row (hW : CoupledWitness) (hE : IsEnergyCeiling (-0.6679209412) 0.4061558609) {g b c : ℝ} (hg : 0 ≤ g)
    (hgb : g ≤ b) (hb : b ≤ 1 / 5000) (hc : 0 ≤ c) (h : 1.000002 * c < orderNumerator b) : NeelOrderAbove g c := by
  refine neelOrder_of_ceiling hW hE hg (hgb.trans hb) (Δ := 0) ?_ hc ?_
  · norm_num
  · rw [sub_zero]
    exact h.trans_le (orderNumerator_anti hg hgb (by linarith))

/-- One row of the table for the ordinary averaged ceiling. -/
private theorem averaged_row (hW : CoupledWitness) (hE : IsEnergyCeiling (-0.6679122292) 0.4061696555) {g b c : ℝ} (hg : 0 ≤ g)
    (hgb : g ≤ b) (hb : b ≤ 1 / 5000) (hc : 0 ≤ c)
    (h : 1.000002 * c < orderNumerator b - (1.615 + b * 4.962) * (0.0000087120 + 0.0000137946 * b)) : NeelOrderAbove g c := by
  have hb0 : 0 ≤ b := hg.trans hgb
  refine neelOrder_of_ceiling hW hE hg (hgb.trans hb) (Δ := (1.615 + b * 4.962) * (0.0000087120 + 0.0000137946 * b)) ?_ hc ?_
  · apply mul_le_mul (by linarith) (max_le (by positivity) (by linarith)) (le_max_left _ _) (by positivity)
  · exact h.trans_le (sub_le_sub_right (orderNumerator_anti hg hgb (by linarith)) _)

/-- The proof of `theorem_1_4_neel_order`, see `MainTheorems.lean`. -/
theorem theorem_1_4_neel_order_proof (hW : CoupledWitness) :
    (RotatedStrip → ∀ g : ℝ, 0 ≤ g →
      (g ≤ 1 / 50000 → NeelOrderAbove g (7.6554 / 10 ^ 5)) ∧ (g ≤ 1 / 25000 → NeelOrderAbove g (3.1841 / 10 ^ 5)) ∧
      (g ≤ 1 / 20000 → NeelOrderAbove g (9.476 / 10 ^ 6)) ∧ (g ≤ 54 / 1000000 → NeelOrderAbove g (5.29 / 10 ^ 7))) ∧
    (AveragedStrip → ∀ g : ℝ, 0 ≤ g →
      (g ≤ 1 / 50000 → NeelOrderAbove g (6.2482 / 10 ^ 5)) ∧ (g ≤ 1 / 25000 → NeelOrderAbove g (1.7769 / 10 ^ 5)) ∧
      (g ≤ 47 / 1000000 → NeelOrderAbove g (2.11 / 10 ^ 6))) := by
  refine ⟨fun hS g hg => ?_, fun hS g hg => ?_⟩
  · have hE := theorem_energy_ceilings_proof.1 hS
    exact ⟨fun h => rotated_row hW hE hg h (by norm_num) (by norm_num) (by norm_num [orderNumerator]), fun h => rotated_row hW hE hg h (by norm_num) (by norm_num) (by norm_num [orderNumerator]),
      fun h => rotated_row hW hE hg h (by norm_num) (by norm_num) (by norm_num [orderNumerator]), fun h => rotated_row hW hE hg h (by norm_num) (by norm_num) (by norm_num [orderNumerator])⟩
  · have hE := theorem_energy_ceilings_proof.2.1 hS
    exact ⟨fun h => averaged_row hW hE hg h (by norm_num) (by norm_num) (by norm_num [orderNumerator]), fun h => averaged_row hW hE hg h (by norm_num) (by norm_num) (by norm_num [orderNumerator]),
      fun h => averaged_row hW hE hg h (by norm_num) (by norm_num) (by norm_num [orderNumerator])⟩

end J1J2NeelLRO
