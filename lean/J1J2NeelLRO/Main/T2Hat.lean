-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Defs

/-!
# Theorem 1.2 (3): hat averages
-/

public section

open Matrix Finset Filter
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {g : ℝ}

/-- Hat functions are nonnegative. -/
private theorem hat_nonneg_aux {K : ℕ} (τ : Fin K → ℝ) (j : Fin K) (x : ℝ) :
    0 ≤ hat τ j x := by
  unfold hat
  exact le_max_left _ _

/-- Each hat function is continuous, including at the outer knots. -/
private theorem hat_continuous_aux {K : ℕ} (τ : Fin K → ℝ) (j : Fin K) :
    Continuous (hat τ j) := by
  unfold hat
  split_ifs <;> fun_prop

/-- A hat function has value one at its own knot. -/
private theorem hat_at_own_knot_aux {K : ℕ} (τ : Fin K → ℝ)
    (hτ : StrictMono τ) (j : Fin K) :
    hat τ j (τ j) = 1 := by
  have hleft :
      (if h : 0 < j.val then
        (τ j - τ ⟨j.val - 1, by omega⟩) /
          (τ j - τ ⟨j.val - 1, by omega⟩)
      else 1) = (1 : ℝ) := by
    split_ifs with hj
    · apply div_self
      apply ne_of_gt
      apply sub_pos.mpr
      apply hτ
      change j.val - 1 < j.val
      omega
    · rfl
  have hright :
      (if h : j.val + 1 < K then
        (τ ⟨j.val + 1, h⟩ - τ j) /
          (τ ⟨j.val + 1, h⟩ - τ j)
      else 1) = (1 : ℝ) := by
    split_ifs with hj
    · apply div_self
      apply ne_of_gt
      apply sub_pos.mpr
      apply hτ
      change j.val < j.val + 1
      omega
    · rfl
  unfold hat
  rw [hleft, hright]
  norm_num

/-- A hat vanishes to the left of its preceding knot. -/
private theorem hat_vanishes_left_aux {K : ℕ} (τ : Fin K → ℝ)
    (hτ : StrictMono τ) (j : Fin K) (hj : 0 < j.val) (x : ℝ)
    (hx : x ≤ τ ⟨j.val - 1, by omega⟩) :
    hat τ j x = 0 := by
  have hd : 0 ≤ τ j - τ ⟨j.val - 1, by omega⟩ := by
    apply sub_nonneg.mpr
    apply hτ.monotone
    change j.val - 1 ≤ j.val
    omega
  unfold hat
  rw [dif_pos hj]
  apply max_eq_left
  exact le_trans (min_le_left _ _)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hd)

/-- A hat vanishes to the right of its following knot. -/
private theorem hat_vanishes_right_aux {K : ℕ} (τ : Fin K → ℝ)
    (hτ : StrictMono τ) (j : Fin K) (hj : j.val + 1 < K) (x : ℝ)
    (hx : τ ⟨j.val + 1, hj⟩ ≤ x) :
    hat τ j x = 0 := by
  have hd : 0 ≤ τ ⟨j.val + 1, hj⟩ - τ j := by
    apply sub_nonneg.mpr
    apply hτ.monotone
    change j.val ≤ j.val + 1
    omega
  unfold hat
  rw [dif_pos hj]
  apply max_eq_left
  exact le_trans (min_le_right _ _)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hd)

/-- The values of the hats at the knots form the identity matrix. -/
private theorem hat_at_knot_aux {K : ℕ} (τ : Fin K → ℝ)
    (hτ : StrictMono τ) (i j : Fin K) :
    hat τ j (τ i) = if j = i then 1 else 0 := by
  by_cases hji : j = i
  · subst j
    simpa using hat_at_own_knot_aux τ hτ i
  · rw [if_neg hji]
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · have hj : j.val + 1 < K := by
        have hval : j.val < i.val := hlt
        have hi : i.val < K := i.isLt
        omega
      apply hat_vanishes_right_aux τ hτ j hj (τ i)
      apply hτ.monotone
      change j.val + 1 ≤ i.val
      have hval : j.val < i.val := hlt
      omega
    · have hj : 0 < j.val := by
        have hval : i.val < j.val := hgt
        omega
      apply hat_vanishes_left_aux τ hτ j hj (τ i)
      apply hτ.monotone
      change i.val ≤ j.val - 1
      have hval : i.val < j.val := hgt
      omega

/-- On a knot interval, only its two endpoint hats contribute. -/
private theorem hat_segment_aux {K : ℕ} (τ : Fin K → ℝ)
    (hτ : StrictMono τ) (i : ℕ) (hi : i + 1 < K)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (j : Fin K) :
    hat τ j ((1 - x) * τ ⟨i, by omega⟩ + x * τ ⟨i + 1, hi⟩) =
      (if j = ⟨i, by omega⟩ then 1 - x else 0) +
        (if j = ⟨i + 1, hi⟩ then x else 0) := by
  let a : Fin K := ⟨i, by omega⟩
  let b : Fin K := ⟨i + 1, hi⟩
  let t : ℝ := (1 - x) * τ a + x * τ b
  have hab : a < b := by
    change i < i + 1
    omega
  have hτab : τ a < τ b := hτ hab
  have hd : 0 < τ b - τ a := sub_pos.mpr hτab
  have ht_lower : τ a ≤ t := by
    dsimp only [t]
    nlinarith [mul_nonneg hx.1 hd.le]
  have ht_upper : t ≤ τ b := by
    dsimp only [t]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) hd.le]
  change hat τ j t =
    (if j = a then 1 - x else 0) + (if j = b then x else 0)
  by_cases hja : j = a
  · subst j
    rw [if_pos rfl, if_neg (ne_of_lt hab), add_zero]
    have hquot : (τ b - t) / (τ b - τ a) = 1 - x := by
      apply (div_eq_iff (ne_of_gt hd)).2
      dsimp only [t]
      ring
    have hleft :
        1 - x ≤
          (if h : 0 < a.val then
            (t - τ ⟨a.val - 1, by omega⟩) /
              (τ a - τ ⟨a.val - 1, by omega⟩)
          else 1) := by
      split_ifs with ha
      · have hden : 0 < τ a - τ ⟨a.val - 1, by omega⟩ := by
          apply sub_pos.mpr
          apply hτ
          change a.val - 1 < a.val
          omega
        have hratio :
            1 ≤ (t - τ ⟨a.val - 1, by omega⟩) /
              (τ a - τ ⟨a.val - 1, by omega⟩) := by
          apply (le_div_iff₀ hden).2
          linarith
        linarith [hx.1]
      · linarith [hx.1]
    unfold hat
    rw [dif_pos (show a.val + 1 < K from hi)]
    change max 0 (min _ ((τ b - t) / (τ b - τ a))) = 1 - x
    rw [hquot, min_eq_right hleft, max_eq_right (sub_nonneg.mpr hx.2)]
  · by_cases hjb : j = b
    · subst j
      rw [if_neg (ne_of_gt hab), if_pos rfl, zero_add]
      have hquot : (t - τ a) / (τ b - τ a) = x := by
        apply (div_eq_iff (ne_of_gt hd)).2
        dsimp only [t]
        ring
      have hright :
          x ≤
            (if h : b.val + 1 < K then
              (τ ⟨b.val + 1, h⟩ - t) /
                (τ ⟨b.val + 1, h⟩ - τ b)
            else 1) := by
        split_ifs with hb
        · have hden : 0 < τ ⟨b.val + 1, hb⟩ - τ b := by
            apply sub_pos.mpr
            apply hτ
            change b.val < b.val + 1
            omega
          have hratio :
              1 ≤ (τ ⟨b.val + 1, hb⟩ - t) /
                (τ ⟨b.val + 1, hb⟩ - τ b) := by
            apply (le_div_iff₀ hden).2
            linarith
          linarith [hx.2]
        · exact hx.2
      have hbpos : 0 < b.val := by
        change 0 < i + 1
        omega
      unfold hat
      rw [dif_pos hbpos]
      change max 0 (min ((t - τ a) / (τ b - τ a)) _) = x
      rw [hquot, min_eq_left hright, max_eq_right hx.1]
    · rw [if_neg hja, if_neg hjb, zero_add]
      have hja_val : j.val ≠ i := by
        intro hj
        apply hja
        exact Fin.ext hj
      have hjb_val : j.val ≠ i + 1 := by
        intro hj
        apply hjb
        exact Fin.ext hj
      by_cases hj : j.val < i
      · have hjnext : j.val + 1 < K := by
          omega
        apply hat_vanishes_right_aux τ hτ j hjnext t
        apply le_trans (b := τ a)
        · apply hτ.monotone
          change j.val + 1 ≤ i
          omega
        · exact ht_lower
      · have hbj : i + 1 < j.val := by
          omega
        have hjpos : 0 < j.val := by
          omega
        apply hat_vanishes_left_aux τ hτ j hjpos t
        apply le_trans (b := τ b)
        · exact ht_upper
        · apply hτ.monotone
          change i + 1 ≤ j.val - 1
          omega

/-- Nonnegative weighted sums preserve positive semidefiniteness. -/
private theorem posSemidef_weighted_sum_aux {ι m : Type}
    [Fintype ι] [Fintype m]
    (A : ι → Matrix m m ℝ) (hA : ∀ i, (A i).PosSemidef)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i • A i).PosSemidef := by
  classical
  exact Matrix.posSemidef_sum Finset.univ (fun i _ => (hA i).smul (hw i))

/-- Finite weighted matrix pairings can be summed in either order. -/
private theorem weighted_matrix_pairing_aux {ι κ m : Type}
    [Fintype ι] [Fintype κ] [Fintype m]
    (R : ι → Matrix m m ℝ) (H : κ → Matrix m m ℝ)
    (p : κ → ℝ) (w : ι → κ → ℝ) :
    ∑ j, (R j * ∑ q, (p q * w j q) • H q).trace =
      ∑ q, p q * ((∑ j, w j q • R j) * H q).trace := by
  classical
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- The proof of `theorem_1_2_hat_profile`, see `MainTheorems.lean`. -/
theorem theorem_1_2_hat_profile_proof {K Q : ℕ} {m : Type} [Fintype m] (τ : Fin K → ℝ) (hτ : StrictMono τ)
    (hK : 0 < K) (R : Fin K → Matrix m m ℝ) (hR : ∀ j, (R j).PosSemidef) (θ p : Fin Q → ℝ) (hp : ∀ q, 0 ≤ p q)
    (H : Fin Q → Matrix m m ℝ) :
    Continuous (fun x => ∑ j, hat τ j x • R j) ∧
    (∀ x, (∑ j, hat τ j x • R j).PosSemidef) ∧
    (∀ i, ∑ j, hat τ j (τ i) • R j = R i) ∧
    (∀ (i : ℕ) (hi : i + 1 < K), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∑ j, hat τ j ((1 - x) * τ ⟨i, by omega⟩ + x * τ ⟨i + 1, hi⟩) • R j = (1 - x) • R ⟨i, by omega⟩ + x • R ⟨i + 1, hi⟩) ∧
    ∑ j, (R j * ∑ q, (p q * hat τ j (θ q)) • H q).trace = ∑ q, p q * ((∑ j, hat τ j (θ q) • R j) * H q).trace ∧
    ((∀ q, (H q).PosSemidef) → ∀ j, (∑ q, (p q * hat τ j (θ q)) • H q).PosSemidef) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply continuous_finset_sum
    intro j hj
    exact (hat_continuous_aux τ j).smul continuous_const
  · intro x
    exact posSemidef_weighted_sum_aux R hR (fun j => hat τ j x)
      (fun j => hat_nonneg_aux τ j x)
  · intro i
    simp [hat_at_knot_aux τ hτ, ite_smul]
  · intro i hi x hx
    simp only [hat_segment_aux τ hτ i hi x hx, add_smul, ite_smul,
      zero_smul, Finset.sum_add_distrib]
    simp
  · exact weighted_matrix_pairing_aux R H p (fun j q => hat τ j (θ q))
  · intro hH j
    exact posSemidef_weighted_sum_aux H hH
      (fun q => p q * hat τ j (θ q))
      (fun q => mul_nonneg (hp q) (hat_nonneg_aux τ j (θ q)))

end J1J2NeelLRO
