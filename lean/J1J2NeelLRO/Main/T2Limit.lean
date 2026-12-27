-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import J1J2NeelLRO.Main.T2Finite
public import J1J2NeelLRO.Main.T2Moments

/-!
# Theorem 1.2 (2): the limit of large tori
-/

public section

open Matrix Finset Filter
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {g : ℝ}

/-! ### Elementary properties of the torus side lengths -/

private lemma side_even (t : ℕ) : Even (side t) :=
  ⟨t + 2, by unfold side; ring⟩

private lemma four_le_side (t : ℕ) : 4 ≤ side t := by
  unfold side; omega

private lemma side_pos (t : ℕ) : (0 : ℝ) < (side t : ℝ) := by
  unfold side; positivity

private lemma tendsto_side : Tendsto (fun t => (side t : ℝ)) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil B, fun t ht => ?_⟩
  have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
  have h2 : (Nat.ceil B : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  have h3 : (t : ℝ) ≤ (side t : ℝ) := by
    unfold side; push_cast; linarith [Nat.cast_nonneg (α := ℝ) t]
  linarith

private lemma tendsto_sqrt_side : Tendsto (fun t => √(side t : ℝ)) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil ((max B 0) ^ 2), fun t ht => ?_⟩
  have hB : max B 0 ^ 2 ≤ (side t : ℝ) := by
    have h1 : max B 0 ^ 2 ≤ (Nat.ceil (max B 0 ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (max B 0 ^ 2) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
    have h3 : (t : ℝ) ≤ (side t : ℝ) := by
      unfold side; push_cast; linarith [Nat.cast_nonneg (α := ℝ) t]
    linarith
  calc B ≤ max B 0 := le_max_left B 0
    _ = √((max B 0) ^ 2) := (Real.sqrt_sq (le_max_right B 0)).symm
    _ ≤ √(side t : ℝ) := Real.sqrt_le_sqrt hB

/-! ### Lower bounds for the dispersion on the central square and the outer zone -/

private lemma nonneg_of_deriv_nonneg_on_Ici {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0) (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hf t).deriv]
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        exact hf' t ht0.le)
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

private lemma cos_le_taylor4 (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices h : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · have h1 := h (-x) (neg_nonneg.mpr hx)
      rw [Real.cos_neg] at h1
      linarith [show (-x) ^ 2 = x ^ 2 by ring, show (-x) ^ 4 = x ^ 4 by ring]
  intro t ht
  have hf3 : ∀ u, 0 ≤ u → 0 ≤ u - Real.sin u := fun u hu =>
    nonneg_of_deriv_nonneg_on_Ici
      (fun y => (hasDerivAt_id y).sub (Real.hasDerivAt_sin y))
      (by simp)
      (fun y _ => sub_nonneg.mpr (Real.cos_le_one y))
      hu
  have hf2 : ∀ u, 0 ≤ u → 0 ≤ Real.cos u - 1 + u ^ 2 / 2 := fun u hu =>
    nonneg_of_deriv_nonneg_on_Ici
      (f := fun y => Real.cos y - 1 + y ^ 2 / 2)
      (f' := fun y => y - Real.sin y)
      (fun y => by
        have h1 := ((Real.hasDerivAt_cos y).sub (hasDerivAt_const y 1)).add
          (((hasDerivAt_pow 2 y).div_const 2))
        convert h1 using 1; ring)
      (by simp)
      hf3
      hu
  have hf1 : ∀ u, 0 ≤ u → 0 ≤ Real.sin u - u + u ^ 3 / 6 := fun u hu =>
    nonneg_of_deriv_nonneg_on_Ici
      (f := fun y => Real.sin y - y + y ^ 3 / 6)
      (f' := fun y => Real.cos y - 1 + y ^ 2 / 2)
      (fun y => by
        have h1 := ((Real.hasDerivAt_sin y).sub (hasDerivAt_id y)).add
          (((hasDerivAt_pow 3 y).div_const 6))
        have hfun : (Real.sin - id + fun x : ℝ => x ^ 3 / 6) =
            fun x => Real.sin x - x + x ^ 3 / 6 := by
          ext x; simp
        have hder : Real.cos y - 1 + ((3 : ℕ) : ℝ) * y ^ (3 - 1) / 6 =
            Real.cos y - 1 + y ^ 2 / 2 := by
          norm_num; ring
        rw [hfun, hder] at h1
        exact h1)
      (by simp)
      hf2
      hu
  have hf0 : 0 ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t :=
    nonneg_of_deriv_nonneg_on_Ici
      (f := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y)
      (f' := fun y => Real.sin y - y + y ^ 3 / 6)
      (fun y => by
        have h1 := (((hasDerivAt_const y 1).sub ((hasDerivAt_pow 2 y).div_const 2)).add
          ((hasDerivAt_pow 4 y).div_const 24)).sub (Real.hasDerivAt_cos y)
        convert h1 using 1; ring)
      (by simp)
      hf1
      ht
  linarith

private lemma two_mul_one_sub_cos_ge {h x : ℝ} (h0 : 0 < h) (hx : |x| ≤ Real.pi * h) :
    (1 - h ^ 2) * x ^ 2 ≤ 2 * (1 - Real.cos x) := by
  have hpi : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hx2 : x ^ 2 ≤ Real.pi ^ 2 * h ^ 2 := by
    have h1 : |x| ^ 2 ≤ (Real.pi * h) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at h1
    nlinarith
  have h12 : x ^ 2 / 12 ≤ h ^ 2 := by nlinarith [sq_nonneg h]
  have htay : x ^ 2 * (1 - x ^ 2 / 12) ≤ 2 * (1 - Real.cos x) := by
    have hc := cos_le_taylor4 x
    nlinarith
  have hmul : x ^ 2 * (1 - h ^ 2) ≤ x ^ 2 * (1 - x ^ 2 / 12) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x)
  linarith

private lemma dispersion_eq_split (g : ℝ) (k : ℝ × ℝ) :
    dispersion g k = 2 * (1 - 2 * g) * (2 - Real.cos k.1 - Real.cos k.2) +
      4 * g * (1 - Real.cos k.1) * (1 - Real.cos k.2) := by
  unfold dispersion
  ring

private lemma dispersion_ge_on_centralSquare {g b h : ℝ} (hg : 0 ≤ g) (hgb : g ≤ b) (hb : b < 1 / 2)
    (h0 : 0 < h) {k : ℝ × ℝ} (hk : k ∈ centralSquare h) :
    (1 - 2 * b) * (1 - h ^ 2) * (k.1 ^ 2 + k.2 ^ 2) ≤ dispersion g k := by
  rw [dispersion_eq_split]
  have hc1 : 0 ≤ 1 - Real.cos k.1 := sub_nonneg.mpr (Real.cos_le_one k.1)
  have hc2 : 0 ≤ 1 - Real.cos k.2 := sub_nonneg.mpr (Real.cos_le_one k.2)
  have hdiag : 0 ≤ 4 * g * (1 - Real.cos k.1) * (1 - Real.cos k.2) := by positivity
  have h1 : (1 - h ^ 2) * k.1 ^ 2 ≤ 2 * (1 - Real.cos k.1) := two_mul_one_sub_cos_ge h0 hk.1
  have h2 : (1 - h ^ 2) * k.2 ^ 2 ≤ 2 * (1 - Real.cos k.2) := two_mul_one_sub_cos_ge h0 hk.2
  have hsum : (1 - h ^ 2) * (k.1 ^ 2 + k.2 ^ 2) ≤ 2 * (2 - Real.cos k.1 - Real.cos k.2) := by
    linarith
  have h12b : 0 < 1 - 2 * b := by linarith
  have h12g : 1 - 2 * b ≤ 1 - 2 * g := by linarith
  have hnonneg : 0 ≤ 2 * (2 - Real.cos k.1 - Real.cos k.2) := by linarith
  calc (1 - 2 * b) * (1 - h ^ 2) * (k.1 ^ 2 + k.2 ^ 2)
      = (1 - 2 * b) * ((1 - h ^ 2) * (k.1 ^ 2 + k.2 ^ 2)) := by ring
    _ ≤ (1 - 2 * b) * (2 * (2 - Real.cos k.1 - Real.cos k.2)) :=
        mul_le_mul_of_nonneg_left hsum h12b.le
    _ ≤ (1 - 2 * g) * (2 * (2 - Real.cos k.1 - Real.cos k.2)) :=
        mul_le_mul_of_nonneg_right h12g hnonneg
    _ ≤ 2 * (1 - 2 * g) * (2 - Real.cos k.1 - Real.cos k.2) +
          4 * g * (1 - Real.cos k.1) * (1 - Real.cos k.2) := by linarith

private lemma dispersion_ge_on_outerZone {g b h : ℝ} (hg : 0 ≤ g) (hgb : g ≤ b) (hb : b < 1 / 2)
    (h0 : 0 < h) (h1 : h < 1) {k : ℝ × ℝ} (hk : k ∈ outerZone h) :
    2 * (1 - 2 * b) * (1 - Real.cos (Real.pi * h)) ≤ dispersion g k ∧
      0 < 2 * (1 - 2 * b) * (1 - Real.cos (Real.pi * h)) := by
  have hpih_pos : 0 < Real.pi * h := mul_pos Real.pi_pos h0
  have hpih_lt : Real.pi * h < Real.pi := mul_lt_of_lt_one_right Real.pi_pos h1
  have hcos_lt : Real.cos (Real.pi * h) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hpih_pos.le, hpih_lt.le⟩ hpih_pos
  have hpos : 0 < 2 * (1 - 2 * b) * (1 - Real.cos (Real.pi * h)) := by
    have : 0 < 1 - 2 * b := by linarith
    have : 0 < 1 - Real.cos (Real.pi * h) := sub_pos.mpr hcos_lt
    positivity
  refine ⟨?_, hpos⟩
  rw [dispersion_eq_split]
  have hc1 : 0 ≤ 1 - Real.cos k.1 := sub_nonneg.mpr (Real.cos_le_one k.1)
  have hc2 : 0 ≤ 1 - Real.cos k.2 := sub_nonneg.mpr (Real.cos_le_one k.2)
  have hdiag : 0 ≤ 4 * g * (1 - Real.cos k.1) * (1 - Real.cos k.2) := by positivity
  have hbox := hk.1
  have hout := hk.2
  have hk1_le : |k.1| ≤ Real.pi := abs_le.mpr hbox.1
  have hk2_le : |k.2| ≤ Real.pi := abs_le.mpr hbox.2
  have hgt : Real.pi * h < |k.1| ∨ Real.pi * h < |k.2| := by
    by_contra hnot
    push_neg at hnot
    exact hout hnot
  have hdiff : 1 - Real.cos (Real.pi * h) ≤ 2 - Real.cos k.1 - Real.cos k.2 := by
    rcases hgt with hlt1 | hlt2
    · have hlt : Real.cos |k.1| < Real.cos (Real.pi * h) :=
        Real.strictAntiOn_cos ⟨hpih_pos.le, hpih_lt.le⟩ ⟨abs_nonneg k.1, hk1_le⟩ hlt1
      rw [Real.cos_abs] at hlt
      linarith
    · have hlt : Real.cos |k.2| < Real.cos (Real.pi * h) :=
        Real.strictAntiOn_cos ⟨hpih_pos.le, hpih_lt.le⟩ ⟨abs_nonneg k.2, hk2_le⟩ hlt2
      rw [Real.cos_abs] at hlt
      linarith
  have h12b : 0 < 1 - 2 * b := by linarith
  have h12g : 1 - 2 * b ≤ 1 - 2 * g := by linarith
  calc 2 * (1 - 2 * b) * (1 - Real.cos (Real.pi * h))
      ≤ 2 * (1 - 2 * b) * (2 - Real.cos k.1 - Real.cos k.2) :=
        mul_le_mul_of_nonneg_left hdiff (by linarith)
    _ ≤ 2 * (1 - 2 * g) * (2 - Real.cos k.1 - Real.cos k.2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ 2 * (1 - 2 * g) * (2 - Real.cos k.1 - Real.cos k.2) +
          4 * g * (1 - Real.cos k.1) * (1 - Real.cos k.2) := by linarith

/-! ### Shell bound for the lattice sum of `1 / |k|` -/

private lemma cosh_sq_eq (x : ℝ) : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have h : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  linear_combination h

private lemma sinh_strictMono' : StrictMono Real.sinh :=
  strictMono_of_deriv_pos fun x => by
    rw [(Real.hasDerivAt_sinh x).deriv]
    exact Real.cosh_pos x

private lemma arsinh_zero' : Real.arsinh 0 = 0 :=
  sinh_strictMono'.injective (by rw [Real.sinh_arsinh, Real.sinh_zero])

private lemma arsinh_mono' {x y : ℝ} (h : x ≤ y) : Real.arsinh x ≤ Real.arsinh y :=
  sinh_strictMono'.le_iff_le.mp (by rw [Real.sinh_arsinh, Real.sinh_arsinh]; exact h)

private lemma inv_sqrt_le_arsinh_sub {j n : ℕ} (hj : 1 ≤ j) (hn : 1 ≤ n) :
    (√((j : ℝ) ^ 2 + (n : ℝ) ^ 2))⁻¹ ≤
      Real.arsinh ((n : ℝ) / (j : ℝ)) - Real.arsinh (((n - 1 : ℕ) : ℝ) / (j : ℝ)) := by
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  set a : ℝ := Real.arsinh (((n - 1 : ℕ) : ℝ) / (j : ℝ))
  set b : ℝ := Real.arsinh ((n : ℝ) / (j : ℝ))
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have ha0 : 0 ≤ a := by
    rw [← arsinh_zero']
    exact arsinh_mono' (by positivity)
  have hab : a < b := by
    apply sinh_strictMono'.lt_iff_lt.mp
    rw [Real.sinh_arsinh, Real.sinh_arsinh, hcast]
    have : (n : ℝ) - 1 < (n : ℝ) := by linarith
    exact div_lt_div_of_pos_right this hjpos
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hab
    (fun x _ => (Real.hasDerivAt_sinh x).continuousAt.continuousWithinAt)
    (fun x _ => Real.hasDerivAt_sinh x)
  have hcosh_mono : MonotoneOn Real.cosh (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (Real.hasDerivAt_cosh x).continuousAt.continuousWithinAt)
      (fun x _ => (Real.hasDerivAt_cosh x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(Real.hasDerivAt_cosh x).deriv]
        have hx0 : 0 < x := by simpa [interior_Ici] using hx
        have := sinh_strictMono' hx0
        rw [Real.sinh_zero] at this
        exact this.le)
  have hcb : Real.cosh c ≤ Real.cosh b :=
    hcosh_mono (ha0.trans hc.1.le) (ha0.trans hab.le) hc.2.le
  have hcoshb : Real.cosh b = √((j : ℝ) ^ 2 + (n : ℝ) ^ 2) / (j : ℝ) := by
    have hsq : Real.cosh b ^ 2 = ((j : ℝ) ^ 2 + (n : ℝ) ^ 2) / (j : ℝ) ^ 2 := by
      rw [cosh_sq_eq, Real.sinh_arsinh]
      field_simp
    have hpos : 0 ≤ Real.cosh b := (Real.cosh_pos b).le
    rw [← Real.sqrt_sq hpos, hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hjpos.le]
  have hdiff : Real.sinh b - Real.sinh a = 1 / (j : ℝ) := by
    rw [Real.sinh_arsinh, Real.sinh_arsinh, hcast]
    ring
  rw [hdiff] at hslope
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsqrt_pos : 0 < √((j : ℝ) ^ 2 + (n : ℝ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : (1 / (j : ℝ)) / (b - a) ≤ √((j : ℝ) ^ 2 + (n : ℝ) ^ 2) / (j : ℝ) := by
    rw [← hslope, ← hcoshb]; exact hcb
  rw [div_le_div_iff₀ hba hjpos] at h1
  have h2 : 1 ≤ √((j : ℝ) ^ 2 + (n : ℝ) ^ 2) * (b - a) := by
    have h3 : (1 / (j : ℝ)) * (j : ℝ) = 1 := one_div_mul_cancel hjpos.ne'
    linarith
  rw [inv_le_iff_one_le_mul₀' hsqrt_pos]
  exact h2

private lemma sum_Icc_sub_eq {f : ℕ → ℝ} (k : ℕ) :
    ∑ n ∈ Finset.Icc 1 k, (f n - f (n - 1)) = f k - f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnonneg : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg (t a) (s.biUnion t) hf).trans (add_le_add le_rfl ih)

private lemma inv_nat_le_two_mul_sqrt_sub {j : ℕ} (hj : 1 ≤ j) :
    ((j : ℝ))⁻¹ ≤ 2 * (√(j : ℝ) - √((j - 1 : ℕ) : ℝ)) := by
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √(j : ℝ) := Real.sqrt_pos.mpr hjpos
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
  have hsq : (√(j : ℝ) - √((j - 1 : ℕ) : ℝ)) * (√(j : ℝ) + √((j - 1 : ℕ) : ℝ)) = 1 := by
    have h1 : √(j : ℝ) ^ 2 = (j : ℝ) := Real.sq_sqrt hjpos.le
    have h2 : √((j - 1 : ℕ) : ℝ) ^ 2 = ((j - 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    nlinarith
  have hsum_le : √(j : ℝ) + √((j - 1 : ℕ) : ℝ) ≤ 2 * √(j : ℝ) := by
    have : √((j - 1 : ℕ) : ℝ) ≤ √(j : ℝ) := Real.sqrt_le_sqrt (by rw [hcast]; linarith)
    linarith
  have hsum_pos : 0 < √(j : ℝ) + √((j - 1 : ℕ) : ℝ) := by positivity
  have h1 : (√(j : ℝ))⁻¹ ≤ 2 * (√(j : ℝ) - √((j - 1 : ℕ) : ℝ)) := by
    rw [inv_le_iff_one_le_mul₀' hsqrt_pos]
    have hsub_nonneg : 0 ≤ √(j : ℝ) - √((j - 1 : ℕ) : ℝ) := by
      have : √((j - 1 : ℕ) : ℝ) ≤ √(j : ℝ) := Real.sqrt_le_sqrt (by rw [hcast]; linarith)
      linarith
    nlinarith
  have hsqrt_le : √(j : ℝ) ≤ (j : ℝ) := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    calc √(j : ℝ) ≤ √((j : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (j : ℝ) := Real.sqrt_sq hjpos.le
  exact (inv_anti₀ hsqrt_pos hsqrt_le).trans h1

private lemma edge_sum_le {j : ℕ} (hj : 1 ≤ j) :
    ∑ m ∈ Finset.Icc (-(j : ℤ)) (j : ℤ), (√((j : ℝ) ^ 2 + (m : ℝ) ^ 2))⁻¹ ≤
      2 * Real.arsinh 1 + 3 * ((j : ℝ))⁻¹ := by
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  let f : ℤ → ℝ := fun m => (√((j : ℝ) ^ 2 + (m : ℝ) ^ 2))⁻¹
  have hf_nonneg : ∀ m : ℤ, 0 ≤ f m := fun m => inv_nonneg.mpr (Real.sqrt_nonneg _)
  let s0 : Finset ℤ := {0, (j : ℤ), -(j : ℤ)}
  let sp : Finset ℤ := (Finset.Icc 1 (j - 1)).image (fun n : ℕ => (n : ℤ))
  let sn : Finset ℤ := (Finset.Icc 1 (j - 1)).image (fun n : ℕ => -(n : ℤ))
  have hsub : Finset.Icc (-(j : ℤ)) (j : ℤ) ⊆ s0 ∪ sp ∪ sn := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    by_cases hm0 : m = 0
    · simp [s0, hm0]
    · by_cases hmj : m = (j : ℤ)
      · simp [s0, hmj]
      · by_cases hmnj : m = -(j : ℤ)
        · simp [s0, hmnj]
        · rcases lt_or_gt_of_ne hm0 with hneg | hpos
          · refine Finset.mem_union_right _ ?_
            rw [Finset.mem_image]
            refine ⟨m.natAbs, ?_, ?_⟩
            · rw [Finset.mem_Icc]; omega
            · omega
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            rw [Finset.mem_image]
            refine ⟨m.natAbs, ?_, ?_⟩
            · rw [Finset.mem_Icc]; omega
            · omega
  have hle1 : ∑ m ∈ Finset.Icc (-(j : ℤ)) (j : ℤ), f m ≤
      ∑ m ∈ s0, f m + ∑ m ∈ sp, f m + ∑ m ∈ sn, f m := by
    calc ∑ m ∈ Finset.Icc (-(j : ℤ)) (j : ℤ), f m
        ≤ ∑ m ∈ s0 ∪ sp ∪ sn, f m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hf_nonneg m
      _ ≤ ∑ m ∈ s0 ∪ sp, f m + ∑ m ∈ sn, f m := sum_union_le_of_nonneg _ _ hf_nonneg
      _ ≤ ∑ m ∈ s0, f m + ∑ m ∈ sp, f m + ∑ m ∈ sn, f m :=
          add_le_add (sum_union_le_of_nonneg _ _ hf_nonneg) le_rfl
  have hs0 : ∑ m ∈ s0, f m ≤ 3 * ((j : ℝ))⁻¹ := by
    have hterm : ∀ m ∈ s0, f m ≤ ((j : ℝ))⁻¹ := fun m _ => by
      dsimp [f]
      apply inv_anti₀ hjpos
      calc (j : ℝ) = √((j : ℝ) ^ 2) := (Real.sqrt_sq hjpos.le).symm
        _ ≤ √((j : ℝ) ^ 2 + (m : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (m : ℝ)])
    have hcard : (s0.card : ℝ) ≤ 3 := by
      have : s0.card ≤ 3 := by
        calc s0.card ≤ ({(j : ℤ), -(j : ℤ)} : Finset ℤ).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({-(j : ℤ)} : Finset ℤ).card + 1 + 1 := by linarith [Finset.card_insert_le (j : ℤ) {-(j : ℤ)}]
          _ = 3 := by simp
      exact_mod_cast this
    calc ∑ m ∈ s0, f m ≤ ∑ _ ∈ s0, ((j : ℝ))⁻¹ := Finset.sum_le_sum hterm
      _ = (s0.card : ℝ) * ((j : ℝ))⁻¹ := by simp
      _ ≤ 3 * ((j : ℝ))⁻¹ := mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr hjpos.le)
  have hnat_sum : ∑ n ∈ Finset.Icc 1 (j - 1), (√((j : ℝ) ^ 2 + (n : ℝ) ^ 2))⁻¹ ≤ Real.arsinh 1 := by
    calc ∑ n ∈ Finset.Icc 1 (j - 1), (√((j : ℝ) ^ 2 + (n : ℝ) ^ 2))⁻¹
        ≤ ∑ n ∈ Finset.Icc 1 (j - 1),
            (Real.arsinh ((n : ℝ) / (j : ℝ)) - Real.arsinh (((n - 1 : ℕ) : ℝ) / (j : ℝ))) :=
          Finset.sum_le_sum fun n hn => inv_sqrt_le_arsinh_sub hj (Finset.mem_Icc.mp hn).1
      _ = Real.arsinh (((j - 1 : ℕ) : ℝ) / (j : ℝ)) - Real.arsinh ((0 : ℝ) / (j : ℝ)) := by
          simpa using sum_Icc_sub_eq (f := fun n => Real.arsinh ((n : ℝ) / (j : ℝ))) (j - 1)
      _ ≤ Real.arsinh 1 := by
          rw [zero_div, arsinh_zero', sub_zero]
          apply arsinh_mono'
          rw [div_le_one hjpos]
          have : (j - 1 : ℕ) ≤ j := Nat.sub_le j 1
          exact_mod_cast this
  have hsp : ∑ m ∈ sp, f m ≤ Real.arsinh 1 := by
    rw [Finset.sum_image (fun a _ b _ hab => by exact_mod_cast hab)]
    simpa [f] using hnat_sum
  have hsn : ∑ m ∈ sn, f m ≤ Real.arsinh 1 := by
    rw [Finset.sum_image (fun a _ b _ hab => by omega)]
    have heq : ∑ n ∈ Finset.Icc 1 (j - 1), f (-(n : ℤ)) =
        ∑ n ∈ Finset.Icc 1 (j - 1), (√((j : ℝ) ^ 2 + (n : ℝ) ^ 2))⁻¹ := by
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [f]
    rw [heq]
    exact hnat_sum
  linarith

private lemma box_inv_norm_sum_le (M : ℕ) :
    ∑ p ∈ (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M).erase (0, 0),
        (√((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))⁻¹ ≤
      8 * (M : ℝ) * Real.arsinh 1 + 24 * √(M : ℝ) := by
  let f : ℤ × ℤ → ℝ := fun p => (√((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))⁻¹
  have hf_nonneg : ∀ p : ℤ × ℤ, 0 ≤ f p := fun p => inv_nonneg.mpr (Real.sqrt_nonneg _)
  let e1 (j : ℕ) : Finset (ℤ × ℤ) := (Finset.Icc (-(j : ℤ)) j).image (fun m => ((j : ℤ), m))
  let e2 (j : ℕ) : Finset (ℤ × ℤ) := (Finset.Icc (-(j : ℤ)) j).image (fun m => (-(j : ℤ), m))
  let e3 (j : ℕ) : Finset (ℤ × ℤ) := (Finset.Icc (-(j : ℤ)) j).image (fun m => (m, (j : ℤ)))
  let e4 (j : ℕ) : Finset (ℤ × ℤ) := (Finset.Icc (-(j : ℤ)) j).image (fun m => (m, -(j : ℤ)))
  let shell (j : ℕ) : Finset (ℤ × ℤ) := e1 j ∪ e2 j ∪ e3 j ∪ e4 j
  have hsub : (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M).erase (0, 0) ⊆
      (Finset.Icc 1 M).biUnion shell := by
    intro p hp
    rw [Finset.mem_erase, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    rcases hp with ⟨hp0, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    rw [Finset.mem_biUnion]
    set j : ℕ := max p.1.natAbs p.2.natAbs
    refine ⟨j, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · by_contra hlt
        have hj0 : j = 0 := by omega
        have h10 : p.1 = 0 := by omega
        have h20 : p.2 = 0 := by omega
        exact hp0 (Prod.ext h10 h20)
      · omega
    · dsimp [shell]
      rcases le_total p.1.natAbs p.2.natAbs with hle | hle
      · have hj2 : p.2.natAbs = j := (max_eq_right hle).symm
        rcases le_or_gt 0 p.2 with hp2 | hp2
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          rw [Finset.mem_image]
          refine ⟨p.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Prod.ext rfl (by omega)⟩
        · refine Finset.mem_union_right _ ?_
          rw [Finset.mem_image]
          refine ⟨p.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Prod.ext rfl (by omega)⟩
      · have hj1 : p.1.natAbs = j := (max_eq_left hle).symm
        rcases le_or_gt 0 p.1 with hp1 | hp1
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
          rw [Finset.mem_image]
          refine ⟨p.2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Prod.ext (by omega) rfl⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          rw [Finset.mem_image]
          refine ⟨p.2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Prod.ext (by omega) rfl⟩
  have hshell_le : ∀ j ∈ Finset.Icc 1 M, ∑ p ∈ shell j, f p ≤ 8 * Real.arsinh 1 + 12 * ((j : ℝ))⁻¹ := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have h4 : ∑ p ∈ shell j, f p ≤
        ∑ p ∈ e1 j, f p + ∑ p ∈ e2 j, f p + ∑ p ∈ e3 j, f p + ∑ p ∈ e4 j, f p := by
      dsimp [shell]
      calc ∑ p ∈ e1 j ∪ e2 j ∪ e3 j ∪ e4 j, f p
          ≤ ∑ p ∈ e1 j ∪ e2 j ∪ e3 j, f p + ∑ p ∈ e4 j, f p := sum_union_le_of_nonneg _ _ hf_nonneg
        _ ≤ ∑ p ∈ e1 j ∪ e2 j, f p + ∑ p ∈ e3 j, f p + ∑ p ∈ e4 j, f p :=
            add_le_add (sum_union_le_of_nonneg _ _ hf_nonneg) le_rfl
        _ ≤ ∑ p ∈ e1 j, f p + ∑ p ∈ e2 j, f p + ∑ p ∈ e3 j, f p + ∑ p ∈ e4 j, f p :=
            add_le_add (add_le_add (sum_union_le_of_nonneg _ _ hf_nonneg) le_rfl) le_rfl
    have he1 : ∑ p ∈ e1 j, f p = ∑ m ∈ Finset.Icc (-(j : ℤ)) j, (√((j : ℝ) ^ 2 + (m : ℝ) ^ 2))⁻¹ := by
      rw [Finset.sum_image (fun a _ b _ hab => by simpa using hab)]
      simp [f]
    have he2 : ∑ p ∈ e2 j, f p = ∑ m ∈ Finset.Icc (-(j : ℤ)) j, (√((j : ℝ) ^ 2 + (m : ℝ) ^ 2))⁻¹ := by
      rw [Finset.sum_image (fun a _ b _ hab => by simpa using hab)]
      refine Finset.sum_congr rfl fun m _ => ?_; simp [f]
    have he3 : ∑ p ∈ e3 j, f p = ∑ m ∈ Finset.Icc (-(j : ℤ)) j, (√((j : ℝ) ^ 2 + (m : ℝ) ^ 2))⁻¹ := by
      rw [Finset.sum_image (fun a _ b _ hab => by simpa using hab)]
      refine Finset.sum_congr rfl fun m _ => ?_; simp [f, add_comm]
    have he4 : ∑ p ∈ e4 j, f p = ∑ m ∈ Finset.Icc (-(j : ℤ)) j, (√((j : ℝ) ^ 2 + (m : ℝ) ^ 2))⁻¹ := by
      rw [Finset.sum_image (fun a _ b _ hab => by simpa using hab)]
      refine Finset.sum_congr rfl fun m _ => ?_; simp [f, add_comm]
    have hedge := edge_sum_le hj1
    linarith
  have hharm : ∑ j ∈ Finset.Icc 1 M, ((j : ℝ))⁻¹ ≤ 2 * √(M : ℝ) := by
    calc ∑ j ∈ Finset.Icc 1 M, ((j : ℝ))⁻¹
        ≤ ∑ j ∈ Finset.Icc 1 M, 2 * (√(j : ℝ) - √((j - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun j hj => inv_nat_le_two_mul_sqrt_sub (Finset.mem_Icc.mp hj).1
      _ = 2 * ∑ j ∈ Finset.Icc 1 M, (√(j : ℝ) - √((j - 1 : ℕ) : ℝ)) := by rw [← Finset.mul_sum]
      _ = 2 * (√(M : ℝ) - √((0 : ℕ) : ℝ)) := by
          rw [sum_Icc_sub_eq (f := fun n => √(n : ℝ)) M]
      _ = 2 * √(M : ℝ) := by simp
  calc ∑ p ∈ (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M).erase (0, 0), f p
      ≤ ∑ p ∈ (Finset.Icc 1 M).biUnion shell, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf_nonneg p
    _ ≤ ∑ j ∈ Finset.Icc 1 M, ∑ p ∈ shell j, f p := sum_biUnion_le_of_nonneg _ _ hf_nonneg
    _ ≤ ∑ j ∈ Finset.Icc 1 M, (8 * Real.arsinh 1 + 12 * ((j : ℝ))⁻¹) := Finset.sum_le_sum hshell_le
    _ = 8 * (M : ℝ) * Real.arsinh 1 + 12 * ∑ j ∈ Finset.Icc 1 M, ((j : ℝ))⁻¹ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ ≤ 8 * (M : ℝ) * Real.arsinh 1 + 24 * √(M : ℝ) := by linarith

/-! ### Momentum grid coordinates and `zoneMean` helpers -/

private lemma valMinAbs_bounds (t : ℕ) (q : ZMod (side t)) :
    -((t + 2 : ℕ) : ℤ) < q.valMinAbs ∧ q.valMinAbs ≤ ((t + 2 : ℕ) : ℤ) := by
  rw [ZMod.valMinAbs_def_pos]
  have hlt : q.val < side t := ZMod.val_lt q
  have hside : side t = 2 * (t + 2) := rfl
  have hhalf : side t / 2 = t + 2 := by unfold side; omega
  split_ifs with h
  · omega
  · omega

private lemma valMinAbs_intCast_of_mem {t : ℕ} {a : ℤ}
    (ha1 : -((t + 2 : ℕ) : ℤ) < a) (ha2 : a ≤ ((t + 2 : ℕ) : ℤ)) :
    (a : ZMod (side t)).valMinAbs = a := by
  set q : ZMod (side t) := (a : ZMod (side t))
  have hq := valMinAbs_bounds t q
  have hcoe : ((q.valMinAbs - a : ℤ) : ZMod (side t)) = 0 := by
    push_cast
    change (a : ZMod (side t)) - (a : ZMod (side t)) = 0
    exact sub_self _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcoe
  rcases hcoe with ⟨k, hk⟩
  have hside : (side t : ℤ) = 2 * ((t + 2 : ℕ) : ℤ) := by unfold side; push_cast; ring
  rw [hside] at hk
  have hk0 : k = 0 := by
    by_contra hne
    rcases le_or_gt 1 k with hk1 | hk1
    · nlinarith [hq.1, hq.2]
    · have hk_neg : k ≤ -1 := by omega
      nlinarith [hq.1, hq.2]
  rw [hk0, mul_zero] at hk
  linarith

private lemma angle_ne_zero_of_ne_zero (L : ℕ) [NeZero L] {q : Site L} (hq : q ≠ 0) :
    (angle q).1 ≠ 0 ∨ (angle q).2 ≠ 0 := by
  by_contra h
  push_neg at h
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h1 : q.1.valMinAbs = 0 := by
    have h1' := h.1
    unfold angle at h1'
    simp only at h1'
    rw [div_eq_zero_iff] at h1'
    rcases h1' with hmul | hL0
    · rcases mul_eq_zero.mp hmul with hpi0 | hq0
      · exact absurd hpi0 hpi
      · exact_mod_cast hq0
    · exact absurd hL0 hL
  have h2 : q.2.valMinAbs = 0 := by
    have h2' := h.2
    unfold angle at h2'
    simp only at h2'
    rw [div_eq_zero_iff] at h2'
    rcases h2' with hmul | hL0
    · rcases mul_eq_zero.mp hmul with hpi0 | hq0
      · exact absurd hpi0 hpi
      · exact_mod_cast hq0
    · exact absurd hL0 hL
  have hq1 : q.1 = 0 := by rw [← ZMod.coe_valMinAbs q.1, h1]; simp
  have hq2 : q.2 = 0 := by rw [← ZMod.coe_valMinAbs q.2, h2]; simp
  exact hq (Prod.ext hq1 hq2)

private lemma angle_mem_Icc (t : ℕ) (q : Site (side t)) :
    angle q ∈ Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi := by
  have h1 := valMinAbs_bounds t q.1
  have h2 := valMinAbs_bounds t q.2
  have hm : (0 : ℝ) < (t + 2 : ℕ) := by positivity
  have hside : (side t : ℝ) = 2 * ((t + 2 : ℕ) : ℝ) := by unfold side; push_cast; ring
  have h1r : -((t + 2 : ℕ) : ℝ) ≤ (q.1.valMinAbs : ℝ) ∧ (q.1.valMinAbs : ℝ) ≤ ((t + 2 : ℕ) : ℝ) :=
    ⟨by exact_mod_cast h1.1.le, by exact_mod_cast h1.2⟩
  have h2r : -((t + 2 : ℕ) : ℝ) ≤ (q.2.valMinAbs : ℝ) ∧ (q.2.valMinAbs : ℝ) ≤ ((t + 2 : ℕ) : ℝ) :=
    ⟨by exact_mod_cast h2.1.le, by exact_mod_cast h2.2⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> unfold angle <;> simp only [hside]
  · rw [le_div_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  · rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  · rw [le_div_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  · rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]

private lemma zoneMean_mono {L : ℕ} [NeZero L] (S : Set (ℝ × ℝ)) {F G : Site L → ℝ}
    (h : ∀ q, angle q ∈ S → F q ≤ G q) :
    zoneMean (L := L) S F ≤ zoneMean (L := L) S G := by
  unfold zoneMean
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) (by positivity)
  split_ifs with hq
  · exact h q hq
  · exact le_refl 0

private lemma zoneMean_add {L : ℕ} [NeZero L] (S : Set (ℝ × ℝ)) (F G : Site L → ℝ) :
    zoneMean (L := L) S (fun q => F q + G q) = zoneMean (L := L) S F + zoneMean (L := L) S G := by
  unfold zoneMean
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

private lemma zoneMean_sub {L : ℕ} [NeZero L] (S : Set (ℝ × ℝ)) (F G : Site L → ℝ) :
    zoneMean (L := L) S (fun q => F q - G q) = zoneMean (L := L) S F - zoneMean (L := L) S G := by
  unfold zoneMean
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

private lemma zoneMean_const_mul {L : ℕ} [NeZero L] (S : Set (ℝ × ℝ)) (c : ℝ) (F : Site L → ℝ) :
    zoneMean (L := L) S (fun q => c * F q) = c * zoneMean (L := L) S F := by
  classical
  unfold zoneMean
  have hsum : ∑ q : Site L, (if angle q ∈ S then c * F q else 0) =
      c * ∑ q : Site L, (if angle q ∈ S then F q else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  rw [hsum]
  ring

private lemma abs_zoneMean_le {L : ℕ} [NeZero L] (S : Set (ℝ × ℝ)) {F : Site L → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ q, angle q ∈ S → |F q| ≤ C) :
    |zoneMean (L := L) S F| ≤ C := by
  classical
  unfold zoneMean
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ) ^ 2)]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hcard : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast; ring
  calc (1 / (L : ℝ) ^ 2) * |∑ q : Site L, if angle q ∈ S then F q else 0|
      ≤ (1 / (L : ℝ) ^ 2) * ∑ q : Site L, |if angle q ∈ S then F q else 0| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (L : ℝ) ^ 2) * ∑ _q : Site L, C := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) (by positivity)
        split_ifs with hq
        · exact h q hq
        · simpa using hC
    _ = C := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        field_simp

/-! ### Part (a): Central square charge bound -/

private lemma valMinAbs_mem_Icc_of_angle {L : ℕ} [NeZero L] {h : ℝ} (h0 : 0 < h)
    {q : ZMod L} (hq : |2 * Real.pi * (q.valMinAbs : ℝ) / (L : ℝ)| ≤ Real.pi * h) :
    q.valMinAbs ∈ Finset.Icc (-(Nat.floor (h * (L : ℝ) / 2) : ℤ)) (Nat.floor (h * (L : ℝ) / 2) : ℤ) := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have h1 : |(q.valMinAbs : ℝ)| ≤ h * (L : ℝ) / 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
      abs_of_pos hL, div_le_iff₀ hL] at hq
    nlinarith [Real.pi_pos]
  have hnat : (q.valMinAbs.natAbs : ℝ) ≤ h * (L : ℝ) / 2 := by
    have heq : (q.valMinAbs.natAbs : ℝ) = |(q.valMinAbs : ℝ)| := by
      generalize hk_def : q.valMinAbs.natAbs = k
      rcases le_or_gt 0 q.valMinAbs with hnn | hneg
      · have hk : q.valMinAbs = (k : ℤ) := by omega
        rw [hk]
        push_cast
        exact (abs_of_nonneg (Nat.cast_nonneg k)).symm
      · have hk : q.valMinAbs = -(k : ℤ) := by omega
        rw [hk]
        push_cast
        rw [abs_neg]
        exact (abs_of_nonneg (Nat.cast_nonneg k)).symm
    rwa [heq]
  have hle : q.valMinAbs.natAbs ≤ Nat.floor (h * (L : ℝ) / 2) := Nat.le_floor hnat
  rw [Finset.mem_Icc]
  omega

private lemma card_Icc_neg_le (M : ℕ) : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card ≤ 2 * M + 1 := by
  have hsub : Finset.Icc (-(M : ℤ)) (M : ℤ) ⊆
      (Finset.range (2 * M + 1)).image (fun k : ℕ => (k : ℤ) - (M : ℤ)) := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    rw [Finset.mem_image]
    refine ⟨(z + (M : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  calc (Finset.Icc (-(M : ℤ)) (M : ℤ)).card
      ≤ ((Finset.range (2 * M + 1)).image (fun k : ℕ => (k : ℤ) - (M : ℤ))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (2 * M + 1)).card := Finset.card_image_le
    _ = 2 * M + 1 := Finset.card_range _

private lemma zoneMean_centralSquare_one_le (t : ℕ) {h : ℝ} (h0 : 0 < h) :
    zoneMean (L := side t) (centralSquare h) (fun _ => 1) ≤ (h + 1 / (side t : ℝ)) ^ 2 := by
  set L := side t
  have hL : (0 : ℝ) < (L : ℝ) := side_pos t
  set M : ℕ := Nat.floor (h * (L : ℝ) / 2)
  have hM_le : (M : ℝ) ≤ h * (L : ℝ) / 2 := Nat.floor_le (by positivity)
  unfold zoneMean
  classical
  let s : Finset (Site L) := Finset.univ.filter (fun q => angle q ∈ centralSquare h)
  have hsum : (∑ q : Site L, if angle q ∈ centralSquare h then (1 : ℝ) else 0) = (s.card : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  rw [hsum]
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M
  let emb : Site L → ℤ × ℤ := fun q => (q.1.valMinAbs, q.2.valMinAbs)
  have hinj : Function.Injective emb := fun q₁ q₂ hq => by
    have h1 : q₁.1.valMinAbs = q₂.1.valMinAbs := congrArg Prod.fst hq
    have h2 : q₁.2.valMinAbs = q₂.2.valMinAbs := congrArg Prod.snd hq
    exact Prod.ext
      (by rw [← ZMod.coe_valMinAbs q₁.1, ← ZMod.coe_valMinAbs q₂.1, h1])
      (by rw [← ZMod.coe_valMinAbs q₁.2, ← ZMod.coe_valMinAbs q₂.2, h2])
  have hsub : s.image emb ⊆ box := by
    intro p hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    rw [Finset.mem_filter] at hq
    exact Finset.mem_product.mpr
      ⟨valMinAbs_mem_Icc_of_angle h0 hq.2.1, valMinAbs_mem_Icc_of_angle h0 hq.2.2⟩
  have hcard : s.card ≤ (2 * M + 1) ^ 2 := by
    calc s.card = (s.image emb).card := (Finset.card_image_of_injective s hinj).symm
      _ ≤ box.card := Finset.card_le_card hsub
      _ = (Finset.Icc (-(M : ℤ)) M).card * (Finset.Icc (-(M : ℤ)) M).card := Finset.card_product _ _
      _ ≤ (2 * M + 1) * (2 * M + 1) := Nat.mul_le_mul (card_Icc_neg_le M) (card_Icc_neg_le M)
      _ = (2 * M + 1) ^ 2 := by ring
  have hcardR : (s.card : ℝ) ≤ (h * (L : ℝ) + 1) ^ 2 := by
    have h1 : (s.card : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hcard
    have h2 : ((2 * M + 1 : ℕ) : ℝ) ≤ h * (L : ℝ) + 1 := by push_cast; linarith
    have h3 : ((2 * M + 1 : ℕ) : ℝ) ^ 2 ≤ (h * (L : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    linarith
  calc (1 / (L : ℝ) ^ 2) * (s.card : ℝ)
      ≤ (1 / (L : ℝ) ^ 2) * (h * (L : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hcardR (by positivity)
    _ = (h + 1 / (L : ℝ)) ^ 2 := by field_simp

private lemma zoneMean_centralSquare_inv_norm_le (t : ℕ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    zoneMean (L := side t) (centralSquare h)
        (fun q => if q = 0 then 0 else (√((angle q).1 ^ 2 + (angle q).2 ^ 2))⁻¹) ≤
      2 * h * Real.arsinh 1 / Real.pi + 12 / (Real.pi * √(side t : ℝ)) := by
  set L := side t
  have hL : (0 : ℝ) < (L : ℝ) := side_pos t
  set M : ℕ := Nat.floor (h * (L : ℝ) / 2)
  have hM_le : (M : ℝ) ≤ h * (L : ℝ) / 2 := Nat.floor_le (by positivity)
  have hM_le_L : (M : ℝ) ≤ (L : ℝ) := by nlinarith
  unfold zoneMean
  classical
  let s : Finset (Site L) := Finset.univ.filter (fun q => q ≠ 0 ∧ angle q ∈ centralSquare h)
  let emb : Site L → ℤ × ℤ := fun q => (q.1.valMinAbs, q.2.valMinAbs)
  have hinj : Function.Injective emb := fun q₁ q₂ hq => by
    have h1' : q₁.1.valMinAbs = q₂.1.valMinAbs := congrArg Prod.fst hq
    have h2' : q₁.2.valMinAbs = q₂.2.valMinAbs := congrArg Prod.snd hq
    exact Prod.ext
      (by rw [← ZMod.coe_valMinAbs q₁.1, ← ZMod.coe_valMinAbs q₂.1, h1'])
      (by rw [← ZMod.coe_valMinAbs q₁.2, ← ZMod.coe_valMinAbs q₂.2, h2'])
  let box : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M).erase (0, 0)
  have hsub : s.image emb ⊆ box := by
    intro p hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    rw [Finset.mem_filter] at hq
    rw [Finset.mem_erase, Finset.mem_product]
    refine ⟨?_, valMinAbs_mem_Icc_of_angle h0 hq.2.2.1, valMinAbs_mem_Icc_of_angle h0 hq.2.2.2⟩
    intro h0p
    have h1' : q.1.valMinAbs = 0 := congrArg Prod.fst h0p
    have h2' : q.2.valMinAbs = 0 := congrArg Prod.snd h0p
    have hq1 : q.1 = 0 := by rw [← ZMod.coe_valMinAbs q.1, h1']; simp
    have hq2 : q.2 = 0 := by rw [← ZMod.coe_valMinAbs q.2, h2']; simp
    exact hq.2.1 (Prod.ext hq1 hq2)
  have hterm : ∀ q : Site L,
      (√((angle q).1 ^ 2 + (angle q).2 ^ 2))⁻¹ =
        ((L : ℝ) / (2 * Real.pi)) * (√(((emb q).1 : ℝ) ^ 2 + ((emb q).2 : ℝ) ^ 2))⁻¹ := by
    intro q
    have hδ : (0 : ℝ) < 2 * Real.pi / (L : ℝ) := by positivity
    have heq : (angle q).1 ^ 2 + (angle q).2 ^ 2 =
        (2 * Real.pi / (L : ℝ)) ^ 2 * (((emb q).1 : ℝ) ^ 2 + ((emb q).2 : ℝ) ^ 2) := by
      unfold angle; dsimp [emb]; ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ.le, mul_inv]
    congr 1
    field_simp
  have hsum_eq :
      (∑ q : Site L, if angle q ∈ centralSquare h then
          if q = 0 then (0 : ℝ) else (√((angle q).1 ^ 2 + (angle q).2 ^ 2))⁻¹ else 0) =
      ((L : ℝ) / (2 * Real.pi)) *
        ∑ p ∈ s.image emb, (√((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))⁻¹ := by
    rw [Finset.sum_image (fun a _ b _ hab => hinj hab), Finset.mul_sum]
    have hfilter : ∑ q ∈ s, ((L : ℝ) / (2 * Real.pi)) * (√(((emb q).1 : ℝ) ^ 2 + ((emb q).2 : ℝ) ^ 2))⁻¹ =
        ∑ q : Site L, if q ≠ 0 ∧ angle q ∈ centralSquare h then
          ((L : ℝ) / (2 * Real.pi)) * (√(((emb q).1 : ℝ) ^ 2 + ((emb q).2 : ℝ) ^ 2))⁻¹ else 0 := by
      rw [← Finset.sum_filter]
    rw [hfilter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hU : angle q ∈ centralSquare h
    · by_cases hq0 : q = 0
      · simp [hU, hq0]
      · simp [hU, hq0, hterm q]
    · simp [hU]
  rw [hsum_eq]
  have hsum_le : ∑ p ∈ s.image emb, (√((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))⁻¹ ≤
      8 * (M : ℝ) * Real.arsinh 1 + 24 * √(M : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)).trans
      (box_inv_norm_sum_le M)
  have harsinh_nonneg : 0 ≤ Real.arsinh 1 := by
    rw [← arsinh_zero']
    exact arsinh_mono' (by norm_num)
  have hsqrt_le : √(M : ℝ) ≤ √(L : ℝ) := Real.sqrt_le_sqrt hM_le_L
  have hcoeff : (1 / (L : ℝ) ^ 2) * ((L : ℝ) / (2 * Real.pi)) = 1 / (2 * Real.pi * (L : ℝ)) := by
    field_simp
  have hmain : (1 / (2 * Real.pi * (L : ℝ))) * (8 * (M : ℝ) * Real.arsinh 1) ≤
      2 * h * Real.arsinh 1 / Real.pi := by
    calc (1 / (2 * Real.pi * (L : ℝ))) * (8 * (M : ℝ) * Real.arsinh 1)
        ≤ (1 / (2 * Real.pi * (L : ℝ))) * (8 * (h * (L : ℝ) / 2) * Real.arsinh 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [hM_le, harsinh_nonneg]
      _ = 2 * h * Real.arsinh 1 / Real.pi := by field_simp; ring
  have herr : (1 / (2 * Real.pi * (L : ℝ))) * (24 * √(M : ℝ)) ≤ 12 / (Real.pi * √(L : ℝ)) := by
    have hsqrt_pos : 0 < √(L : ℝ) := Real.sqrt_pos.mpr hL
    have h1' : 2 * Real.pi * (L : ℝ) ≠ 0 := by positivity
    have h2' : Real.pi * √(L : ℝ) ≠ 0 := by positivity
    calc (1 / (2 * Real.pi * (L : ℝ))) * (24 * √(M : ℝ))
        ≤ (1 / (2 * Real.pi * (L : ℝ))) * (24 * √(L : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 12 / (Real.pi * √(L : ℝ)) := by
          rw [one_div, inv_mul_eq_div, div_eq_div_iff h1' h2']
          calc 24 * √(L : ℝ) * (Real.pi * √(L : ℝ))
              = 24 * Real.pi * (√(L : ℝ) * √(L : ℝ)) := by ring
            _ = 24 * Real.pi * (L : ℝ) := by rw [Real.mul_self_sqrt hL.le]
            _ = 12 * (2 * Real.pi * (L : ℝ)) := by ring
  calc (1 / (L : ℝ) ^ 2) * (((L : ℝ) / (2 * Real.pi)) *
          ∑ p ∈ s.image emb, (√((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))⁻¹)
      = (1 / (2 * Real.pi * (L : ℝ))) * ∑ p ∈ s.image emb, (√((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))⁻¹ := by
        rw [← mul_assoc, hcoeff]
    _ ≤ (1 / (2 * Real.pi * (L : ℝ))) * (8 * (M : ℝ) * Real.arsinh 1 + 24 * √(M : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (1 / (2 * Real.pi * (L : ℝ))) * (8 * (M : ℝ) * Real.arsinh 1) +
          (1 / (2 * Real.pi * (L : ℝ))) * (24 * √(M : ℝ)) := mul_add _ _ _
    _ ≤ 2 * h * Real.arsinh 1 / Real.pi + 12 / (Real.pi * √(L : ℝ)) := add_le_add hmain herr

private lemma spectralIntegral_id_eq_moment_one {L : ℕ} [NeZero L] (g : ℝ) (q : Site L) :
    spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => ω) = moment g 1 q := by
  unfold moment
  exact spectralIntegral_congr (hamiltonian_isHermitian g) (fourierMode q) fun ω _ => (pow_one ω).symm

private lemma centralCharge_part1_le (t : ℕ) {g b : ℝ} (hg : 0 ≤ g) (hgb : g ≤ b) (hb : b < 1 / 2)
    {κ : Type} [Fintype κ] {r : ℕ} (D : OuterData κ r) {h : ℝ} (h0 : 0 < h) (h1 : h < 1)
    {W : ℝ} (hW : 0 ≤ W) (hU1 : ∀ k ∈ centralSquare h, D.Psi k 0 - realTrigPoly D.w k ≤ W) :
    zoneMean (L := side t) (centralSquare h) (fun q =>
        if q = 0 then 0 else max (D.Psi (angle q) 0 - realTrigPoly D.w (angle q)) 0 * moment g 0 q) ≤
      (W / √(2 * (1 - 2 * b) * (1 - h ^ 2))) *
        (2 * h * Real.arsinh 1 / Real.pi + 12 / (Real.pi * √(side t : ℝ))) := by
  have hg' : g ≤ 1 / 2 := hgb.trans hb.le
  have hL := side_even t
  have h4 := four_le_side t
  have hc_pos : 0 < 2 * (1 - 2 * b) * (1 - h ^ 2) := by
    have h12b : 0 < 1 - 2 * b := by linarith
    have h1h : 0 < 1 - h ^ 2 := by nlinarith
    positivity
  have hpw :
      zoneMean (L := side t) (centralSquare h) (fun q =>
          if q = 0 then 0 else max (D.Psi (angle q) 0 - realTrigPoly D.w (angle q)) 0 * moment g 0 q) ≤
        zoneMean (L := side t) (centralSquare h) (fun q =>
          (W / √(2 * (1 - 2 * b) * (1 - h ^ 2))) *
            (if q = 0 then 0 else (√((angle q).1 ^ 2 + (angle q).2 ^ 2))⁻¹)) := by
    apply zoneMean_mono
    intro q hq
    by_cases hq0 : q = 0
    · simp [hq0]
    · simp only [hq0, ↓reduceIte]
      have hne := angle_ne_zero_of_ne_zero (side t) hq0
      have hk2_pos : 0 < (angle q).1 ^ 2 + (angle q).2 ^ 2 := by
        rcases hne with h1' | h2' <;> positivity
      have hdisp_ge : (1 - 2 * b) * (1 - h ^ 2) * ((angle q).1 ^ 2 + (angle q).2 ^ 2) ≤
          dispersion g (angle q) :=
        dispersion_ge_on_centralSquare hg hgb hb h0 hq
      have hdisp_pos : 0 < dispersion g (angle q) := by
        have : 0 < (1 - 2 * b) * (1 - h ^ 2) * ((angle q).1 ^ 2 + (angle q).2 ^ 2) := by
          nlinarith [hc_pos, hk2_pos]
        linarith
      have hm0_le : moment g 0 q ≤ (√(2 * dispersion g (angle q)))⁻¹ :=
        moment_zero_le hL h4 hg hg' q hdisp_pos
      have h2disp : 2 * (1 - 2 * b) * (1 - h ^ 2) * ((angle q).1 ^ 2 + (angle q).2 ^ 2) ≤
          2 * dispersion g (angle q) := by linarith
      have hsqrt_le : √(2 * (1 - 2 * b) * (1 - h ^ 2)) * √((angle q).1 ^ 2 + (angle q).2 ^ 2) ≤
          √(2 * dispersion g (angle q)) := by
        rw [← Real.sqrt_mul hc_pos.le]
        exact Real.sqrt_le_sqrt h2disp
      have hinv_le : (√(2 * dispersion g (angle q)))⁻¹ ≤
          (√(2 * (1 - 2 * b) * (1 - h ^ 2)))⁻¹ * (√((angle q).1 ^ 2 + (angle q).2 ^ 2))⁻¹ := by
        rw [← mul_inv]
        exact inv_anti₀ (mul_pos (Real.sqrt_pos.mpr hc_pos) (Real.sqrt_pos.mpr hk2_pos)) hsqrt_le
      have hmax_le : max (D.Psi (angle q) 0 - realTrigPoly D.w (angle q)) 0 ≤ W :=
        max_le (hU1 (angle q) hq) hW
      calc max (D.Psi (angle q) 0 - realTrigPoly D.w (angle q)) 0 * moment g 0 q
          ≤ W * moment g 0 q := mul_le_mul_of_nonneg_right hmax_le (moment_nonneg g 0 q)
        _ ≤ W * (√(2 * dispersion g (angle q)))⁻¹ := mul_le_mul_of_nonneg_left hm0_le hW
        _ ≤ W * ((√(2 * (1 - 2 * b) * (1 - h ^ 2)))⁻¹ * (√((angle q).1 ^ 2 + (angle q).2 ^ 2))⁻¹) :=
            mul_le_mul_of_nonneg_left hinv_le hW
        _ = W / √(2 * (1 - 2 * b) * (1 - h ^ 2)) * (√((angle q).1 ^ 2 + (angle q).2 ^ 2))⁻¹ := by ring
  rw [zoneMean_const_mul] at hpw
  exact hpw.trans (mul_le_mul_of_nonneg_left (zoneMean_centralSquare_inv_norm_le t h0 h1)
    (div_nonneg hW (Real.sqrt_nonneg _)))

private lemma centralCharge_part2_le (t : ℕ) {g b : ℝ} (hg : 0 ≤ g) (hgb : g ≤ b) (hb : b < 1 / 2)
    {κ : Type} [Fintype κ] {r : ℕ} (D : OuterData κ r) {h : ℝ} (h0 : 0 < h)
    {V₂ V₄ T : ℝ} (hV₂ : 0 ≤ V₂) (hV₄ : 0 ≤ V₄) (hT : 0 ≤ T)
    (hU2 : ∀ k ∈ centralSquare h, -realTrigPoly D.b₂ k ≤ V₂ ∧ -realTrigPoly D.b₄ k ≤ V₄ ∧
      ∀ ω : ℝ, 0 < ω → D.Psi k ω - D.Psi k 0 ≤ T * ω) :
    zoneMean (L := side t) (centralSquare h) (fun q =>
        max (-realTrigPoly D.b₂ (angle q)) 0 * moment g 2 q +
          max (-realTrigPoly D.b₄ (angle q)) 0 * moment g 4 q +
          spectralIntegral (hamiltonian (side t) g) (fourierMode q)
            (fun ω => D.Psi (angle q) ω - D.Psi (angle q) 0)) ≤
      (V₂ * √(momentBound b 3) + V₄ * √(momentBound b 3 * momentBound b 5) + T) *
        (h + 1 / (side t : ℝ)) ^ 2 := by
  have hg' : g ≤ 1 / 2 := hgb.trans hb.le
  have hb' : b ≤ 1 / 2 := hb.le
  have hL := side_even t
  have h4 := four_le_side t
  have hH := hamiltonian_isHermitian (L := side t) g
  set C : ℝ := V₂ * √(momentBound b 3) + V₄ * √(momentBound b 3 * momentBound b 5) + T
  have hC_nonneg : 0 ≤ C := by
    have : 0 ≤ √(momentBound b 3) := Real.sqrt_nonneg _
    have : 0 ≤ √(momentBound b 3 * momentBound b 5) := Real.sqrt_nonneg _
    positivity
  have hpw :
      zoneMean (L := side t) (centralSquare h) (fun q =>
          max (-realTrigPoly D.b₂ (angle q)) 0 * moment g 2 q +
            max (-realTrigPoly D.b₄ (angle q)) 0 * moment g 4 q +
            spectralIntegral (hamiltonian (side t) g) (fourierMode q)
              (fun ω => D.Psi (angle q) ω - D.Psi (angle q) 0)) ≤
        zoneMean (L := side t) (centralSquare h) (fun _ => C * 1) := by
    apply zoneMean_mono
    intro q hq
    have hb2 : max (-realTrigPoly D.b₂ (angle q)) 0 * moment g 2 q ≤ V₂ * √(momentBound b 3) :=
      mul_le_mul (max_le (hU2 (angle q) hq).1 hV₂)
        (moment_two_le hL h4 hg hgb hb' q) (moment_nonneg g 2 q) hV₂
    have hb4 : max (-realTrigPoly D.b₄ (angle q)) 0 * moment g 4 q ≤
        V₄ * √(momentBound b 3 * momentBound b 5) :=
      mul_le_mul (max_le (hU2 (angle q) hq).2.1 hV₄)
        (moment_four_le hL h4 hg hgb hb' q) (moment_nonneg g 4 q) hV₄
    have hspec :
        spectralIntegral (hamiltonian (side t) g) (fourierMode q)
          (fun ω => D.Psi (angle q) ω - D.Psi (angle q) 0) ≤ T := by
      calc spectralIntegral (hamiltonian (side t) g) (fourierMode q)
            (fun ω => D.Psi (angle q) ω - D.Psi (angle q) 0)
          ≤ spectralIntegral (hamiltonian (side t) g) (fourierMode q) (fun ω => T * ω) :=
            spectralIntegral_mono hH (fourierMode q) fun ω hω => (hU2 (angle q) hq).2.2 ω hω
        _ = T * spectralIntegral (hamiltonian (side t) g) (fourierMode q) (fun ω => ω) :=
            spectralIntegral_const_mul hH (fourierMode q) T (fun ω => ω)
        _ = T * moment g 1 q := by rw [spectralIntegral_id_eq_moment_one]
        _ ≤ T * 1 := mul_le_mul_of_nonneg_left (moment_one_le hL h4 hg hg' q) hT
        _ = T := mul_one T
    rw [mul_one]
    exact add_le_add (add_le_add hb2 hb4) hspec
  rw [zoneMean_const_mul] at hpw
  exact hpw.trans (mul_le_mul_of_nonneg_left (zoneMean_centralSquare_one_le t h0) hC_nonneg)

private lemma centralCharge_le_eventually {g b : ℝ} (hg : 0 ≤ g) (hgb : g ≤ b) (hb : b < 1 / 2)
    {κ : Type} [Fintype κ] {r : ℕ} (D : OuterData κ r) {h : ℝ} (h0 : 0 < h) (h1 : h < 1)
    {W V₂ V₄ T : ℝ} (hW : 0 ≤ W) (hV₂ : 0 ≤ V₂) (hV₄ : 0 ≤ V₄) (hT : 0 ≤ T)
    (hU : ∀ k ∈ centralSquare h, D.Psi k 0 - realTrigPoly D.w k ≤ W ∧ -realTrigPoly D.b₂ k ≤ V₂ ∧
      -realTrigPoly D.b₄ k ≤ V₄ ∧ ∀ ω : ℝ, 0 < ω → D.Psi k ω - D.Psi k 0 ≤ T * ω) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, D.centralCharge (side t) g h ≤ chargeBound b h W V₂ V₄ T + ε := by
  set C : ℝ := V₂ * √(momentBound b 3) + V₄ * √(momentBound b 3 * momentBound b 5) + T
  let U : ℕ → ℝ := fun t =>
    (W / √(2 * (1 - 2 * b) * (1 - h ^ 2))) *
        (2 * h * Real.arsinh 1 / Real.pi + 12 / (Real.pi * √(side t : ℝ))) +
      C * (h + 1 / (side t : ℝ)) ^ 2
  have hle_U : ∀ t : ℕ, D.centralCharge (side t) g h ≤ U t := fun t =>
    add_le_add
      (centralCharge_part1_le t hg hgb hb D h0 h1 hW (fun k hk => (hU k hk).1))
      (centralCharge_part2_le t hg hgb hb D h0 hV₂ hV₄ hT (fun k hk => (hU k hk).2))
  have hU_tendsto : Tendsto U atTop (nhds (chargeBound b h W V₂ V₄ T)) := by
    have hpi_sqrt : Tendsto (fun t => Real.pi * √(side t : ℝ)) atTop atTop := by
      rw [tendsto_atTop]
      intro B
      filter_upwards [tendsto_atTop.mp tendsto_sqrt_side (B / Real.pi)] with t ht
      have hmul := mul_le_mul_of_nonneg_left ht Real.pi_pos.le
      rwa [mul_div_cancel₀ _ Real.pi_ne_zero] at hmul
    have hinv_sqrt : Tendsto (fun t => (12 : ℝ) / (Real.pi * √(side t : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hpi_sqrt
    have hinv_side : Tendsto (fun t => (1 : ℝ) / (side t : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_side
    have ht1 : Tendsto (fun t =>
        (W / √(2 * (1 - 2 * b) * (1 - h ^ 2))) *
          (2 * h * Real.arsinh 1 / Real.pi + 12 / (Real.pi * √(side t : ℝ))))
        atTop (nhds ((W / √(2 * (1 - 2 * b) * (1 - h ^ 2))) * (2 * h * Real.arsinh 1 / Real.pi + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hinv_sqrt)
    have ht2 : Tendsto (fun t => C * (h + 1 / (side t : ℝ)) ^ 2)
        atTop (nhds (C * (h + 0) ^ 2)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.add hinv_side).pow 2)
    have ht := ht1.add ht2
    have hlim_eq :
        (W / √(2 * (1 - 2 * b) * (1 - h ^ 2))) * (2 * h * Real.arsinh 1 / Real.pi + 0) +
          C * (h + 0) ^ 2 = chargeBound b h W V₂ V₄ T := by
      unfold chargeBound
      dsimp [C]
      ring
    rwa [hlim_eq] at ht
  intro ε hε
  filter_upwards [hU_tendsto.eventually
    (gt_mem_nhds (by linarith : chargeBound b h W V₂ V₄ T < chargeBound b h W V₂ V₄ T + ε))] with t ht
  exact (hle_U t).trans ht.le

/-! ### Part (b): Convergent subsequence of all moment coefficients -/

private lemma exists_subseq_momentCoeff_tendsto {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (φ : ℕ → ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ μ : ℕ → ℕ × ℕ → ℝ, ∀ n ≤ 5, ∀ l,
      Tendsto (fun j => momentCoeff (side (φ (ψ j))) g n l) atTop (nhds (μ n l)) := by
  set M : ℝ := 1 + momentBound (1 / 2) 5
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    unfold momentBound
    positivity
  let K := Set.Icc (-M) M
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let X := (ℕ × ℕ × ℕ) → K
  let f : ℕ → X := fun j p =>
    if hp : p.1 ≤ 5 then
      ⟨momentCoeff (side (φ j)) g p.1 p.2,
        abs_le.mp (abs_momentCoeff_le (side_even (φ j)) (four_le_side (φ j)) hg hg' hp p.2)⟩
    else ⟨0, by constructor <;> linarith⟩
  obtain ⟨a, _, ψ, hψ, ha⟩ := isCompact_univ.tendsto_subseq (fun j => Set.mem_univ (f j))
  refine ⟨ψ, hψ, fun n l => (a (n, l)).val, fun n hn l => ?_⟩
  have hcoord : Tendsto (fun j => f (ψ j) (n, l)) atTop (nhds (a (n, l))) :=
    (tendsto_pi_nhds.mp ha) (n, l)
  have hval : Tendsto (fun j => (f (ψ j) (n, l)).val) atTop (nhds (a (n, l)).val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hcoord
  refine hval.congr fun j => ?_
  simp [f, hn]

/-! ### Continuity, measurability, and integrability on the outer zone -/

private lemma continuous_dispersion (g : ℝ) : Continuous (dispersion g) := by
  unfold dispersion
  exact (continuous_const.mul ((continuous_const.sub (Real.continuous_cos.comp continuous_fst)).sub
    (Real.continuous_cos.comp continuous_snd))).sub
    (continuous_const.mul (continuous_const.sub
      ((Real.continuous_cos.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd))))

private lemma continuous_momentPoly (n : ℕ) (μ : ℕ × ℕ → ℝ) : Continuous (momentPoly n μ) := by
  unfold momentPoly
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_fst))).mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_snd))

private lemma abs_momentPoly_le (n : ℕ) (μ : ℕ × ℕ → ℝ) (k : ℝ × ℝ) :
    |momentPoly n μ k| ≤ ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), 4 * |μ (i, j)| := by
  unfold momentPoly
  calc |∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
          (if i = 0 then (1 : ℝ) else 2) * (if j = 0 then (1 : ℝ) else 2) *
            μ (i, j) * Real.cos (i * k.1) * Real.cos (j * k.2)|
      ≤ ∑ i ∈ range (n + 1), |∑ j ∈ range (n + 1),
          (if i = 0 then (1 : ℝ) else 2) * (if j = 0 then (1 : ℝ) else 2) *
            μ (i, j) * Real.cos (i * k.1) * Real.cos (j * k.2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
          |(if i = 0 then (1 : ℝ) else 2) * (if j = 0 then (1 : ℝ) else 2) *
            μ (i, j) * Real.cos (i * k.1) * Real.cos (j * k.2)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), 4 * |μ (i, j)| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        simp only [abs_mul]
        have hi : |(if i = 0 then (1 : ℝ) else 2)| ≤ 2 := by split_ifs <;> norm_num
        have hj : |(if j = 0 then (1 : ℝ) else 2)| ≤ 2 := by split_ifs <;> norm_num
        have hc1 : |Real.cos (i * k.1)| ≤ 1 := Real.abs_cos_le_one _
        have hc2 : |Real.cos (j * k.2)| ≤ 1 := Real.abs_cos_le_one _
        have h1 : |(if i = 0 then (1 : ℝ) else 2)| * |(if j = 0 then (1 : ℝ) else 2)| ≤ 4 := by
          nlinarith [abs_nonneg (if i = 0 then (1 : ℝ) else 2), abs_nonneg (if j = 0 then (1 : ℝ) else 2)]
        have h2 : |Real.cos (i * k.1)| * |Real.cos (j * k.2)| ≤ 1 := by
          nlinarith [abs_nonneg (Real.cos (i * k.1)), abs_nonneg (Real.cos (j * k.2))]
        have h3 : |(if i = 0 then (1 : ℝ) else 2)| * |(if j = 0 then (1 : ℝ) else 2)| * |μ (i, j)| ≤
            4 * |μ (i, j)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        calc |(if i = 0 then (1 : ℝ) else 2)| * |(if j = 0 then (1 : ℝ) else 2)| *
                |μ (i, j)| * |Real.cos (i * k.1)| * |Real.cos (j * k.2)|
            = (|(if i = 0 then (1 : ℝ) else 2)| * |(if j = 0 then (1 : ℝ) else 2)| * |μ (i, j)|) *
                (|Real.cos (i * k.1)| * |Real.cos (j * k.2)|) := by ring
          _ ≤ (4 * |μ (i, j)|) * 1 := mul_le_mul h3 h2 (by positivity) (by positivity)
          _ = 4 * |μ (i, j)| := mul_one _

private lemma abs_momentPoly_sub_le (n : ℕ) (μ₁ μ₂ : ℕ × ℕ → ℝ) (k : ℝ × ℝ) :
    |momentPoly n μ₁ k - momentPoly n μ₂ k| ≤
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), 4 * |μ₁ (i, j) - μ₂ (i, j)| := by
  have heq : momentPoly n μ₁ k - momentPoly n μ₂ k = momentPoly n (fun l => μ₁ l - μ₂ l) k := by
    unfold momentPoly
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [heq]
  exact abs_momentPoly_le n (fun l => μ₁ l - μ₂ l) k

private lemma isClosed_centralSquare (h : ℝ) : IsClosed (centralSquare h) :=
  (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).inter
    (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)

private lemma measurableSet_outerZone (h : ℝ) : MeasurableSet (outerZone h) :=
  (measurableSet_Icc.prod measurableSet_Icc).diff (isClosed_centralSquare h).measurableSet

private lemma volume_Icc_prod_lt_top :
    MeasureTheory.volume (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) < ⊤ := by
  change (MeasureTheory.volume.prod MeasureTheory.volume)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) < ⊤
  rw [MeasureTheory.Measure.prod_prod, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma volume_outerZone_lt_top (h : ℝ) : MeasureTheory.volume (outerZone h) < ⊤ :=
  lt_of_le_of_lt (MeasureTheory.measure_mono Set.diff_subset) volume_Icc_prod_lt_top

private lemma volume_fst_eq_const_zero (c : ℝ) :
    MeasureTheory.volume {k : ℝ × ℝ | k.1 = c} = 0 := by
  have heq : {k : ℝ × ℝ | k.1 = c} = ({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
    ext ⟨x, y⟩; simp
  rw [heq]
  change (MeasureTheory.volume.prod MeasureTheory.volume) (({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0
  rw [MeasureTheory.Measure.prod_prod, MeasureTheory.measure_singleton, zero_mul]

private lemma volume_snd_eq_const_zero (c : ℝ) :
    MeasureTheory.volume {k : ℝ × ℝ | k.2 = c} = 0 := by
  have heq : {k : ℝ × ℝ | k.2 = c} = (Set.univ : Set ℝ) ×ˢ ({c} : Set ℝ) := by
    ext ⟨x, y⟩; simp
  rw [heq]
  change (MeasureTheory.volume.prod MeasureTheory.volume) ((Set.univ : Set ℝ) ×ˢ ({c} : Set ℝ)) = 0
  rw [MeasureTheory.Measure.prod_prod, MeasureTheory.measure_singleton, mul_zero]

private lemma integrableOn_of_continuousOn_diff_null {h : ℝ} {Z : Set (ℝ × ℝ)}
    (hZ_closed : IsClosed Z) (hZ_null : MeasureTheory.volume Z = 0) {F : ℝ × ℝ → ℝ} {M : ℝ}
    (hcont : ContinuousOn F (outerZone h \ Z)) (hbound : ∀ k ∈ outerZone h, |F k| ≤ M) :
    MeasureTheory.IntegrableOn F (outerZone h) := by
  haveI : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (outerZone h)) :=
    ⟨by rw [MeasureTheory.Measure.restrict_apply_univ]; exact volume_outerZone_lt_top h⟩
  have hae_eq : outerZone h \ Z =ᵐ[MeasureTheory.volume] outerZone h := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [Set.diff_eq_empty.mpr Set.diff_subset]
      exact MeasureTheory.measure_empty
    · exact MeasureTheory.measure_mono_null (fun x hx => by
        by_contra hnot
        exact hx.2 ⟨hx.1, hnot⟩) hZ_null
  have hrestrict : MeasureTheory.volume.restrict (outerZone h) =
      MeasureTheory.volume.restrict (outerZone h \ Z) :=
    (MeasureTheory.Measure.restrict_congr_set hae_eq).symm
  have hmeas : MeasureTheory.AEStronglyMeasurable F (MeasureTheory.volume.restrict (outerZone h)) := by
    rw [hrestrict]
    exact hcont.aestronglyMeasurable ((measurableSet_outerZone h).diff hZ_closed.measurableSet)
  refine (MeasureTheory.integrable_const (max M 0)).mono' hmeas ?_
  rw [MeasureTheory.ae_iff]
  rw [MeasureTheory.Measure.restrict_apply' (measurableSet_outerZone h)]
  refine MeasureTheory.measure_mono_null (fun k ⟨hk1, hk2⟩ => ?_) MeasureTheory.measure_empty
  exact absurd (by
    rw [Real.norm_eq_abs]
    exact (hbound k hk2).trans (le_max_left M 0)) hk1

/-! ### 2D Riemann sum convergence on the outer zone via dominated convergence -/

private def cell1D (t : ℕ) (q : ZMod (side t)) : Set ℝ :=
  Set.Ioc (((q.valMinAbs : ℝ) - 1) * (2 * Real.pi / (side t : ℝ)))
    ((q.valMinAbs : ℝ) * (2 * Real.pi / (side t : ℝ)))

private def cell (t : ℕ) (q : Site (side t)) : Set (ℝ × ℝ) :=
  cell1D t q.1 ×ˢ cell1D t q.2

private def torusBox : Set (ℝ × ℝ) :=
  Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi

private lemma measurableSet_cell (t : ℕ) (q : Site (side t)) : MeasurableSet (cell t q) :=
  measurableSet_Ioc.prod measurableSet_Ioc

private lemma measurableSet_torusBox : MeasurableSet torusBox :=
  measurableSet_Ioc.prod measurableSet_Ioc

private lemma volume_torusBox_lt_top : MeasureTheory.volume torusBox < ⊤ := by
  change (MeasureTheory.volume.prod MeasureTheory.volume)
      (Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi) < ⊤
  rw [MeasureTheory.Measure.prod_prod, Real.volume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma cell1D_subset_Ioc (t : ℕ) (q : ZMod (side t)) :
    cell1D t q ⊆ Set.Ioc (-Real.pi) Real.pi := by
  intro x hx
  have hq := valMinAbs_bounds t q
  have hside : (side t : ℝ) = 2 * ((t + 2 : ℕ) : ℝ) := by unfold side; push_cast; ring
  have hδ : 2 * Real.pi / (side t : ℝ) = Real.pi / ((t + 2 : ℕ) : ℝ) := by
    rw [hside]; field_simp
  have hδ_pos : 0 < Real.pi / ((t + 2 : ℕ) : ℝ) := by positivity
  have h1 : -((t + 2 : ℕ) : ℝ) ≤ (q.valMinAbs : ℝ) - 1 := by
    have : -((t + 2 : ℕ) : ℤ) ≤ q.valMinAbs - 1 := by omega
    exact_mod_cast this
  have h2 : (q.valMinAbs : ℝ) ≤ ((t + 2 : ℕ) : ℝ) := by exact_mod_cast hq.2
  dsimp [cell1D] at hx
  rw [hδ] at hx
  refine ⟨?_, ?_⟩
  · have hleft : -Real.pi ≤ ((q.valMinAbs : ℝ) - 1) * (Real.pi / ((t + 2 : ℕ) : ℝ)) := by
      have hm : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) := by positivity
      calc -Real.pi = -((t + 2 : ℕ) : ℝ) * (Real.pi / ((t + 2 : ℕ) : ℝ)) := by field_simp
        _ ≤ ((q.valMinAbs : ℝ) - 1) * (Real.pi / ((t + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 hδ_pos.le
    linarith [hx.1]
  · have hright : (q.valMinAbs : ℝ) * (Real.pi / ((t + 2 : ℕ) : ℝ)) ≤ Real.pi := by
      have hm : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) := by positivity
      calc (q.valMinAbs : ℝ) * (Real.pi / ((t + 2 : ℕ) : ℝ))
          ≤ ((t + 2 : ℕ) : ℝ) * (Real.pi / ((t + 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h2 hδ_pos.le
        _ = Real.pi := by field_simp
    linarith [hx.2]

private lemma cell_subset_torusBox (t : ℕ) (q : Site (side t)) : cell t q ⊆ torusBox :=
  Set.prod_mono (cell1D_subset_Ioc t q.1) (cell1D_subset_Ioc t q.2)

private lemma volume_cell_toReal (t : ℕ) (q : Site (side t)) :
    (MeasureTheory.volume (cell t q)).toReal = 4 * Real.pi ^ 2 / (side t : ℝ) ^ 2 := by
  have hδ : (0 : ℝ) < 2 * Real.pi / (side t : ℝ) := by
    have := side_pos t; positivity
  change ((MeasureTheory.volume.prod MeasureTheory.volume) (cell1D t q.1 ×ˢ cell1D t q.2)).toReal = _
  rw [MeasureTheory.Measure.prod_prod]
  dsimp [cell1D]
  rw [Real.volume_Ioc, Real.volume_Ioc]
  have hsub1 : (q.1.valMinAbs : ℝ) * (2 * Real.pi / (side t : ℝ)) -
      ((q.1.valMinAbs : ℝ) - 1) * (2 * Real.pi / (side t : ℝ)) = 2 * Real.pi / (side t : ℝ) := by ring
  have hsub2 : (q.2.valMinAbs : ℝ) * (2 * Real.pi / (side t : ℝ)) -
      ((q.2.valMinAbs : ℝ) - 1) * (2 * Real.pi / (side t : ℝ)) = 2 * Real.pi / (side t : ℝ) := by ring
  rw [hsub1, hsub2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le]
  ring

private lemma cell1D_unique {t : ℕ} {q₁ q₂ : ZMod (side t)} {x : ℝ}
    (h1 : x ∈ cell1D t q₁) (h2 : x ∈ cell1D t q₂) : q₁ = q₂ := by
  have hδ : (0 : ℝ) < 2 * Real.pi / (side t : ℝ) := by
    have := side_pos t; positivity
  dsimp [cell1D] at h1 h2
  have ha12 : (q₁.valMinAbs : ℝ) - 1 < (q₂.valMinAbs : ℝ) := by
    nlinarith [h1.1, h2.2]
  have ha21 : (q₂.valMinAbs : ℝ) - 1 < (q₁.valMinAbs : ℝ) := by
    nlinarith [h2.1, h1.2]
  have hi12 : q₁.valMinAbs - 1 < q₂.valMinAbs := by exact_mod_cast ha12
  have hi21 : q₂.valMinAbs - 1 < q₁.valMinAbs := by exact_mod_cast ha21
  have heq : q₁.valMinAbs = q₂.valMinAbs := by omega
  rw [← ZMod.coe_valMinAbs q₁, ← ZMod.coe_valMinAbs q₂, heq]

private lemma cell_unique {t : ℕ} {q₁ q₂ : Site (side t)} {x : ℝ × ℝ}
    (h1 : x ∈ cell t q₁) (h2 : x ∈ cell t q₂) : q₁ = q₂ :=
  Prod.ext (cell1D_unique h1.1 h2.1) (cell1D_unique h1.2 h2.2)

private lemma exists_mem_cell1D (t : ℕ) {x : ℝ} (hx : x ∈ Set.Ioc (-Real.pi) Real.pi) :
    ∃ q : ZMod (side t), x ∈ cell1D t q := by
  have hside : (side t : ℝ) = 2 * ((t + 2 : ℕ) : ℝ) := by unfold side; push_cast; ring
  set δ : ℝ := 2 * Real.pi / (side t : ℝ)
  have hδ_pos : 0 < δ := by have := side_pos t; positivity
  have hδ_eq : δ = Real.pi / ((t + 2 : ℕ) : ℝ) := by dsimp [δ]; rw [hside]; field_simp
  set a : ℤ := Int.ceil (x / δ)
  have ha_ge : x / δ ≤ (a : ℝ) := Int.le_ceil (x / δ)
  have ha_lt : (a : ℝ) < x / δ + 1 := Int.ceil_lt_add_one (x / δ)
  have hlow : -((t + 2 : ℕ) : ℝ) < x / δ := by
    rw [hδ_eq]
    have hm : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) := by positivity
    rw [lt_div_iff₀ (by positivity)]
    have : -((t + 2 : ℕ) : ℝ) * (Real.pi / ((t + 2 : ℕ) : ℝ)) = -Real.pi := by field_simp
    linarith [hx.1]
  have hhigh : x / δ ≤ ((t + 2 : ℕ) : ℝ) := by
    rw [hδ_eq]
    have hm : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ (by positivity)]
    have : ((t + 2 : ℕ) : ℝ) * (Real.pi / ((t + 2 : ℕ) : ℝ)) = Real.pi := by field_simp
    linarith [hx.2]
  have ha1 : -((t + 2 : ℕ) : ℤ) < a := by
    have : -((t + 2 : ℕ) : ℝ) < (a : ℝ) := lt_of_lt_of_le hlow ha_ge
    exact_mod_cast this
  have ha2 : a ≤ ((t + 2 : ℕ) : ℤ) := Int.ceil_le.mpr (by exact_mod_cast hhigh)
  refine ⟨(a : ZMod (side t)), ?_⟩
  dsimp [cell1D]
  rw [valMinAbs_intCast_of_mem ha1 ha2]
  refine ⟨?_, ?_⟩
  · have : ((a : ℝ) - 1) * δ < (x / δ) * δ := mul_lt_mul_of_pos_right (by linarith) hδ_pos
    rwa [div_mul_cancel₀ _ hδ_pos.ne'] at this
  · have : (x / δ) * δ ≤ (a : ℝ) * δ := mul_le_mul_of_nonneg_right ha_ge hδ_pos.le
    rwa [div_mul_cancel₀ _ hδ_pos.ne'] at this

private lemma exists_mem_cell (t : ℕ) {x : ℝ × ℝ} (hx : x ∈ torusBox) :
    ∃ q : Site (side t), x ∈ cell t q := by
  obtain ⟨q₁, hq₁⟩ := exists_mem_cell1D t hx.1
  obtain ⟨q₂, hq₂⟩ := exists_mem_cell1D t hx.2
  exact ⟨(q₁, q₂), ⟨hq₁, hq₂⟩⟩

private lemma dist_angle_le_of_mem_cell {t : ℕ} {q : Site (side t)} {x : ℝ × ℝ} (hx : x ∈ cell t q) :
    dist (angle q) x ≤ 2 * Real.pi / (side t : ℝ) := by
  have hδ : (0 : ℝ) < 2 * Real.pi / (side t : ℝ) := by have := side_pos t; positivity
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have h1 : |(angle q).1 - x.1| ≤ 2 * Real.pi / (side t : ℝ) := by
    have hx1 := hx.1
    dsimp [cell1D] at hx1
    have ha1 : (angle q).1 = (q.1.valMinAbs : ℝ) * (2 * Real.pi / (side t : ℝ)) := by
      unfold angle; dsimp; ring
    rw [ha1, abs_le]
    constructor <;> linarith [hx1.1, hx1.2]
  have h2 : |(angle q).2 - x.2| ≤ 2 * Real.pi / (side t : ℝ) := by
    have hx2 := hx.2
    dsimp [cell1D] at hx2
    have ha2 : (angle q).2 = (q.2.valMinAbs : ℝ) * (2 * Real.pi / (side t : ℝ)) := by
      unfold angle; dsimp; ring
    rw [ha2, abs_le]
    constructor <;> linarith [hx2.1, hx2.2]
  exact max_le h1 h2

private lemma tendsto_zoneMean_outerZone {h : ℝ} (h0 : 0 < h) (h1 : h < 1)
    {Z : Set (ℝ × ℝ)} (hZ_closed : IsClosed Z) (hZ_null : MeasureTheory.volume Z = 0)
    {F : ℝ × ℝ → ℝ} {M : ℝ}
    (hcont : ContinuousOn F (outerZone h \ Z)) (hbound : ∀ k ∈ outerZone h, |F k| ≤ M) :
    Tendsto (fun t => zoneMean (L := side t) (outerZone h) (fun q => F (angle q)))
      atTop (nhds ((1 / (4 * Real.pi ^ 2)) * ∫ k in outerZone h, F k)) := by
  classical
  haveI : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict torusBox) :=
    ⟨by rw [MeasureTheory.Measure.restrict_apply_univ]; exact volume_torusBox_lt_top⟩
  let g_step : ℕ → ℝ × ℝ → ℝ := fun t x =>
    ∑ q : Site (side t),
      (cell t q).indicator (fun _ => if angle q ∈ outerZone h then F (angle q) else 0) x
  have hstep_int : ∀ t : ℕ,
      ∫ x in torusBox, g_step t x =
        4 * Real.pi ^ 2 * zoneMean (L := side t) (outerZone h) (fun q => F (angle q)) := by
    intro t
    have hint_term : ∀ q ∈ (Finset.univ : Finset (Site (side t))),
        MeasureTheory.Integrable
          ((cell t q).indicator (fun _ => if angle q ∈ outerZone h then F (angle q) else 0))
          (MeasureTheory.volume.restrict torusBox) := fun q _ =>
      (MeasureTheory.integrable_const _).indicator (measurableSet_cell t q)
    dsimp [g_step]
    rw [MeasureTheory.integral_finset_sum _ hint_term]
    unfold zoneMean
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [MeasureTheory.setIntegral_indicator (measurableSet_cell t q),
      Set.inter_eq_right.mpr (cell_subset_torusBox t q),
      MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      volume_cell_toReal t q]
    ring
  have hstep_eval : ∀ (t : ℕ) {x : ℝ × ℝ} {q : Site (side t)}, x ∈ cell t q →
      g_step t x = if angle q ∈ outerZone h then F (angle q) else 0 := by
    intro t x q hxq
    dsimp [g_step]
    rw [Finset.sum_eq_single q]
    · exact Set.indicator_of_mem hxq _
    · intro q' _ hne
      apply Set.indicator_of_notMem
      intro hxq'
      exact hne (cell_unique hxq' hxq)
    · intro hnot
      exact absurd (Finset.mem_univ q) hnot
  have hstep_meas : ∀ t : ℕ,
      MeasureTheory.AEStronglyMeasurable (g_step t) (MeasureTheory.volume.restrict torusBox) := by
    intro t
    exact (Finset.measurable_sum Finset.univ fun q _ =>
      measurable_const.indicator (measurableSet_cell t q)).aestronglyMeasurable
  have hstep_bound : ∀ t : ℕ, ∀ᵐ x ∂(MeasureTheory.volume.restrict torusBox),
      ‖g_step t x‖ ≤ max M 0 := by
    intro t
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ torusBox
    · obtain ⟨q, hxq⟩ := exists_mem_cell t hx
      rw [hstep_eval t hxq]
      split_ifs with hq
      · exact (hbound (angle q) hq).trans (le_max_left M 0)
      · simp [le_max_right M 0]
    · have hzero : g_step t x = 0 := by
        dsimp [g_step]
        refine Finset.sum_eq_zero fun q _ => Set.indicator_of_notMem (fun hmem => hx (cell_subset_torusBox t q hmem)) _
      rw [hzero, abs_zero]
      exact le_max_right M 0
  let bad : Set (ℝ × ℝ) :=
    Z ∪ {k | k.1 = -Real.pi} ∪ {k | k.1 = Real.pi} ∪ {k | k.2 = -Real.pi} ∪ {k | k.2 = Real.pi} ∪
      {k | k.1 = -(Real.pi * h)} ∪ {k | k.1 = Real.pi * h} ∪
      {k | k.2 = -(Real.pi * h)} ∪ {k | k.2 = Real.pi * h}
  have hbad_null : MeasureTheory.volume bad = 0 := by
    dsimp [bad]
    refine MeasureTheory.measure_union_null ?_ (volume_snd_eq_const_zero _)
    refine MeasureTheory.measure_union_null ?_ (volume_snd_eq_const_zero _)
    refine MeasureTheory.measure_union_null ?_ (volume_fst_eq_const_zero _)
    refine MeasureTheory.measure_union_null ?_ (volume_fst_eq_const_zero _)
    refine MeasureTheory.measure_union_null ?_ (volume_snd_eq_const_zero _)
    refine MeasureTheory.measure_union_null ?_ (volume_snd_eq_const_zero _)
    refine MeasureTheory.measure_union_null ?_ (volume_fst_eq_const_zero _)
    exact MeasureTheory.measure_union_null hZ_null (volume_fst_eq_const_zero _)
  have hδ_zero : Tendsto (fun t => 2 * Real.pi / (side t : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_side
  have hlim : ∀ᵐ x ∂(MeasureTheory.volume.restrict torusBox),
      Tendsto (fun t => g_step t x) atTop (nhds ((outerZone h).indicator F x)) := by
    rw [MeasureTheory.ae_iff, MeasureTheory.Measure.restrict_apply' measurableSet_torusBox]
    refine MeasureTheory.measure_mono_null (fun x ⟨hx_not, hxS⟩ => ?_) hbad_null
    by_contra hx_nbad
    apply hx_not
    have hxZ : x ∉ Z := fun hmem => hx_nbad (by simp [bad, hmem])
    have hx1_ne_pih : |x.1| ≠ Real.pi * h := by
      intro habs
      rcases abs_eq (by positivity : 0 ≤ Real.pi * h) |>.mp habs with hpos | hneg
      · exact hx_nbad (by simp [bad, hpos])
      · exact hx_nbad (by simp [bad, hneg])
    have hx2_ne_pih : |x.2| ≠ Real.pi * h := by
      intro habs
      rcases abs_eq (by positivity : 0 ≤ Real.pi * h) |>.mp habs with hpos | hneg
      · exact hx_nbad (by simp [bad, hpos])
      · exact hx_nbad (by simp [bad, hneg])
    let q_of : (t : ℕ) → Site (side t) := fun t => (exists_mem_cell t hxS).choose
    have hq_of : ∀ t, x ∈ cell t (q_of t) := fun t => (exists_mem_cell t hxS).choose_spec
    have hdist_le : ∀ t, dist (angle (q_of t)) x ≤ 2 * Real.pi / (side t : ℝ) :=
      fun t => dist_angle_le_of_mem_cell (hq_of t)
    by_cases hU : x ∈ centralSquare h
    · have h1lt : |x.1| < Real.pi * h := lt_of_le_of_ne hU.1 hx1_ne_pih
      have h2lt : |x.2| < Real.pi * h := lt_of_le_of_ne hU.2 hx2_ne_pih
      set η : ℝ := min (Real.pi * h - |x.1|) (Real.pi * h - |x.2|)
      have hη : 0 < η := lt_min (sub_pos.mpr h1lt) (sub_pos.mpr h2lt)
      have hx_nout : x ∉ outerZone h := fun hmem => hmem.2 hU
      rw [Set.indicator_of_notMem hx_nout]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hδ_zero.eventually (gt_mem_nhds hη)] with t ht
      rw [hstep_eval t (hq_of t)]
      have hd := lt_of_le_of_lt (hdist_le t) ht
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
      have hd1 : |(angle (q_of t)).1 - x.1| < Real.pi * h - |x.1| :=
        lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hd (min_le_left _ _))
      have hd2 : |(angle (q_of t)).2 - x.2| < Real.pi * h - |x.2| :=
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hd (min_le_right _ _))
      have hqU : angle (q_of t) ∈ centralSquare h := by
        refine ⟨?_, ?_⟩
        · have htri : |(angle (q_of t)).1| ≤ |(angle (q_of t)).1 - x.1| + |x.1| := by
            simpa [sub_add_cancel] using abs_add_le ((angle (q_of t)).1 - x.1) x.1
          linarith
        · have htri : |(angle (q_of t)).2| ≤ |(angle (q_of t)).2 - x.2| + |x.2| := by
            simpa [sub_add_cancel] using abs_add_le ((angle (q_of t)).2 - x.2) x.2
          linarith
      have hqnout : angle (q_of t) ∉ outerZone h := fun hmem => hmem.2 hqU
      rw [if_neg hqnout]
    · have hx_out : x ∈ outerZone h := ⟨⟨⟨hxS.1.1.le, hxS.1.2⟩, ⟨hxS.2.1.le, hxS.2.2⟩⟩, hU⟩
      rw [Set.indicator_of_mem hx_out]
      have hgt : Real.pi * h < |x.1| ∨ Real.pi * h < |x.2| := by
        by_contra hnot
        push_neg at hnot
        exact hU hnot
      obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp hZ_closed.isOpen_compl x hxZ
      set r₂ : ℝ := max (|x.1| - Real.pi * h) (|x.2| - Real.pi * h)
      have hr₂ : 0 < r₂ := by
        rcases hgt with hlt | hlt
        · exact lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_left _ _)
        · exact lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_right _ _)
      set r : ℝ := min r₁ r₂
      have hr : 0 < r := lt_min hr₁ hr₂
      have hev_mem : ∀ᶠ t in atTop, angle (q_of t) ∈ outerZone h \ Z := by
        filter_upwards [hδ_zero.eventually (gt_mem_nhds hr)] with t ht
        have hd : dist (angle (q_of t)) x < r := lt_of_le_of_lt (hdist_le t) ht
        have hnotZ : angle (q_of t) ∉ Z :=
          hball (Metric.mem_ball.mpr (lt_of_lt_of_le hd (min_le_left _ _)))
        have hnotU : angle (q_of t) ∉ centralSquare h := by
          intro hqU
          have hdr2 : dist (angle (q_of t)) x < r₂ := lt_of_lt_of_le hd (min_le_right _ _)
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdr2
          rcases le_total (|x.2| - Real.pi * h) (|x.1| - Real.pi * h) with hle | hle
          · have hr2_eq : r₂ = |x.1| - Real.pi * h := max_eq_left hle
            have hd1 : |(angle (q_of t)).1 - x.1| < |x.1| - Real.pi * h :=
              lt_of_le_of_lt (le_max_left _ _) (hr2_eq ▸ hdr2)
            have htri : |x.1| ≤ |-((angle (q_of t)).1 - x.1)| + |(angle (q_of t)).1| := by
              simpa [neg_sub, sub_add_cancel] using
                abs_add_le (-((angle (q_of t)).1 - x.1)) (angle (q_of t)).1
            rw [abs_neg] at htri
            linarith [hqU.1]
          · have hr2_eq : r₂ = |x.2| - Real.pi * h := max_eq_right hle
            have hd2 : |(angle (q_of t)).2 - x.2| < |x.2| - Real.pi * h :=
              lt_of_le_of_lt (le_max_right _ _) (hr2_eq ▸ hdr2)
            have htri : |x.2| ≤ |-((angle (q_of t)).2 - x.2)| + |(angle (q_of t)).2| := by
              simpa [neg_sub, sub_add_cancel] using
                abs_add_le (-((angle (q_of t)).2 - x.2)) (angle (q_of t)).2
            rw [abs_neg] at htri
            linarith [hqU.2]
        exact ⟨⟨angle_mem_Icc t (q_of t), hnotU⟩, hnotZ⟩
      have hang_tendsto : Tendsto (fun t => angle (q_of t)) atTop (nhds x) := by
        rw [tendsto_iff_dist_tendsto_zero]
        exact squeeze_zero (fun _ => dist_nonneg) hdist_le hδ_zero
      have hwithin : Tendsto (fun t => angle (q_of t)) atTop (nhdsWithin x (outerZone h \ Z)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hang_tendsto hev_mem
      have hF_tendsto : Tendsto (fun t => F (angle (q_of t))) atTop (nhds (F x)) :=
        (hcont x ⟨hx_out, hxZ⟩).tendsto.comp hwithin
      refine hF_tendsto.congr' ?_
      filter_upwards [hev_mem] with t ht
      rw [hstep_eval t (hq_of t), if_pos ht.1]
  have hdct : Tendsto (fun t => ∫ x in torusBox, g_step t x) atTop
      (nhds (∫ x in torusBox, (outerZone h).indicator F x)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => max M 0)
      hstep_meas (MeasureTheory.integrable_const _) hstep_bound hlim
  have hint_eq : ∫ x in torusBox, (outerZone h).indicator F x = ∫ x in outerZone h, F x := by
    rw [MeasureTheory.setIntegral_indicator (measurableSet_outerZone h)]
    apply MeasureTheory.setIntegral_congr_set
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [Set.diff_eq_empty.mpr Set.inter_subset_right]
      exact MeasureTheory.measure_empty
    · have hsub : outerZone h \ (torusBox ∩ outerZone h) ⊆
          {k : ℝ × ℝ | k.1 = -Real.pi} ∪ {k : ℝ × ℝ | k.2 = -Real.pi} := by
        intro k hk
        have hbox := hk.1.1
        by_contra hnot
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or] at hnot
        have hk1 : -Real.pi < k.1 := lt_of_le_of_ne hbox.1.1 (Ne.symm hnot.1)
        have hk2 : -Real.pi < k.2 := lt_of_le_of_ne hbox.2.1 (Ne.symm hnot.2)
        exact hk.2 ⟨⟨⟨hk1, hbox.1.2⟩, ⟨hk2, hbox.2.2⟩⟩, hk.1⟩
      exact MeasureTheory.measure_mono_null hsub
        (MeasureTheory.measure_union_null (volume_fst_eq_const_zero _) (volume_snd_eq_const_zero _))
  rw [hint_eq] at hdct
  have hpi2 : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  have hscaled := hdct.const_mul (1 / (4 * Real.pi ^ 2))
  refine hscaled.congr fun t => ?_
  rw [hstep_int t]
  field_simp

/-! ### Main theorem -/

/-- The proof of `theorem_1_2_continuum_limit`, see `MainTheorems.lean`. -/
theorem theorem_1_2_continuum_limit_proof (hg : 0 ≤ g) {b : ℝ} (hgb : g ≤ b) (hb : b < 1 / 2)
    {κ : Type} [Fintype κ] {r : ℕ} (D : OuterData κ r) {h : ℝ} (h0 : 0 < h) (h1 : h < 1)
    (hD : D.IsCertificate h) (hreg : D.PricesRegular h) {W V₂ V₄ T : ℝ} (hW : 0 ≤ W) (hV₂ : 0 ≤ V₂) (hV₄ : 0 ≤ V₄)
    (hT : 0 ≤ T) (hU : ∀ k ∈ centralSquare h, D.Psi k 0 - realTrigPoly D.w k ≤ W ∧ -realTrigPoly D.b₂ k ≤ V₂ ∧
      -realTrigPoly D.b₄ k ≤ V₄ ∧ ∀ ω : ℝ, 0 < ω → D.Psi k ω - D.Psi k 0 ≤ T * ω) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, D.centralCharge (side t) g h ≤ chargeBound b h W V₂ V₄ T + ε) ∧
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ μ : ℕ → ℕ × ℕ → ℝ, ∀ n ≤ 5, ∀ l,
      Tendsto (fun j => momentCoeff (side (φ (ψ j))) g n l) atTop (nhds (μ n l))) ∧
    (∀ (φ : ℕ → ℕ) (μ : ℕ → ℕ × ℕ → ℝ), StrictMono φ →
      (∀ n ≤ 5, ∀ l, Tendsto (fun j => momentCoeff (side (φ j)) g n l) atTop (nhds (μ n l))) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        -(1 / (4 * Real.pi ^ 2)) * (∫ k in outerZone h, (D.price 0 k / (2 * dispersion g k) +
              (D.price 1 k * momentPoly 1 (μ 1) k + D.price 3 k * momentPoly 3 (μ 3) k +
                D.price 5 k * momentPoly 5 (μ 5) k))) -
            ((D.w.sum fun l a => a.1 * μ 0 (l.1.natAbs, l.2.natAbs)) +
              (D.b₂.sum fun l a => a.1 * μ 2 (l.1.natAbs, l.2.natAbs)) +
              (D.b₄.sum fun l a => a.1 * μ 4 (l.1.natAbs, l.2.natAbs))) -
            chargeBound b h W V₂ V₄ T - ε ≤
          (D.s + D.α₀) * magnetizationSq (side (φ j)) g) ∧
    MeasureTheory.IntegrableOn (fun k => D.price 0 k / (2 * dispersion g k)) (outerZone h) ∧
    ∀ (n : ℕ) (μ : ℕ × ℕ → ℝ), n ∈ ({1, 3, 5} : Finset ℕ) →
      MeasureTheory.IntegrableOn (fun k => D.price n k * momentPoly n μ k) (outerZone h) := by
  have hg_lt : g < 1 / 2 := lt_of_le_of_lt hgb hb
  have hg_le : g ≤ 1 / 2 := hg_lt.le
  obtain ⟨Z, B, hZ_closed, hZ_null, hB⟩ := hreg
  have hpart_a := centralCharge_le_eventually hg hgb hb D h0 h1 hW hV₂ hV₄ hT hU
  have hc0_pos : 0 < 2 * (1 - 2 * b) * (1 - Real.cos (Real.pi * h)) :=
    (dispersion_ge_on_outerZone hg hgb hb h0 h1 (k := (Real.pi, 0))
      ⟨⟨⟨by linarith [Real.pi_pos], le_refl _⟩, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩,
        fun hmem => by
          have h1' := hmem.1
          rw [abs_of_pos Real.pi_pos] at h1'
          nlinarith [Real.pi_pos, h1]⟩).2
  have hdisp_lower : ∀ k ∈ outerZone h, 2 * (1 - 2 * b) * (1 - Real.cos (Real.pi * h)) ≤ dispersion g k :=
    fun k hk => (dispersion_ge_on_outerZone hg hgb hb h0 h1 hk).1
  have hprice0_cont : ContinuousOn (fun k => D.price 0 k / (2 * dispersion g k)) (outerZone h \ Z) := by
    refine (hB 0 (by simp)).1.div (continuous_const.mul (continuous_dispersion g)).continuousOn fun k hk => ?_
    have := hdisp_lower k hk.1
    linarith
  have hprice0_bound : ∀ k ∈ outerZone h,
      |D.price 0 k / (2 * dispersion g k)| ≤
        max B 0 / (2 * (2 * (1 - 2 * b) * (1 - Real.cos (Real.pi * h)))) := by
    intro k hk
    have hdk := hdisp_lower k hk
    have h2dk : 0 < 2 * dispersion g k := by linarith
    rw [abs_div, abs_of_pos h2dk]
    exact div_le_div₀ (le_max_right B 0) ((hB 0 (by simp)).2 k hk |>.trans (le_max_left B 0))
      (by linarith) (by linarith)
  have hint0 : MeasureTheory.IntegrableOn (fun k => D.price 0 k / (2 * dispersion g k)) (outerZone h) :=
    integrableOn_of_continuousOn_diff_null hZ_closed hZ_null hprice0_cont hprice0_bound
  have hint_odd : ∀ (n : ℕ) (μ : ℕ × ℕ → ℝ), n ∈ ({1, 3, 5} : Finset ℕ) →
      MeasureTheory.IntegrableOn (fun k => D.price n k * momentPoly n μ k) (outerZone h) := by
    intro n μ hn
    have hn' : n ∈ ({0, 1, 3, 5} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn ⊢
      rcases hn with rfl | rfl | rfl <;> simp
    have hcont : ContinuousOn (fun k => D.price n k * momentPoly n μ k) (outerZone h \ Z) :=
      (hB n hn').1.mul (continuous_momentPoly n μ).continuousOn
    have hbound : ∀ k ∈ outerZone h,
        |D.price n k * momentPoly n μ k| ≤
          max B 0 * ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), 4 * |μ (i, j)| := by
      intro k hk
      rw [abs_mul]
      exact mul_le_mul ((hB n hn').2 k hk |>.trans (le_max_left B 0))
        (abs_momentPoly_le n μ k) (abs_nonneg _) (le_max_right B 0)
    exact integrableOn_of_continuousOn_diff_null hZ_closed hZ_null hcont hbound
  refine ⟨hpart_a, fun φ _ => exists_subseq_momentCoeff_tendsto hg hg_le φ, ?_, hint0, hint_odd⟩
  intro φ μ hφ hμ ε hε
  let F : ℝ × ℝ → ℝ := fun k =>
    D.price 0 k / (2 * dispersion g k) +
      (D.price 1 k * momentPoly 1 (μ 1) k + D.price 3 k * momentPoly 3 (μ 3) k +
        D.price 5 k * momentPoly 5 (μ 5) k)
  have hF_cont : ContinuousOn F (outerZone h \ Z) := by
    refine hprice0_cont.add ?_
    refine (((hB 1 (by simp)).1.mul (continuous_momentPoly 1 (μ 1)).continuousOn).add
      ((hB 3 (by simp)).1.mul (continuous_momentPoly 3 (μ 3)).continuousOn)).add
      ((hB 5 (by simp)).1.mul (continuous_momentPoly 5 (μ 5)).continuousOn)
  set M₀ : ℝ := max B 0 / (2 * (2 * (1 - 2 * b) * (1 - Real.cos (Real.pi * h))))
  set M₁ : ℝ := max B 0 * ∑ i ∈ range 2, ∑ j ∈ range 2, 4 * |μ 1 (i, j)|
  set M₃ : ℝ := max B 0 * ∑ i ∈ range 4, ∑ j ∈ range 4, 4 * |μ 3 (i, j)|
  set M₅ : ℝ := max B 0 * ∑ i ∈ range 6, ∑ j ∈ range 6, 4 * |μ 5 (i, j)|
  have hF_bound : ∀ k ∈ outerZone h, |F k| ≤ M₀ + (M₁ + M₃ + M₅) := by
    intro k hk
    have h0' := hprice0_bound k hk
    have h1' : |D.price 1 k * momentPoly 1 (μ 1) k| ≤ M₁ := by
      rw [abs_mul]
      exact mul_le_mul ((hB 1 (by simp)).2 k hk |>.trans (le_max_left B 0))
        (abs_momentPoly_le 1 (μ 1) k) (abs_nonneg _) (le_max_right B 0)
    have h3' : |D.price 3 k * momentPoly 3 (μ 3) k| ≤ M₃ := by
      rw [abs_mul]
      exact mul_le_mul ((hB 3 (by simp)).2 k hk |>.trans (le_max_left B 0))
        (abs_momentPoly_le 3 (μ 3) k) (abs_nonneg _) (le_max_right B 0)
    have h5' : |D.price 5 k * momentPoly 5 (μ 5) k| ≤ M₅ := by
      rw [abs_mul]
      exact mul_le_mul ((hB 5 (by simp)).2 k hk |>.trans (le_max_left B 0))
        (abs_momentPoly_le 5 (μ 5) k) (abs_nonneg _) (le_max_right B 0)
    dsimp [F]
    calc |D.price 0 k / (2 * dispersion g k) +
            (D.price 1 k * momentPoly 1 (μ 1) k + D.price 3 k * momentPoly 3 (μ 3) k +
              D.price 5 k * momentPoly 5 (μ 5) k)|
        ≤ |D.price 0 k / (2 * dispersion g k)| +
            |D.price 1 k * momentPoly 1 (μ 1) k + D.price 3 k * momentPoly 3 (μ 3) k +
              D.price 5 k * momentPoly 5 (μ 5) k| := abs_add_le _ _
      _ ≤ M₀ + (|D.price 1 k * momentPoly 1 (μ 1) k + D.price 3 k * momentPoly 3 (μ 3) k| +
            |D.price 5 k * momentPoly 5 (μ 5) k|) :=
          add_le_add h0' (abs_add_le _ _)
      _ ≤ M₀ + ((|D.price 1 k * momentPoly 1 (μ 1) k| + |D.price 3 k * momentPoly 3 (μ 3) k|) +
            |D.price 5 k * momentPoly 5 (μ 5) k|) :=
          add_le_add le_rfl (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ M₀ + (M₁ + M₃ + M₅) := by linarith
  have hF_lim : Tendsto (fun j => zoneMean (L := side (φ j)) (outerZone h) (fun q => F (angle q)))
      atTop (nhds ((1 / (4 * Real.pi ^ 2)) * ∫ k in outerZone h, F k)) :=
    (tendsto_zoneMean_outerZone h0 h1 hZ_closed hZ_null hF_cont hF_bound).comp hφ.tendsto_atTop
  have hodd_err : ∀ n : ℕ, n = 1 ∨ n = 3 ∨ n = 5 →
      Tendsto (fun j =>
          zoneMean (L := side (φ j)) (outerZone h) (fun q => D.price n (angle q) * moment g n q) -
            zoneMean (L := side (φ j)) (outerZone h) (fun q => D.price n (angle q) * momentPoly n (μ n) (angle q)))
        atTop (nhds 0) := by
    intro n hn
    have hn5 : n ≤ 5 := by rcases hn with rfl | rfl | rfl <;> omega
    have hn_mem : n ∈ ({0, 1, 3, 5} : Finset ℕ) := by
      rcases hn with rfl | rfl | rfl <;> simp
    let err : ℕ → ℝ := fun j =>
      max B 0 * ∑ i ∈ range (n + 1), ∑ l ∈ range (n + 1),
        4 * |momentCoeff (side (φ j)) g n (i, l) - μ n (i, l)|
    have herr_zero : Tendsto err atTop (nhds 0) := by
      have hsum_zero : Tendsto (fun j => ∑ i ∈ range (n + 1), ∑ l ∈ range (n + 1),
          4 * |momentCoeff (side (φ j)) g n (i, l) - μ n (i, l)|) atTop (nhds 0) := by
        have h0' : (0 : ℝ) = ∑ _i ∈ range (n + 1), ∑ _l ∈ range (n + 1), (0 : ℝ) := by simp
        rw [h0']
        refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun l _ => ?_
        have hdiff : Tendsto (fun j => |momentCoeff (side (φ j)) g n (i, l) - μ n (i, l)|)
            atTop (nhds 0) := by
          have hsub : Tendsto (fun j => momentCoeff (side (φ j)) g n (i, l) - μ n (i, l))
              atTop (nhds (μ n (i, l) - μ n (i, l))) :=
            (hμ n hn5 (i, l)).sub tendsto_const_nhds
          rw [sub_self] at hsub
          simpa using hsub.abs
        simpa using hdiff.const_mul 4
      simpa [err] using hsum_zero.const_mul (max B 0)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ herr_zero
    filter_upwards [Filter.eventually_atTop.mpr ⟨5, fun j hj => hj⟩] with j hj
    have hLn : 2 * n + 1 < side (φ j) := by
      have hle : j ≤ φ j := hφ.id_le j
      unfold side; omega
    rw [Real.norm_eq_abs, ← zoneMean_sub]
    apply abs_zoneMean_le (outerZone h) (by
      dsimp [err]
      exact mul_nonneg (le_max_right B 0) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
    intro q hq
    rw [moment_odd_eq_momentPoly (side_even (φ j)) (four_le_side (φ j)) hg hg_le hn hLn q,
      ← mul_sub, abs_mul]
    exact mul_le_mul ((hB n hn_mem).2 (angle q) hq |>.trans (le_max_left B 0))
      (abs_momentPoly_sub_le n (momentCoeff (side (φ j)) g n) (μ n) (angle q))
      (abs_nonneg _) (le_max_right B 0)
  have hA_lim : Tendsto (fun j =>
      zoneMean (L := side (φ j)) (outerZone h) (fun q =>
        D.price 0 (angle q) / (2 * dispersion g (angle q)) +
          (D.price 1 (angle q) * moment g 1 q + D.price 3 (angle q) * moment g 3 q +
            D.price 5 (angle q) * moment g 5 q)))
      atTop (nhds ((1 / (4 * Real.pi ^ 2)) * ∫ k in outerZone h, F k)) := by
    have hsum := ((hF_lim.add (hodd_err 1 (Or.inl rfl))).add (hodd_err 3 (Or.inr (Or.inl rfl)))).add
      (hodd_err 5 (Or.inr (Or.inr rfl)))
    have htarget : (1 / (4 * Real.pi ^ 2)) * (∫ k in outerZone h, F k) + 0 + 0 + 0 =
        (1 / (4 * Real.pi ^ 2)) * ∫ k in outerZone h, F k := by ring
    rw [htarget] at hsum
    refine hsum.congr fun j => ?_
    dsimp [F]
    simp only [zoneMean_add]
    ring
  have hB_lim_term : ∀ (c : ℤ × ℤ →₀ ℝ × ℝ) (n : ℕ), n ≤ 5 →
      Tendsto (fun j => zoneMean (L := side (φ j)) Set.univ (fun q => realTrigPoly c (angle q) * moment g n q))
        atTop (nhds (c.sum fun l a => a.1 * μ n (l.1.natAbs, l.2.natAbs))) := by
    intro c n hn
    have heq : (fun j => zoneMean (L := side (φ j)) Set.univ (fun q => realTrigPoly c (angle q) * moment g n q)) =
        fun j => c.sum fun l a => a.1 * momentCoeff (side (φ j)) g n (l.1.natAbs, l.2.natAbs) := by
      ext j
      exact Moments.zoneMean_univ_realTrigPoly_mul (side_even (φ j)) g n c
    rw [heq]
    unfold Finsupp.sum
    exact tendsto_finset_sum _ fun l _ => (hμ n hn (l.1.natAbs, l.2.natAbs)).const_mul (c l).1
  have hB_lim : Tendsto (fun j =>
      zoneMean (L := side (φ j)) Set.univ (fun q =>
        realTrigPoly D.w (angle q) * moment g 0 q +
          realTrigPoly D.b₂ (angle q) * moment g 2 q +
          realTrigPoly D.b₄ (angle q) * moment g 4 q))
      atTop (nhds ((D.w.sum fun l a => a.1 * μ 0 (l.1.natAbs, l.2.natAbs)) +
        (D.b₂.sum fun l a => a.1 * μ 2 (l.1.natAbs, l.2.natAbs)) +
        (D.b₄.sum fun l a => a.1 * μ 4 (l.1.natAbs, l.2.natAbs)))) := by
    have hsum := ((hB_lim_term D.w 0 (by omega)).add (hB_lim_term D.b₂ 2 (by omega))).add
      (hB_lim_term D.b₄ 4 (by omega))
    refine hsum.congr fun j => ?_
    simp only [zoneMean_add]
  have hA_ev := hA_lim.eventually (gt_mem_nhds (by linarith :
    (1 / (4 * Real.pi ^ 2)) * (∫ k in outerZone h, F k) <
      (1 / (4 * Real.pi ^ 2)) * (∫ k in outerZone h, F k) + ε / 3))
  have hB_ev := hB_lim.eventually (gt_mem_nhds (by linarith :
    (D.w.sum fun l a => a.1 * μ 0 (l.1.natAbs, l.2.natAbs)) +
      (D.b₂.sum fun l a => a.1 * μ 2 (l.1.natAbs, l.2.natAbs)) +
      (D.b₄.sum fun l a => a.1 * μ 4 (l.1.natAbs, l.2.natAbs)) <
      (D.w.sum fun l a => a.1 * μ 0 (l.1.natAbs, l.2.natAbs)) +
        (D.b₂.sum fun l a => a.1 * μ 2 (l.1.natAbs, l.2.natAbs)) +
        (D.b₄.sum fun l a => a.1 * μ 4 (l.1.natAbs, l.2.natAbs)) + ε / 3))
  have hC_ev := hφ.tendsto_atTop.eventually (hpart_a (ε / 3) (by linarith))
  have hr_ev : ∀ᶠ j in atTop, 2 * r ≤ side (φ j) := by
    refine Filter.eventually_atTop.mpr ⟨r, fun j hj => ?_⟩
    have hle : j ≤ φ j := hφ.id_le j
    unfold side; omega
  filter_upwards [hA_ev, hB_ev, hC_ev, hr_ev] with j hAj hBj hCj hrj
  have hfin := theorem_1_2_finite_torus_bound_proof (side_even (φ j)) (four_le_side (φ j))
    hg hg_lt hrj D h0 h1 hD
  dsimp [F] at hAj
  linarith

end J1J2NeelLRO
