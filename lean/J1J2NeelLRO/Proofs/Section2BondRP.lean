/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import J1J2NeelLRO.Defs.Core
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Section 2 Proofs: Frustrated Bond Reflection Positivity, IR Bound & Uniqueness -/

@[expose] public section
noncomputable section

namespace J1J2NeelLRO.Proofs.Section2BondRP

open Matrix Finset Filter Topology
open scoped ComplexOrder

/-! ### Helper lemmas for Section 2 -/

private lemma one_sub_cos_lower_quartic (x : ℝ) :
    x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → y ^ 2 / 2 - y ^ 4 / 24 ≤ 1 - Real.cos y by
    have h := hnonneg |x| (abs_nonneg x)
    rw [Real.cos_abs, sq_abs] at h
    have h4 : |x| ^ 4 = x ^ 4 := by
      have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring
    rw [h4] at h
    exact h
  intro y hy
  have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (le_refl 0)
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    let f : ℝ → ℝ := fun s => Real.cos s - (1 - s ^ 2 / 2)
    have hf : ∀ s : ℝ, HasDerivAt f (s - Real.sin s) s := by
      intro s
      have hd1 : HasDerivAt Real.cos (-Real.sin s) s := Real.hasDerivAt_cos s
      have hd2 : HasDerivAt (fun u : ℝ => (1 : ℝ) - u ^ 2 / 2) (0 - (2 * s ^ 1) / 2) s :=
        (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)
      have hsub := hd1.sub hd2
      convert hsub using 1
      ring
    have hmono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
      · exact fun s _ => (hf s).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs0 : 0 ≤ s := Set.mem_Ici.mp (interior_subset hs)
        rw [(hf s).deriv]
        linarith [Real.sin_le hs0]
    have hle := hmono h0mem (Set.mem_Ici.mpr ht) ht
    simp only [f, Real.cos_zero, sq, mul_zero, zero_div, sub_zero, sub_self] at hle
    linarith
  have h2 : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := by
    intro t ht
    let f : ℝ → ℝ := fun s => Real.sin s - (s - s ^ 3 / 6)
    have hf : ∀ s : ℝ, HasDerivAt f (Real.cos s - (1 - s ^ 2 / 2)) s := by
      intro s
      have hd1 : HasDerivAt Real.sin (Real.cos s) s := Real.hasDerivAt_sin s
      have hd2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - (3 * s ^ 2) / 6) s :=
        (hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)
      have hsub := hd1.sub hd2
      convert hsub using 1
      ring
    have hmono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
      · exact fun s _ => (hf s).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs0 : 0 ≤ s := Set.mem_Ici.mp (interior_subset hs)
        rw [(hf s).deriv]
        linarith [h1 s hs0]
    have hle := hmono h0mem (Set.mem_Ici.mpr ht) ht
    simp only [f, Real.sin_zero, pow_succ, mul_zero, zero_div, sub_self] at hle
    linarith
  let f : ℝ → ℝ := fun s => (1 - Real.cos s) - (s ^ 2 / 2 - s ^ 4 / 24)
  have hf : ∀ s : ℝ, HasDerivAt f (Real.sin s - (s - s ^ 3 / 6)) s := by
    intro s
    have hd1 : HasDerivAt (fun u : ℝ => (1 : ℝ) - Real.cos u) (0 - (-Real.sin s)) s :=
      (hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)
    have hd2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2 - u ^ 4 / 24)
        ((2 * s ^ 1) / 2 - (4 * s ^ 3) / 24) s :=
      ((hasDerivAt_pow 2 s).div_const 2).sub ((hasDerivAt_pow 4 s).div_const 24)
    have hsub := hd1.sub hd2
    convert hsub using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_const.sub Real.continuous_cos).sub
        (((continuous_pow 2).div_const 2).sub ((continuous_pow 4).div_const 24))).continuousOn
    · exact fun s _ => (hf s).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := Set.mem_Ici.mp (interior_subset hs)
      rw [(hf s).deriv]
      linarith [h2 s hs0]
  have hle := hmono h0mem (Set.mem_Ici.mpr hy) hy
  simp only [f, Real.cos_zero, sub_self, pow_succ, mul_zero, zero_div] at hle
  linarith

theorem dispersion_factorization_and_envelope_proof :
    (∀ g k₁ k₂ : ℝ,
      dispersion g k₁ k₂ =
        2 * (1 - 2 * g) * (2 - Real.cos k₁ - Real.cos k₂) +
          4 * g * (1 - Real.cos k₁) * (1 - Real.cos k₂)) ∧
    (∀ g k₁ k₂ : ℝ, 0 ≤ g → g ≤ 1 / 2 → 0 ≤ dispersion g k₁ k₂) ∧
    (∀ g k₁ k₂ : ℝ, 0 ≤ g → (1 - 2 * g) * dispersion 0 k₁ k₂ ≤ dispersion g k₁ k₂) ∧
    (∀ g k₁ k₂ : ℝ, 0 ≤ g → g < 1 / 2 → (Real.cos k₁ < 1 ∨ Real.cos k₂ < 1) →
      0 < dispersion g k₁ k₂) ∧
    (∀ k₁ k₂ : ℝ,
      dispersion (1 / 2) k₁ k₂ = 0 ↔ Real.cos k₁ = 1 ∨ Real.cos k₂ = 1) ∧
    (∀ g b h k₁ k₂ : ℝ,
      0 ≤ g → g ≤ b → b < 1 / 2 → 0 < h → h < 1 →
      |k₁| ≤ Real.pi * h → |k₂| ≤ Real.pi * h →
      (1 - 2 * b) * (1 - h ^ 2) * (k₁ ^ 2 + k₂ ^ 2) ≤ dispersion g k₁ k₂) := by
  have hfact : ∀ g k₁ k₂ : ℝ,
      dispersion g k₁ k₂ =
        2 * (1 - 2 * g) * (2 - Real.cos k₁ - Real.cos k₂) +
          4 * g * (1 - Real.cos k₁) * (1 - Real.cos k₂) := by
    intro g k₁ k₂; unfold dispersion; ring
  have henv : ∀ g k₁ k₂ : ℝ, 0 ≤ g → (1 - 2 * g) * dispersion 0 k₁ k₂ ≤ dispersion g k₁ k₂ := by
    intro g k₁ k₂ hg
    rw [hfact g k₁ k₂]
    have h0 : dispersion 0 k₁ k₂ = 2 * (2 - Real.cos k₁ - Real.cos k₂) := by
      unfold dispersion; ring
    rw [h0]
    have hc1 : 0 ≤ 1 - Real.cos k₁ := sub_nonneg.mpr (Real.cos_le_one k₁)
    have hc2 : 0 ≤ 1 - Real.cos k₂ := sub_nonneg.mpr (Real.cos_le_one k₂)
    have hprod : 0 ≤ 4 * g * (1 - Real.cos k₁) * (1 - Real.cos k₂) := by positivity
    linarith
  refine ⟨hfact, ?_, henv, ?_, ?_, ?_⟩
  · intro g k₁ k₂ hg hg2
    rw [hfact g k₁ k₂]
    have hc1 : 0 ≤ 1 - Real.cos k₁ := sub_nonneg.mpr (Real.cos_le_one k₁)
    have hc2 : 0 ≤ 1 - Real.cos k₂ := sub_nonneg.mpr (Real.cos_le_one k₂)
    have h12g : 0 ≤ 1 - 2 * g := by linarith
    have hsum : 0 ≤ 2 - Real.cos k₁ - Real.cos k₂ := by linarith
    have ht1 : 0 ≤ 2 * (1 - 2 * g) * (2 - Real.cos k₁ - Real.cos k₂) := by positivity
    have ht2 : 0 ≤ 4 * g * (1 - Real.cos k₁) * (1 - Real.cos k₂) := by positivity
    linarith
  · intro g k₁ k₂ hg hg2 hne
    rw [hfact g k₁ k₂]
    have hc1 : 0 ≤ 1 - Real.cos k₁ := sub_nonneg.mpr (Real.cos_le_one k₁)
    have hc2 : 0 ≤ 1 - Real.cos k₂ := sub_nonneg.mpr (Real.cos_le_one k₂)
    have h12g : 0 < 1 - 2 * g := by linarith
    have hpos : 0 < 2 - Real.cos k₁ - Real.cos k₂ := by
      rcases hne with h1 | h2 <;> linarith
    have ht1 : 0 < 2 * (1 - 2 * g) * (2 - Real.cos k₁ - Real.cos k₂) := by positivity
    have ht2 : 0 ≤ 4 * g * (1 - Real.cos k₁) * (1 - Real.cos k₂) := by positivity
    linarith
  · intro k₁ k₂
    have hhalf : dispersion (1 / 2) k₁ k₂ = 2 * (1 - Real.cos k₁) * (1 - Real.cos k₂) := by
      unfold dispersion; ring
    rw [hhalf]
    constructor
    · intro h
      have h' : (1 - Real.cos k₁) * (1 - Real.cos k₂) = 0 := by linarith
      rcases mul_eq_zero.mp h' with h1 | h2
      · left; linarith
      · right; linarith
    · rintro (h1 | h2)
      · simp [h1]
      · simp [h2]
  · intro g b h k₁ k₂ hg hgb hb hh0 hh1 hk1 hk2
    have hpi : Real.pi ^ 2 < 12 := by
      have hlt : Real.pi < 3.15 := Real.pi_lt_d2
      have hpos : 0 < Real.pi := Real.pi_pos
      nlinarith
    have hcos_lb : ∀ x : ℝ, |x| ≤ Real.pi * h → (1 - h ^ 2) * x ^ 2 / 2 ≤ 1 - Real.cos x := by
      intro x hx
      have hq := one_sub_cos_lower_quartic x
      have hx2 : x ^ 2 ≤ (Real.pi * h) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg x) hx 2
      have hx2' : x ^ 2 ≤ 12 * h ^ 2 := by nlinarith [sq_nonneg h]
      nlinarith [sq_nonneg x]
    have h1 := hcos_lb k₁ hk1
    have h2 := hcos_lb k₂ hk2
    have hE0 : (1 - h ^ 2) * (k₁ ^ 2 + k₂ ^ 2) ≤ dispersion 0 k₁ k₂ := by
      have : dispersion 0 k₁ k₂ = 2 * (1 - Real.cos k₁) + 2 * (1 - Real.cos k₂) := by
        unfold dispersion; ring
      linarith
    have hEg := henv g k₁ k₂ hg
    have h1h2 : 0 ≤ 1 - h ^ 2 := by nlinarith
    have h0_nonneg : 0 ≤ (1 - h ^ 2) * (k₁ ^ 2 + k₂ ^ 2) := by positivity
    have h12b : 0 < 1 - 2 * b := by linarith
    have h12g : 1 - 2 * b ≤ 1 - 2 * g := by linarith
    calc (1 - 2 * b) * (1 - h ^ 2) * (k₁ ^ 2 + k₂ ^ 2)
        = (1 - 2 * b) * ((1 - h ^ 2) * (k₁ ^ 2 + k₂ ^ 2)) := by ring
      _ ≤ (1 - 2 * g) * ((1 - h ^ 2) * (k₁ ^ 2 + k₂ ^ 2)) :=
          mul_le_mul_of_nonneg_right h12g h0_nonneg
      _ ≤ (1 - 2 * g) * dispersion 0 k₁ k₂ :=
          mul_le_mul_of_nonneg_left hE0 (by linarith)
      _ ≤ dispersion g k₁ k₂ := hEg

private lemma cyclicShift_mulVec {L : ℕ} [NeZero L] (v : ZMod L → ℝ) (i : ZMod L) :
    (cyclicShift L *ᵥ v) i = v (i + 1) := by
  simp [Matrix.mulVec, dotProduct, cyclicShift]

private lemma cyclicShift_transpose_mulVec {L : ℕ} [NeZero L] (v : ZMod L → ℝ) (i : ZMod L) :
    ((cyclicShift L)ᵀ *ᵥ v) i = v (i - 1) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, cyclicShift, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single (i - 1)]
  · simp
  · intro b _ hb
    have hne : ¬ (i = b + 1) := fun h => hb (eq_sub_of_add_eq h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma cyclicShift_transpose_mul_self (L : ℕ) [NeZero L] :
    (cyclicShift L)ᵀ * cyclicShift L = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cyclicShift, Matrix.one_apply]
  rw [Finset.sum_eq_single (i - 1)]
  · simp only [sub_add_cancel, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : ¬ (j = i) := fun h => hij h.symm
      simp [hij, hne]
  · intro b _ hb
    have hne : ¬ (i = b + 1) := fun h => hb (eq_sub_of_add_eq h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma crossingKernel_quad {L : ℕ} [NeZero L] (g : ℝ) (v : ZMod L → ℝ) :
    dotProduct v (crossingKernel L g *ᵥ v) =
      (1 - 2 * g) * (∑ i : ZMod L, v i ^ 2) + g * ∑ i : ZMod L, (v i - v (i + 1)) ^ 2 := by
  have h1 : dotProduct v (crossingKernel L g *ᵥ v) =
      (∑ i : ZMod L, v i ^ 2) - g * (∑ i : ZMod L, v i * v (i + 1)) -
        g * (∑ i : ZMod L, v i * v (i - 1)) := by
    simp only [crossingKernel, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.add_mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      cyclicShift_mulVec, cyclicShift_transpose_mulVec]
    have hterm : ∀ i : ZMod L,
        v i * (v i - g * (v (i + 1) + v (i - 1))) =
          v i ^ 2 - g * (v i * v (i + 1)) - g * (v i * v (i - 1)) := by
      intro i; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hshift_sq : ∑ i : ZMod L, v (i + 1) ^ 2 = ∑ i : ZMod L, v i ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ (fun _ => rfl)
  have hshift_cross : ∑ i : ZMod L, v i * v (i - 1) = ∑ i : ZMod L, v i * v (i + 1) := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod L)) _ _ ?_
    intro i
    simp [mul_comm]
  have hdiff : ∑ i : ZMod L, (v i - v (i + 1)) ^ 2 =
      2 * (∑ i : ZMod L, v i ^ 2) - 2 * (∑ i : ZMod L, v i * v (i + 1)) := by
    have ht : ∀ i : ZMod L, (v i - v (i + 1)) ^ 2 =
        v i ^ 2 + v (i + 1) ^ 2 - 2 * (v i * v (i + 1)) := fun i => by ring
    simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hshift_sq]
    ring
  rw [h1, hshift_cross, hdiff]
  ring

private lemma crossingKernelPhys_quad {L : ℕ} [NeZero L] (g : ℝ) (v : ZMod L → ℝ) :
    dotProduct v (crossingKernelPhys L g *ᵥ v) =
      (1 - 2 * g) * (∑ i : ZMod L, v i ^ 2) + g * ∑ i : ZMod L, (v i + v (i + 1)) ^ 2 := by
  have h1 : dotProduct v (crossingKernelPhys L g *ᵥ v) =
      (∑ i : ZMod L, v i ^ 2) + g * (∑ i : ZMod L, v i * v (i + 1)) +
        g * (∑ i : ZMod L, v i * v (i - 1)) := by
    simp only [crossingKernelPhys, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      cyclicShift_mulVec, cyclicShift_transpose_mulVec]
    have hterm : ∀ i : ZMod L,
        v i * (v i + g * (v (i + 1) + v (i - 1))) =
          v i ^ 2 + g * (v i * v (i + 1)) + g * (v i * v (i - 1)) := by
      intro i; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hshift_sq : ∑ i : ZMod L, v (i + 1) ^ 2 = ∑ i : ZMod L, v i ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ (fun _ => rfl)
  have hshift_cross : ∑ i : ZMod L, v i * v (i - 1) = ∑ i : ZMod L, v i * v (i + 1) := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod L)) _ _ ?_
    intro i
    simp [mul_comm]
  have hsum : ∑ i : ZMod L, (v i + v (i + 1)) ^ 2 =
      2 * (∑ i : ZMod L, v i ^ 2) + 2 * (∑ i : ZMod L, v i * v (i + 1)) := by
    have ht : ∀ i : ZMod L, (v i + v (i + 1)) ^ 2 =
        v i ^ 2 + v (i + 1) ^ 2 + 2 * (v i * v (i + 1)) := fun i => by ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, hshift_sq]
    ring
  rw [h1, hshift_cross, hsum]
  ring

private lemma crossingKernel_isHermitian (L : ℕ) (g : ℝ) :
    (crossingKernel L g).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [crossingKernel, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
    add_comm]

private lemma crossingKernelPhys_isHermitian (L : ℕ) (g : ℝ) :
    (crossingKernelPhys L g).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [crossingKernelPhys, Matrix.transpose_add, Matrix.transpose_smul, add_comm]

theorem crossing_kernel_psd_and_singular_boundary_proof
    (L : ℕ) [NeZero L] (hL_even : Even L) (hL_ge4 : 4 ≤ L) :
    (∀ g : ℝ, 0 ≤ g → g ≤ 1 / 2 →
      (crossingKernel L g).PosSemidef ∧ (crossingKernelPhys L g).PosSemidef) ∧
    (∀ g : ℝ, 0 ≤ g → g < 1 / 2 →
      (crossingKernelPhys L g).PosDef ∧ IsUnit (crossingKernelPhys L g).det) ∧
    (crossingKernelPhys L (1 / 2) =
      (1 / 2 : ℝ) • (((1 : Matrix (ZMod L) (ZMod L) ℝ) + cyclicShift L)ᵀ *
        ((1 : Matrix (ZMod L) (ZMod L) ℝ) + cyclicShift L))) ∧
    (∀ v : ZMod L → ℝ,
      crossingKernelPhys L (1 / 2) *ᵥ v = 0 ↔
        ((1 : Matrix (ZMod L) (ZMod L) ℝ) + cyclicShift L) *ᵥ v = 0) ∧
    (alternatingMode L ≠ 0 ∧ crossingKernelPhys L (1 / 2) *ᵥ alternatingMode L = 0) := by
  have hfact : crossingKernelPhys L (1 / 2) =
      (1 / 2 : ℝ) • (((1 : Matrix (ZMod L) (ZMod L) ℝ) + cyclicShift L)ᵀ *
        ((1 : Matrix (ZMod L) (ZMod L) ℝ) + cyclicShift L)) := by
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, cyclicShift_transpose_mul_self L]
    ext i j
    simp [crossingKernelPhys]
    ring
  have hker : ∀ v : ZMod L → ℝ,
      crossingKernelPhys L (1 / 2) *ᵥ v = 0 ↔
        ((1 : Matrix (ZMod L) (ZMod L) ℝ) + cyclicShift L) *ᵥ v = 0 := by
    intro v
    constructor
    · intro hv
      have hq : dotProduct v (crossingKernelPhys L (1 / 2) *ᵥ v) = 0 := by
        rw [hv, dotProduct_zero]
      rw [crossingKernelPhys_quad (1 / 2) v] at hq
      have hsum0 : ∑ i : ZMod L, (v i + v (i + 1)) ^ 2 = 0 := by linarith
      have hall : ∀ i ∈ (Finset.univ : Finset (ZMod L)), (v i + v (i + 1)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum0
      funext i
      have hi := hall i (Finset.mem_univ i)
      have hlin : v i + v (i + 1) = 0 := sq_eq_zero_iff.mp hi
      simpa [Matrix.add_mulVec, Matrix.one_mulVec, cyclicShift_mulVec] using hlin
    · intro hv
      rw [hfact, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, smul_zero]
  refine ⟨?_, ?_, hfact, hker, ?_⟩
  · intro g hg0 hg2
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨crossingKernel_isHermitian L g, fun v => ?_⟩
      simp only [star_trivial]
      rw [crossingKernel_quad]
      have h1 : 0 ≤ ∑ i : ZMod L, v i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have h2 : 0 ≤ ∑ i : ZMod L, (v i - v (i + 1)) ^ 2 :=
        Finset.sum_nonneg (fun i _ => sq_nonneg _)
      nlinarith
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨crossingKernelPhys_isHermitian L g, fun v => ?_⟩
      simp only [star_trivial]
      rw [crossingKernelPhys_quad]
      have h1 : 0 ≤ ∑ i : ZMod L, v i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have h2 : 0 ≤ ∑ i : ZMod L, (v i + v (i + 1)) ^ 2 :=
        Finset.sum_nonneg (fun i _ => sq_nonneg _)
      nlinarith
  · intro g hg0 hg2
    have hpd : (crossingKernelPhys L g).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨crossingKernelPhys_isHermitian L g, fun v hv => ?_⟩
      simp only [star_trivial]
      rw [crossingKernelPhys_quad]
      have hne : ∃ i : ZMod L, v i ≠ 0 := Function.ne_iff.mp hv
      rcases hne with ⟨i0, hi0⟩
      have h1 : 0 < ∑ i : ZMod L, v i ^ 2 :=
        Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i0, Finset.mem_univ i0, sq_pos_of_ne_zero hi0⟩
      have h2 : 0 ≤ ∑ i : ZMod L, (v i + v (i + 1)) ^ 2 :=
        Finset.sum_nonneg (fun i _ => sq_nonneg _)
      nlinarith
    exact ⟨hpd, isUnit_iff_ne_zero.mpr (ne_of_gt hpd.det_pos)⟩
  · refine ⟨?_, ?_⟩
    · intro hzero
      have h0 := congr_fun hzero 0
      simp [alternatingMode] at h0
    · rw [hker]
      funext y
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, cyclicShift_mulVec,
        Pi.zero_apply, alternatingMode]
      have hy_lt : y.val < L := ZMod.val_lt y
      have h1val : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
      have hadd : (y + 1).val = (y.val + 1) % L := by
        rw [ZMod.val_add, h1val]
      rw [hadd]
      by_cases hlt : y.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt, pow_succ]
        ring
      · have heq : y.val + 1 = L := by omega
        rw [heq, Nat.mod_self, pow_zero]
        rcases hL_even with ⟨k, hk⟩
        have hy_odd : Odd y.val := ⟨k - 1, by omega⟩
        rw [hy_odd.neg_one_pow]
        ring

theorem singular_boundary_commutator_generation_proof
    {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    (L : ℕ) [NeZero L] (hL_ge4 : 4 ≤ L)
    (S : ZMod L → Fin 3 → 𝒜) (hS : IsSiteSU2 S) :
    (∀ y : ZMod L,
      (S (y - 1) 0 + S y 0) * (S y 1 + S (y + 1) 1) -
        (S y 1 + S (y + 1) 1) * (S (y - 1) 0 + S y 0) = Complex.I • S y 2 ∧
      (S (y - 1) 1 + S y 1) * (S y 2 + S (y + 1) 2) -
        (S y 2 + S (y + 1) 2) * (S (y - 1) 1 + S y 1) = Complex.I • S y 0 ∧
      (S (y - 1) 2 + S y 2) * (S y 0 + S (y + 1) 0) -
        (S y 0 + S (y + 1) 0) * (S (y - 1) 2 + S y 2) = Complex.I • S y 1) ∧
    (∀ ℬ : Subalgebra ℂ 𝒜,
      (∀ y : ZMod L, ∀ a : Fin 3,
        S y a + ((1 / 2 : ℝ) : ℂ) • (S (y - 1) a + S (y + 1) a) ∈ ℬ) →
      ∀ y : ZMod L, ∀ a : Fin 3, S y a ∈ ℬ) := by
  have h1ne0 : (1 : ZMod L) ≠ 0 := by
    intro h
    have hval := congr_arg ZMod.val h
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hval
    omega
  have h2ne0 : (2 : ZMod L) ≠ 0 := by
    intro h
    have hval := congr_arg ZMod.val h
    have h2 : (2 : ZMod L).val = 2 := by
      change ((2 : ℕ) : ZMod L).val = 2
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [h2, ZMod.val_zero] at hval
    omega
  have hcomm_adj : ∀ (y : ZMod L) (a b : Fin 3),
      (S (y - 1) a + S y a) * (S y b + S (y + 1) b) -
        (S y b + S (y + 1) b) * (S (y - 1) a + S y a) =
        S y a * S y b - S y b * S y a := by
    intro y a b
    have hne1 : y - 1 ≠ y := fun h => h1ne0 (by linear_combination -h)
    have hne2 : y - 1 ≠ y + 1 := fun h => h2ne0 (by linear_combination -h)
    have hne3 : y ≠ y + 1 := fun h => h1ne0 (by linear_combination -h)
    have c1 := hS.comm_ne (y - 1) y hne1 a b
    have c2 := hS.comm_ne (y - 1) (y + 1) hne2 a b
    have c3 := hS.comm_ne y (y + 1) hne3 a b
    calc (S (y - 1) a + S y a) * (S y b + S (y + 1) b) -
          (S y b + S (y + 1) b) * (S (y - 1) a + S y a)
        = (S (y - 1) a * S y b - S y b * S (y - 1) a) +
          (S (y - 1) a * S (y + 1) b - S (y + 1) b * S (y - 1) a) +
          (S y a * S (y + 1) b - S (y + 1) b * S y a) +
          (S y a * S y b - S y b * S y a) := by noncomm_ring
      _ = 0 + 0 + 0 + (S y a * S y b - S y b * S y a) := by
          rw [c1, c2, c3, sub_self, sub_self, sub_self]
      _ = S y a * S y b - S y b * S y a := by simp
  have hpart1 : ∀ y : ZMod L,
      (S (y - 1) 0 + S y 0) * (S y 1 + S (y + 1) 1) -
        (S y 1 + S (y + 1) 1) * (S (y - 1) 0 + S y 0) = Complex.I • S y 2 ∧
      (S (y - 1) 1 + S y 1) * (S y 2 + S (y + 1) 2) -
        (S y 2 + S (y + 1) 2) * (S (y - 1) 1 + S y 1) = Complex.I • S y 0 ∧
      (S (y - 1) 2 + S y 2) * (S y 0 + S (y + 1) 0) -
        (S y 0 + S (y + 1) 0) * (S (y - 1) 2 + S y 2) = Complex.I • S y 1 := by
    intro y
    refine ⟨?_, ?_, ?_⟩
    · rw [hcomm_adj y 0 1, hS.comm_xy]
    · rw [hcomm_adj y 1 2, hS.comm_yz]
    · rw [hcomm_adj y 2 0, hS.comm_zx]
  refine ⟨hpart1, ?_⟩
  intro ℬ hℬ
  let A : Matrix (ZMod L) (ZMod L) ℝ := (1 : Matrix (ZMod L) (ZMod L) ℝ) + cyclicShift L
  let M : Matrix (ZMod L) (ZMod L) ℝ := crossingKernelPhys L (1 / 2)
  have hM_eq : M = (1 / 2 : ℝ) • (Aᵀ * A) := by
    dsimp only [M, A]
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, cyclicShift_transpose_mul_self L]
    ext i j
    simp [crossingKernelPhys]
    ring
  have hker_eq : LinearMap.ker (Aᵀ * A).mulVecLin = LinearMap.ker A.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      have hdot : dotProduct (A *ᵥ v) (A *ᵥ v) = 0 := by
        have h1 : dotProduct v ((Aᵀ * A) *ᵥ v) = dotProduct (A *ᵥ v) (A *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [← h1, hv, dotProduct_zero]
      have hsum : ∑ i : ZMod L, (A *ᵥ v) i ^ 2 = 0 := by
        simpa [dotProduct, sq] using hdot
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum
      funext i
      exact sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
    · intro hv
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hrange_le : LinearMap.range (Aᵀ * A).mulVecLin ≤ LinearMap.range Aᵀ.mulVecLin := by
    rintro w ⟨v, rfl⟩
    exact ⟨A *ᵥ v, by simp⟩
  have hrank_eq : Module.finrank ℝ (LinearMap.range (Aᵀ * A).mulVecLin) =
      Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Aᵀ * A).mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have h3 : A.rank = Aᵀ.rank := (Matrix.rank_transpose A).symm
    have hAtA_A : Module.finrank ℝ (LinearMap.range (Aᵀ * A).mulVecLin) =
        Module.finrank ℝ (LinearMap.range A.mulVecLin) := by
      rw [hker_eq] at h1
      omega
    simpa [Matrix.rank] using hAtA_A.trans h3
  have hrange_eq : LinearMap.range (Aᵀ * A).mulVecLin = LinearMap.range Aᵀ.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hrange_le hrank_eq
  have hadj_mem : ∀ y : ZMod L, ∀ a : Fin 3, S y a + S (y + 1) a ∈ ℬ := by
    intro y a
    have hy_in : Aᵀ *ᵥ Pi.single y (1 : ℝ) ∈ LinearMap.range Aᵀ.mulVecLin :=
      ⟨Pi.single y 1, rfl⟩
    rw [← hrange_eq] at hy_in
    rcases hy_in with ⟨c, hc⟩
    have hc' : (Aᵀ * A) *ᵥ c = Aᵀ *ᵥ Pi.single y (1 : ℝ) := hc
    let dvec : ZMod L → ℝ := (2 : ℝ) • c
    have hcM : M *ᵥ dvec = Aᵀ *ᵥ Pi.single y (1 : ℝ) := by
      dsimp only [dvec]
      rw [hM_eq, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
      have h2 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
      rw [h2, one_smul]
      exact hc'
    have hmem_sum : ∑ x : ZMod L,
        (dvec x : ℂ) • (S x a + ((1 / 2 : ℝ) : ℂ) • (S (x - 1) a + S (x + 1) a)) ∈ ℬ :=
      ℬ.sum_mem (fun x _ => ℬ.smul_mem (hℬ x a) _)
    have hrew : ∑ x : ZMod L,
        (dvec x : ℂ) • (S x a + ((1 / 2 : ℝ) : ℂ) • (S (x - 1) a + S (x + 1) a)) =
        S y a + S (y + 1) a := by
      have h1 : ∑ x : ZMod L,
          (dvec x : ℂ) • (S x a + ((1 / 2 : ℝ) : ℂ) • (S (x - 1) a + S (x + 1) a)) =
          ∑ x : ZMod L, (dvec x : ℂ) • S x a +
            ∑ x : ZMod L, ((1 / 2 : ℝ) * dvec x : ℂ) • S (x - 1) a +
            ∑ x : ZMod L, ((1 / 2 : ℝ) * dvec x : ℂ) • S (x + 1) a := by
        have ht : ∀ x : ZMod L,
            (dvec x : ℂ) • (S x a + ((1 / 2 : ℝ) : ℂ) • (S (x - 1) a + S (x + 1) a)) =
              (dvec x : ℂ) • S x a +
                ((1 / 2 : ℝ) * dvec x : ℂ) • S (x - 1) a +
                ((1 / 2 : ℝ) * dvec x : ℂ) • S (x + 1) a := by
          intro x
          simp only [smul_add, smul_smul]
          push_cast
          ring_nf
          abel
        simp_rw [ht, Finset.sum_add_distrib]
      have hshift1 : ∑ x : ZMod L, ((1 / 2 : ℝ) * dvec x : ℂ) • S (x - 1) a =
          ∑ z : ZMod L, ((1 / 2 : ℝ) * dvec (z + 1) : ℂ) • S z a := by
        refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod L)) _ _ ?_
        intro x; simp
      have hshift2 : ∑ x : ZMod L, ((1 / 2 : ℝ) * dvec x : ℂ) • S (x + 1) a =
          ∑ z : ZMod L, ((1 / 2 : ℝ) * dvec (z - 1) : ℂ) • S z a := by
        refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ ?_
        intro x; simp
      rw [h1, hshift1, hshift2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hcoeff : ∀ z : ZMod L,
          (dvec z : ℂ) • S z a +
            ((1 / 2 : ℝ) * dvec (z + 1) : ℂ) • S z a +
            ((1 / 2 : ℝ) * dvec (z - 1) : ℂ) • S z a =
          ((M *ᵥ dvec) z : ℂ) • S z a := by
        intro z
        rw [← add_smul, ← add_smul]
        congr 1
        have hMz : (M *ᵥ dvec) z = dvec z + (1 / 2 : ℝ) * (dvec (z + 1) + dvec (z - 1)) := by
          simp only [M, crossingKernelPhys, Matrix.add_mulVec, Matrix.one_mulVec,
            Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            cyclicShift_mulVec, cyclicShift_transpose_mulVec]
        rw [hMz]
        push_cast
        ring
      simp_rw [hcoeff, hcM]
      have hAy : ∀ z : ZMod L, (Aᵀ *ᵥ Pi.single y (1 : ℝ)) z =
          (if z = y then (1 : ℝ) else 0) + (if z = y + 1 then (1 : ℝ) else 0) := by
        intro z
        simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
          Matrix.transpose_apply, A, Matrix.add_apply, Matrix.one_apply, cyclicShift]
        by_cases h1 : z = y
        · subst h1; rfl
        · have h1' : y ≠ z := fun h => h1 h.symm
          rw [ite_eq_right_iff.mpr (fun h => absurd h h1'),
            ite_eq_right_iff.mpr (fun h => absurd h h1)]
      simp_rw [hAy]
      have hsplit : ∀ z : ZMod L,
          (((if z = y then (1 : ℝ) else 0) + (if z = y + 1 then (1 : ℝ) else 0) : ℝ) : ℂ) • S z a =
            (if z = y then S z a else 0) + (if z = y + 1 then S z a else 0) := by
        intro z
        by_cases h1 : z = y <;> by_cases h2 : z = y + 1 <;> simp [h1, h2, h1ne0]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
    rw [hrew] at hmem_sum
    exact hmem_sum
  intro y a
  have hI_mem : ∀ c : Fin 3, Complex.I • S y c ∈ ℬ := by
    intro c
    fin_cases c
    · change Complex.I • S y 0 ∈ ℬ
      have h := (hpart1 y).2.1
      rw [← h]
      have h1 : S (y - 1) 1 + S y 1 ∈ ℬ := by
        simpa [sub_add_cancel] using hadj_mem (y - 1) 1
      have h2 : S y 2 + S (y + 1) 2 ∈ ℬ := hadj_mem y 2
      exact ℬ.sub_mem (ℬ.mul_mem h1 h2) (ℬ.mul_mem h2 h1)
    · change Complex.I • S y 1 ∈ ℬ
      have h := (hpart1 y).2.2
      rw [← h]
      have h1 : S (y - 1) 2 + S y 2 ∈ ℬ := by
        simpa [sub_add_cancel] using hadj_mem (y - 1) 2
      have h2 : S y 0 + S (y + 1) 0 ∈ ℬ := hadj_mem y 0
      exact ℬ.sub_mem (ℬ.mul_mem h1 h2) (ℬ.mul_mem h2 h1)
    · change Complex.I • S y 2 ∈ ℬ
      have h := (hpart1 y).1
      rw [← h]
      have h1 : S (y - 1) 0 + S y 0 ∈ ℬ := by
        simpa [sub_add_cancel] using hadj_mem (y - 1) 0
      have h2 : S y 1 + S (y + 1) 1 ∈ ℬ := hadj_mem y 1
      exact ℬ.sub_mem (ℬ.mul_mem h1 h2) (ℬ.mul_mem h2 h1)
  have hsmul := ℬ.smul_mem (hI_mem a) (-Complex.I)
  simpa [smul_smul, Complex.I_mul_I] using hsmul

private lemma duhamelWeight_nonneg {β x y : ℝ} (hβ : 0 < β) :
    0 ≤ duhamelWeight β x y := by
  unfold duhamelWeight
  split_ifs with h
  · positivity
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · have hnum : Real.exp (-β * y) - Real.exp (-β * x) ≤ 0 := by
        have : -β * y ≤ -β * x := by nlinarith
        linarith [Real.exp_le_exp.mpr this]
      have hden : x - y < 0 := by linarith
      exact div_nonneg_of_nonpos hnum (le_of_lt hden)
    · have hnum : 0 ≤ Real.exp (-β * y) - Real.exp (-β * x) := by
        have : -β * x ≤ -β * y := by nlinarith
        linarith [Real.exp_le_exp.mpr this]
      have hden : 0 < x - y := by linarith
      exact div_nonneg hnum (le_of_lt hden)

private lemma tendsto_exp_neg_mul_zero {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun β : ℝ => Real.exp (-β * c)) Filter.atTop (𝓝 0) := by
  have hlin : Filter.Tendsto (fun β : ℝ => -β * c) Filter.atTop Filter.atBot := by
    have h1 : Filter.Tendsto (fun β : ℝ => β * (-c)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.atTop_mul_const_of_neg (by linarith) Filter.tendsto_id
    simpa [mul_comm, neg_mul] using h1
  exact Real.tendsto_exp_atBot.comp hlin

private lemma tendsto_mul_exp_neg_mul_zero {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun β : ℝ => β * Real.exp (-β * c)) Filter.atTop (𝓝 0) := by
  have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hcomp : Filter.Tendsto (fun β : ℝ => (β * c) ^ 1 * Real.exp (-(β * c))) Filter.atTop (𝓝 0) :=
    hbase.comp (Filter.Tendsto.atTop_mul_const hc Filter.tendsto_id)
  have hdiv : Filter.Tendsto (fun β : ℝ => ((β * c) ^ 1 * Real.exp (-(β * c))) / c)
      Filter.atTop (𝓝 (0 / c)) := hcomp.div_const c
  rw [zero_div] at hdiv
  refine hdiv.congr (fun β => ?_)
  have hcne : c ≠ 0 := ne_of_gt hc
  rw [pow_one, neg_mul]
  field_simp

theorem duhamel_zero_temp_limit_degeneracy_safe_proof
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (he : ∀ n : ι, 0 ≤ e n)
    (hG : ∃ n : ι, e n = 0)
    (a : ι → ι → ℝ) (ha : ∀ n m : ι, 0 ≤ a n m) (ha_symm : ∀ n m : ι, a n m = a m n)
    (C : ℝ) (hC : ∀ β : ℝ, 0 < β → duhamelChi e a β ≤ C) :
    (∀ n m : ι, e n = 0 → e m = 0 → a n m = 0) ∧
    let G := Finset.univ.filter (fun n : ι => e n = 0)
    let mNeg1 := ((G.card : ℝ)⁻¹) * ∑ n ∈ Gᶜ, ∑ m ∈ G, a n m / e n
    Filter.Tendsto (duhamelChi e a) Filter.atTop (𝓝 (2 * mNeg1)) ∧
    2 * mNeg1 ≤ C := by
  let G : Finset ι := Finset.univ.filter (fun n : ι => e n = 0)
  have hG_ne : G.Nonempty := by
    rcases hG with ⟨n0, hn0⟩
    exact ⟨n0, Finset.mem_filter.mpr ⟨Finset.mem_univ n0, hn0⟩⟩
  have hGcard_pos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG_ne.card_pos
  have hZ_pos : ∀ β : ℝ, 0 < ∑ n : ι, Real.exp (-β * e n) := fun β =>
    Finset.sum_pos (fun n _ => Real.exp_pos _) (by
      rcases hG with ⟨n0, _⟩; exact ⟨n0, Finset.mem_univ n0⟩)
  have hZ_le : ∀ β : ℝ, 0 < β → ∑ n : ι, Real.exp (-β * e n) ≤ (Fintype.card ι : ℝ) := by
    intro β hβ
    calc ∑ n : ι, Real.exp (-β * e n)
        ≤ ∑ _n : ι, (1 : ℝ) := Finset.sum_le_sum (fun n _ =>
          Real.exp_le_one_iff.mpr (by nlinarith [he n]))
      _ = (Fintype.card ι : ℝ) := by simp
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    rcases hG with ⟨n0, _⟩
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨n0⟩)
  have hvanish : ∀ n m : ι, e n = 0 → e m = 0 → a n m = 0 := by
    intro n0 m0 hn0 hm0
    by_contra hne
    have hpos : 0 < a n0 m0 := lt_of_le_of_ne (ha n0 m0) (Ne.symm hne)
    let β : ℝ := max 1 (((|C| + 1) * (Fintype.card ι : ℝ)) / a n0 m0)
    have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hβ_ge : ((|C| + 1) * (Fintype.card ι : ℝ)) / a n0 m0 ≤ β := le_max_right _ _
    have hterm_le : a n0 m0 * β ≤
        ∑ n : ι, ∑ m : ι, a n m * duhamelWeight β (e n) (e m) := by
      have hinner : a n0 m0 * β ≤ ∑ m : ι, a n0 m * duhamelWeight β (e n0) (e m) := by
        have h1 : a n0 m0 * duhamelWeight β (e n0) (e m0) ≤
            ∑ m : ι, a n0 m * duhamelWeight β (e n0) (e m) :=
          Finset.single_le_sum (f := fun m => a n0 m * duhamelWeight β (e n0) (e m))
            (fun m _ => mul_nonneg (ha n0 m) (duhamelWeight_nonneg hβ_pos))
            (Finset.mem_univ m0)
        simpa [duhamelWeight, hn0, hm0] using h1
      have houter : (∑ m : ι, a n0 m * duhamelWeight β (e n0) (e m)) ≤
          ∑ n : ι, ∑ m : ι, a n m * duhamelWeight β (e n) (e m) :=
        Finset.single_le_sum (f := fun n => ∑ m : ι, a n m * duhamelWeight β (e n) (e m))
          (fun n _ => Finset.sum_nonneg (fun m _ =>
            mul_nonneg (ha n m) (duhamelWeight_nonneg hβ_pos))) (Finset.mem_univ n0)
      exact le_trans hinner houter
    have hinv_ge : (Fintype.card ι : ℝ)⁻¹ ≤ (∑ n : ι, Real.exp (-β * e n))⁻¹ :=
      inv_anti₀ (hZ_pos β) (hZ_le β hβ_pos)
    have hchi_ge : (Fintype.card ι : ℝ)⁻¹ * (a n0 m0 * β) ≤ duhamelChi e a β := by
      unfold duhamelChi
      calc (Fintype.card ι : ℝ)⁻¹ * (a n0 m0 * β)
          ≤ (∑ n : ι, Real.exp (-β * e n))⁻¹ * (a n0 m0 * β) :=
            mul_le_mul_of_nonneg_right hinv_ge (by positivity)
        _ ≤ (∑ n : ι, Real.exp (-β * e n))⁻¹ *
              ∑ n : ι, ∑ m : ι, a n m * duhamelWeight β (e n) (e m) :=
            mul_le_mul_of_nonneg_left hterm_le (le_of_lt (inv_pos.mpr (hZ_pos β)))
    have hbig : |C| + 1 ≤ (Fintype.card ι : ℝ)⁻¹ * (a n0 m0 * β) := by
      have hmul : (|C| + 1) * (Fintype.card ι : ℝ) ≤ a n0 m0 * β := by
        have := (div_le_iff₀ hpos).mp hβ_ge
        linarith
      rw [inv_mul_eq_div, le_div_iff₀ hcard_pos]
      exact hmul
    have hleC := hC β hβ_pos
    linarith [le_abs_self C]
  have hZ_lim : Filter.Tendsto (fun β : ℝ => ∑ n : ι, Real.exp (-β * e n))
      Filter.atTop (𝓝 (G.card : ℝ)) := by
    have hrew : ∀ β : ℝ, ∑ n : ι, Real.exp (-β * e n) =
        (G.card : ℝ) + ∑ n ∈ Gᶜ, Real.exp (-β * e n) := by
      intro β
      rw [← Finset.sum_add_sum_compl G]
      congr 1
      calc ∑ n ∈ G, Real.exp (-β * e n)
          = ∑ _n ∈ G, (1 : ℝ) := Finset.sum_congr rfl (fun n hn => by
              simp [(Finset.mem_filter.mp hn).2])
        _ = (G.card : ℝ) := by simp
    simp_rw [hrew]
    have htail : Filter.Tendsto (fun β : ℝ => ∑ n ∈ Gᶜ, Real.exp (-β * e n))
        Filter.atTop (𝓝 0) := by
      have hsum := tendsto_finsetSum Gᶜ (fun n hn => by
        have hne : e n ≠ 0 := by
          intro h0
          exact (Finset.mem_compl.mp hn) (Finset.mem_filter.mpr ⟨Finset.mem_univ n, h0⟩)
        have hpos : 0 < e n := lt_of_le_of_ne (he n) (Ne.symm hne)
        exact tendsto_exp_neg_mul_zero hpos)
      simpa using hsum
    simpa using tendsto_const_nhds.add htail
  have hnum_lim : Filter.Tendsto
      (fun β : ℝ => ∑ n : ι, ∑ m : ι, a n m * duhamelWeight β (e n) (e m))
      Filter.atTop
      (𝓝 (2 * ∑ n ∈ Gᶜ, ∑ m ∈ G, a n m / e n)) := by
    have hpair : ∀ n m : ι, Filter.Tendsto
        (fun β : ℝ => a n m * duhamelWeight β (e n) (e m))
        Filter.atTop
        (𝓝 (if n ∈ Gᶜ ∧ m ∈ G then a n m / e n
            else if n ∈ G ∧ m ∈ Gᶜ then a n m / e m else 0)) := by
      intro n m
      by_cases hnG : n ∈ G <;> by_cases hmG : m ∈ G
      · have hn0 : e n = 0 := (Finset.mem_filter.mp hnG).2
        have hm0 : e m = 0 := (Finset.mem_filter.mp hmG).2
        simp [hnG, hmG, hvanish n m hn0 hm0]
      · have hn0 : e n = 0 := (Finset.mem_filter.mp hnG).2
        have hm_pos : 0 < e m := lt_of_le_of_ne (he m) (Ne.symm (fun h =>
          hmG (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩)))
        have hne : e n ≠ e m := by linarith
        have hrew : ∀ β : ℝ, a n m * duhamelWeight β (e n) (e m) =
            a n m * ((1 - Real.exp (-β * e m)) / e m) := by
          intro β
          unfold duhamelWeight
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne), hn0]
          simp only [mul_zero, Real.exp_zero, zero_sub]
          ring
        simp_rw [hrew]
        have hlim : Filter.Tendsto (fun β : ℝ => a n m * ((1 - Real.exp (-β * e m)) / e m))
            Filter.atTop (𝓝 (a n m * ((1 - 0) / e m))) :=
          tendsto_const_nhds.mul ((tendsto_const_nhds.sub (tendsto_exp_neg_mul_zero hm_pos)).div_const _)
        have hcm : m ∈ Gᶜ := Finset.mem_compl.mpr hmG
        have hcn : ¬ (n ∈ Gᶜ) := by simp [hnG]
        have hgoal : a n m * ((1 - 0) / e m) = a n m / e m := by ring
        rw [hgoal] at hlim
        simpa [hcn, hnG, hcm] using hlim
      · have hm0 : e m = 0 := (Finset.mem_filter.mp hmG).2
        have hn_pos : 0 < e n := lt_of_le_of_ne (he n) (Ne.symm (fun h =>
          hnG (Finset.mem_filter.mpr ⟨Finset.mem_univ n, h⟩)))
        have hne : e n ≠ e m := by linarith
        have hrew : ∀ β : ℝ, a n m * duhamelWeight β (e n) (e m) =
            a n m * ((1 - Real.exp (-β * e n)) / e n) := by
          intro β
          unfold duhamelWeight
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne), hm0]
          simp only [mul_zero, Real.exp_zero, sub_zero]
        simp_rw [hrew]
        have hlim : Filter.Tendsto (fun β : ℝ => a n m * ((1 - Real.exp (-β * e n)) / e n))
            Filter.atTop (𝓝 (a n m * ((1 - 0) / e n))) :=
          tendsto_const_nhds.mul ((tendsto_const_nhds.sub (tendsto_exp_neg_mul_zero hn_pos)).div_const _)
        have hcn : n ∈ Gᶜ := Finset.mem_compl.mpr hnG
        have hgoal : a n m * ((1 - 0) / e n) = a n m / e n := by ring
        rw [hgoal] at hlim
        simpa [hcn, hmG] using hlim
      · have hn_pos : 0 < e n := lt_of_le_of_ne (he n) (Ne.symm (fun h =>
          hnG (Finset.mem_filter.mpr ⟨Finset.mem_univ n, h⟩)))
        have hm_pos : 0 < e m := lt_of_le_of_ne (he m) (Ne.symm (fun h =>
          hmG (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩)))
        have hcm : m ∈ Gᶜ := Finset.mem_compl.mpr hmG
        have hcn : n ∈ Gᶜ := Finset.mem_compl.mpr hnG
        simp only [hnG, hmG, hcn, hcm, and_false, false_and, ↓reduceIte]
        by_cases heq : e n = e m
        · have hrew : ∀ β : ℝ, a n m * duhamelWeight β (e n) (e m) =
              a n m * (β * Real.exp (-β * e n)) := by
            intro β; unfold duhamelWeight
            rw [ite_eq_left_iff.mpr (fun h => absurd heq h)]
          simp_rw [hrew]
          simpa using tendsto_const_nhds.mul (tendsto_mul_exp_neg_mul_zero hn_pos)
        · have hrew : ∀ β : ℝ, a n m * duhamelWeight β (e n) (e m) =
              a n m * ((Real.exp (-β * e m) - Real.exp (-β * e n)) / (e n - e m)) := by
            intro β
            unfold duhamelWeight
            rw [ite_eq_right_iff.mpr (fun h => absurd h heq)]
          simp_rw [hrew]
          have hsub : Filter.Tendsto (fun β : ℝ => (Real.exp (-β * e m) - Real.exp (-β * e n)) / (e n - e m))
              Filter.atTop (𝓝 ((0 - 0) / (e n - e m))) :=
            ((tendsto_exp_neg_mul_zero hm_pos).sub (tendsto_exp_neg_mul_zero hn_pos)).div_const _
          simpa using tendsto_const_nhds.mul hsub
    have hsum_lim := tendsto_finsetSum Finset.univ (fun n _ =>
      tendsto_finsetSum Finset.univ (fun m _ => hpair n m))
    have hval : (∑ n : ι, ∑ m : ι,
        (if n ∈ Gᶜ ∧ m ∈ G then a n m / e n
         else if n ∈ G ∧ m ∈ Gᶜ then a n m / e m else 0)) =
        2 * ∑ n ∈ Gᶜ, ∑ m ∈ G, a n m / e n := by
      have hsplit : ∀ n m : ι,
          (if n ∈ Gᶜ ∧ m ∈ G then a n m / e n
           else if n ∈ G ∧ m ∈ Gᶜ then a n m / e m else 0) =
          (if n ∈ Gᶜ ∧ m ∈ G then a n m / e n else 0) +
          (if n ∈ G ∧ m ∈ Gᶜ then a n m / e m else 0) := by
        intro n m
        by_cases h1 : n ∈ G <;> by_cases h2 : m ∈ G <;> simp [h1, h2]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hGc_eq : Finset.univ.filter (fun x : ι => x ∉ G) = Gᶜ := by
        ext x; simp
      have hA : (∑ n : ι, ∑ m : ι, if n ∈ Gᶜ ∧ m ∈ G then a n m / e n else 0) =
          ∑ n ∈ Gᶜ, ∑ m ∈ G, a n m / e n := by
        have hstep : ∀ n : ι, (∑ m : ι, if n ∈ Gᶜ ∧ m ∈ G then a n m / e n else 0) =
            if n ∈ Gᶜ then ∑ m ∈ G, a n m / e n else 0 := by
          intro n
          by_cases hn : n ∈ Gᶜ
          · simp [hn]
          · simp [hn]
        simp_rw [hstep]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hflt : Finset.univ.filter (fun x : ι => x ∈ Gᶜ) = Gᶜ := by ext x; simp
        rw [hflt]
      have hB : (∑ n : ι, ∑ m : ι, if n ∈ G ∧ m ∈ Gᶜ then a n m / e m else 0) =
          ∑ n ∈ Gᶜ, ∑ m ∈ G, a n m / e n := by
        have hstep : ∀ n : ι, (∑ m : ι, if n ∈ G ∧ m ∈ Gᶜ then a n m / e m else 0) =
            if n ∈ G then ∑ m ∈ Gᶜ, a n m / e m else 0 := by
          intro n
          by_cases hn : n ∈ G
          · simp only [hn, true_and, ↓reduceIte]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            have hflt : Finset.univ.filter (fun x : ι => x ∈ Gᶜ) = Gᶜ := by ext x; simp
            rw [hflt]
          · simp [hn]
        simp_rw [hstep]
        have h1 : (∑ n : ι, if n ∈ G then ∑ m ∈ Gᶜ, a n m / e m else 0) =
            ∑ n ∈ G, ∑ m ∈ Gᶜ, a n m / e m := by
          simp
        rw [h1, Finset.sum_comm]
        exact Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => by
          rw [ha_symm m n]))
      rw [hA, hB]; ring
    rwa [hval] at hsum_lim
  have hchi_lim : Filter.Tendsto (duhamelChi e a) Filter.atTop
      (𝓝 (2 * (((G.card : ℝ)⁻¹) * ∑ n ∈ Gᶜ, ∑ m ∈ G, a n m / e n))) := by
    have hmul := (hZ_lim.inv₀ (ne_of_gt hGcard_pos)).mul hnum_lim
    have hEq : (G.card : ℝ)⁻¹ * (2 * ∑ n ∈ Gᶜ, ∑ m ∈ G, a n m / e n) =
        2 * ((G.card : ℝ)⁻¹ * ∑ n ∈ Gᶜ, ∑ m ∈ G, a n m / e n) := by ring
    rwa [hEq] at hmul
  have hle : 2 * (((G.card : ℝ)⁻¹) * ∑ n ∈ Gᶜ, ∑ m ∈ G, a n m / e n) ≤ C := by
    apply le_of_tendsto hchi_lim
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    exact hC β hβ
  exact ⟨hvanish, hchi_lim, hle⟩

private lemma posSemidef_ker_iff {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosSemidef) (v : Fin d → ℂ) :
    star v ⬝ᵥ (P *ᵥ v) = 0 ↔ P *ᵥ v = 0 := by
  constructor
  · intro h0
    let U : Matrix (Fin d) (Fin d) ℂ := hP.isHermitian.eigenvectorUnitary
    let lam : Fin d → ℝ := hP.isHermitian.eigenvalues
    have hlam : ∀ i, 0 ≤ lam i := hP.eigenvalues_nonneg
    have hspec : P = U * Matrix.diagonal (fun i => (lam i : ℂ)) * star U :=
      hP.isHermitian.spectral_theorem
    let w : Fin d → ℂ := star U *ᵥ v
    have hdot : star v ⬝ᵥ (P *ᵥ v) = ∑ i : Fin d, (lam i : ℂ) * (star (w i) * w i) := by
      have h1 : star v ⬝ᵥ (P *ᵥ v) = star w ⬝ᵥ (Matrix.diagonal (fun i => (lam i : ℂ)) *ᵥ w) := by
        rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        change star v ⬝ᵥ (U *ᵥ (Matrix.diagonal (fun i => (lam i : ℂ)) *ᵥ w)) = _
        have hsw : star w = star v ᵥ* U := by
          dsimp only [w]
          rw [Matrix.star_mulVec, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
        rw [hsw, Matrix.dotProduct_mulVec]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    have hre : ∑ i : Fin d, lam i * Complex.normSq (w i) = 0 := by
      have h := congr_arg Complex.re (hdot.symm.trans h0)
      rw [Complex.zero_re, Complex.re_sum] at h
      have hterm : ∀ i : Fin d, ((lam i : ℂ) * (star (w i) * w i)).re =
          lam i * Complex.normSq (w i) := by
        intro i
        have hconj : star (w i) * w i = (Complex.normSq (w i) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
        rw [hconj, ← Complex.ofReal_mul, Complex.ofReal_re]
      simp_rw [hterm] at h
      exact h
    have hall : ∀ i : Fin d, lam i * Complex.normSq (w i) = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (hlam j) (Complex.normSq_nonneg _))).mp hre i (Finset.mem_univ i)
    have hdiag0 : Matrix.diagonal (fun i => (lam i : ℂ)) *ᵥ w = 0 := by
      funext i
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
      rcases mul_eq_zero.mp (hall i) with hli | hwi
      · simp [hli]
      · have : w i = 0 := Complex.normSq_eq_zero.mp hwi
        simp [this]
    rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change U *ᵥ (Matrix.diagonal (fun i => (lam i : ℂ)) *ᵥ w) = 0
    rw [hdiag0, Matrix.mulVec_zero]
  · intro h0; rw [h0, dotProduct_zero]

private lemma unitary_diag_isHermitian {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (f : Fin d → ℝ) :
    (U * Matrix.diagonal (fun i => (f i : ℂ)) * star U).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  simp [Matrix.diagonal_apply]

private lemma conj_herm_sandwich {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A * B * A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hA.eq, hB.eq, Matrix.mul_assoc]

private lemma conj_herm_sandwich_conj {d : ℕ} {A X : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) : (A * X * A)ᴴ = A * Xᴴ * A := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, Matrix.mul_assoc]

theorem lieb_schupp_abs_variational_and_kernel_invariance_proof
    {d m : ℕ}
    (Hminus : Matrix (Fin d) (Fin d) ℂ) (hH : Hminus.IsHermitian)
    (B : Fin m → Matrix (Fin d) (Fin d) ℂ) (hB : ∀ ν : Fin m, (B ν).IsHermitian) :
    (∀ C : Matrix (Fin d) (Fin d) ℂ,
      liebSchuppOp Hminus B Cᴴ = (liebSchuppOp Hminus B C)ᴴ) ∧
    (∀ (C : Matrix (Fin d) (Fin d) ℂ) (hC : C.IsHermitian),
      (hermitianAbs hC).PosSemidef ∧
      ((hermitianAbs hC)ᴴ * hermitianAbs hC).trace = (Cᴴ * C).trace ∧
      ((hermitianAbs hC)ᴴ * liebSchuppOp Hminus B (hermitianAbs hC)).trace.re ≤
        (Cᴴ * liebSchuppOp Hminus B C).trace.re) ∧
    (∀ (P : Matrix (Fin d) (Fin d) ℂ) (E0 : ℝ),
      P.PosSemidef → liebSchuppOp Hminus B P = (E0 : ℂ) • P →
      ∀ v : Fin d → ℂ, P *ᵥ v = 0 →
        Hminus *ᵥ v ∈ LinearMap.ker P.mulVecLin ∧
        ∀ ν : Fin m, B ν *ᵥ v ∈ LinearMap.ker P.mulVecLin) := by
  have hadj : ∀ C : Matrix (Fin d) (Fin d) ℂ,
      liebSchuppOp Hminus B Cᴴ = (liebSchuppOp Hminus B C)ᴴ := by
    intro C
    unfold liebSchuppOp
    simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_sum, hH.eq, fun ν => (hB ν).eq, Matrix.mul_assoc, add_comm]
  refine ⟨hadj, ?_, ?_⟩
  · intro C hC
    let U : Matrix (Fin d) (Fin d) ℂ := hC.eigenvectorUnitary
    let lam : Fin d → ℝ := hC.eigenvalues
    let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (lam i : ℂ))
    let Dabs : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => ((|lam i| : ℝ) : ℂ))
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self hC.eigenvectorUnitary
    have hC_eq : C = U * D * star U := hC.spectral_theorem
    have hAbs_eq : hermitianAbs hC = U * Dabs * star U := rfl
    have hAbs_psd : (hermitianAbs hC).PosSemidef := by
      have hDabs_psd : Dabs.PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i
        rw [Complex.nonneg_iff]
        exact ⟨abs_nonneg (lam i), rfl⟩
      rw [hAbs_eq]
      exact hDabs_psd.mul_mul_conjTranspose_same U
    have hAbs_herm : (hermitianAbs hC).IsHermitian := hAbs_psd.isHermitian
    have hsq_eq : (hermitianAbs hC) * (hermitianAbs hC) = C * C := by
      rw [hAbs_eq, hC_eq]
      have h1 : (U * Dabs * star U) * (U * Dabs * star U) = U * (Dabs * Dabs) * star U := by
        calc (U * Dabs * star U) * (U * Dabs * star U)
            = U * Dabs * (star U * U) * Dabs * star U := by simp [Matrix.mul_assoc]
          _ = U * (Dabs * Dabs) * star U := by rw [hUU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      have h2 : (U * D * star U) * (U * D * star U) = U * (D * D) * star U := by
        calc (U * D * star U) * (U * D * star U)
            = U * D * (star U * U) * D * star U := by simp [Matrix.mul_assoc]
          _ = U * (D * D) * star U := by rw [hUU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      rw [h1, h2]
      congr 2
      ext i j
      simp only [Dabs, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs
      · norm_cast; simp
      · rfl
    have hnorm_eq : ((hermitianAbs hC)ᴴ * hermitianAbs hC).trace = (Cᴴ * C).trace := by
      rw [hAbs_herm.eq, hC.eq, hsq_eq]
    have hH_eq :
        ((hermitianAbs hC)ᴴ * (Hminus * hermitianAbs hC + hermitianAbs hC * Hminus)).trace =
          (Cᴴ * (Hminus * C + C * Hminus)).trace := by
      rw [hAbs_herm.eq, hC.eq, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add]
      have h1 : (hermitianAbs hC * (Hminus * hermitianAbs hC)).trace =
          (Hminus * (hermitianAbs hC * hermitianAbs hC)).trace := by
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      have h2 : (C * (Hminus * C)).trace = (Hminus * (C * C)).trace := by
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      have h3 : (hermitianAbs hC * (hermitianAbs hC * Hminus)).trace =
          (C * (C * Hminus)).trace := by
        rw [← Matrix.mul_assoc, hsq_eq, Matrix.mul_assoc]
      rw [h1, h2, h3, hsq_eq]
    have hB_le : ∀ ν : Fin m,
        (Cᴴ * (B ν * C * B ν)).trace.re ≤
          ((hermitianAbs hC)ᴴ * (B ν * hermitianAbs hC * B ν)).trace.re := by
      intro ν
      let Btilde : Matrix (Fin d) (Fin d) ℂ := star U * B ν * U
      have hBt_herm : Btilde.IsHermitian := by
        dsimp only [Btilde]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, (hB ν).eq,
          Matrix.mul_assoc]
      have htr_diag : ∀ f : Fin d → ℝ,
          let M := U * Matrix.diagonal (fun i => (f i : ℂ)) * star U
          (M * (B ν * M * B ν)).trace.re =
            ∑ i : Fin d, ∑ j : Fin d, f i * f j * Complex.normSq (Btilde i j) := by
        intro f
        dsimp only
        have hstep :
            ((U * Matrix.diagonal (fun i => (f i : ℂ)) * star U) *
              (B ν * (U * Matrix.diagonal (fun i => (f i : ℂ)) * star U) * B ν)).trace =
            (Matrix.diagonal (fun i => (f i : ℂ)) * Btilde *
              Matrix.diagonal (fun i => (f i : ℂ)) * Btilde).trace := by
          let Df := Matrix.diagonal (fun i => (f i : ℂ))
          calc ((U * Df * star U) * (B ν * (U * Df * star U) * B ν)).trace
              = ((U * Df) * (star U * B ν * U * Df * star U * B ν)).trace := by
                simp only [Matrix.mul_assoc]
            _ = ((star U * B ν * U * Df * star U * B ν) * (U * Df)).trace :=
                Matrix.trace_mul_comm _ _
            _ = ((Btilde * Df * Btilde) * Df).trace := by
                dsimp only [Btilde]; simp only [Matrix.mul_assoc]
            _ = (Df * (Btilde * Df * Btilde)).trace := Matrix.trace_mul_comm _ _
            _ = (Df * Btilde * Df * Btilde).trace := by simp only [Matrix.mul_assoc]
        rw [hstep]
        have hmul_diag : ∀ i j : Fin d,
            (Matrix.diagonal (fun i => (f i : ℂ)) * Btilde *
              Matrix.diagonal (fun i => (f i : ℂ))) i j =
            (f i : ℂ) * Btilde i j * (f j : ℂ) := by
          intro i j
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hmul_diag, Complex.re_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hji : Btilde j i = star (Btilde i j) := by
          have := congr_fun (congr_fun hBt_herm.eq j) i
          simpa [Matrix.conjTranspose_apply] using this.symm
        have hprod : ((f i : ℂ) * Btilde i j * (f j : ℂ) * Btilde j i) =
            ((f i * f j * Complex.normSq (Btilde i j) : ℝ) : ℂ) := by
          rw [hji]
          have hns : Btilde i j * star (Btilde i j) = (Complex.normSq (Btilde i j) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj]
          calc (f i : ℂ) * Btilde i j * (f j : ℂ) * star (Btilde i j)
              = (f i : ℂ) * (f j : ℂ) * (Btilde i j * star (Btilde i j)) := by ring
            _ = (f i : ℂ) * (f j : ℂ) * (Complex.normSq (Btilde i j) : ℂ) := by rw [hns]
            _ = ((f i * f j * Complex.normSq (Btilde i j) : ℝ) : ℂ) := by push_cast; ring
        rw [hprod, Complex.ofReal_re]
      have h1 := htr_diag lam
      have h2 := htr_diag (fun i => |lam i|)
      dsimp only at h1 h2
      rw [← hC_eq] at h1
      rw [← hAbs_eq] at h2
      rw [hC.eq, hAbs_herm.eq, h1, h2]
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      have hle : lam i * lam j ≤ |lam i| * |lam j| := by
        rw [← abs_mul]; exact le_abs_self _
      exact mul_le_mul_of_nonneg_right hle (Complex.normSq_nonneg _)
    refine ⟨hAbs_psd, hnorm_eq, ?_⟩
    unfold liebSchuppOp
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Complex.sub_re, Complex.sub_re, hH_eq]
    rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum,
      Complex.re_sum, Complex.re_sum]
    have hsum_le : ∑ ν : Fin m, (Cᴴ * (B ν * C * B ν)).trace.re ≤
        ∑ ν : Fin m, ((hermitianAbs hC)ᴴ * (B ν * hermitianAbs hC * B ν)).trace.re :=
      Finset.sum_le_sum (fun ν _ => hB_le ν)
    linarith
  · intro P E0 hP_psd hP_eig v hv
    have hP_herm : P.IsHermitian := hP_psd.isHermitian
    have hv_lhs : star v ⬝ᵥ (liebSchuppOp Hminus B P *ᵥ v) = 0 := by
      rw [hP_eig, Matrix.smul_mulVec, hv, smul_zero, dotProduct_zero]
    have hterm1 : star v ⬝ᵥ ((Hminus * P) *ᵥ v) = 0 := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, dotProduct_zero]
    have hterm2 : star v ⬝ᵥ ((P * Hminus) *ᵥ v) = 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hstar : star v ᵥ* P = 0 := by
        have := congr_arg star hv
        rw [Matrix.star_mulVec, hP_herm.eq, star_zero] at this
        exact this
      rw [hstar, zero_dotProduct]
    have hBsum : ∑ ν : Fin m, star (B ν *ᵥ v) ⬝ᵥ (P *ᵥ (B ν *ᵥ v)) = 0 := by
      have hexp : star v ⬝ᵥ (liebSchuppOp Hminus B P *ᵥ v) =
          star v ⬝ᵥ ((Hminus * P) *ᵥ v) + star v ⬝ᵥ ((P * Hminus) *ᵥ v) -
            ∑ ν : Fin m, star (B ν *ᵥ v) ⬝ᵥ (P *ᵥ (B ν *ᵥ v)) := by
        unfold liebSchuppOp
        rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add]
        congr 1
        rw [Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl (fun ν _ => ?_)
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
        congr 1
        rw [Matrix.star_mulVec, (hB ν).eq]
      rw [hexp, hterm1, hterm2, zero_add, zero_sub, neg_eq_zero] at hv_lhs
      exact hv_lhs
    have hBsum_re : ∑ ν : Fin m, (star (B ν *ᵥ v) ⬝ᵥ (P *ᵥ (B ν *ᵥ v))).re = 0 := by
      have := congr_arg Complex.re hBsum
      rwa [Complex.zero_re, Complex.re_sum] at this
    have hB_nonneg : ∀ ν : Fin m, 0 ≤ (star (B ν *ᵥ v) ⬝ᵥ (P *ᵥ (B ν *ᵥ v))).re := fun ν => by
      have hge := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP_psd).2 (B ν *ᵥ v)
      exact (Complex.nonneg_iff.mp hge).1
    have hB_ker : ∀ ν : Fin m, B ν *ᵥ v ∈ LinearMap.ker P.mulVecLin := by
      intro ν
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← posSemidef_ker_iff hP_psd]
      have hre0 : (star (B ν *ᵥ v) ⬝ᵥ (P *ᵥ (B ν *ᵥ v))).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hB_nonneg j)).mp hBsum_re ν (Finset.mem_univ ν)
      have him0 : (star (B ν *ᵥ v) ⬝ᵥ (P *ᵥ (B ν *ᵥ v))).im = 0 := by
        have hge := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP_psd).2 (B ν *ᵥ v)
        exact (Complex.nonneg_iff.mp hge).2.symm
      exact Complex.ext hre0 him0
    have hH_ker : Hminus *ᵥ v ∈ LinearMap.ker P.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      have h0 : liebSchuppOp Hminus B P *ᵥ v = 0 := by
        rw [hP_eig, Matrix.smul_mulVec, hv, smul_zero]
      unfold liebSchuppOp at h0
      rw [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero,
        zero_add, ← Matrix.mulVec_mulVec, Matrix.sum_mulVec] at h0
      have hsum0 : ∑ ν : Fin m, (B ν * P * B ν) *ᵥ v = 0 := by
        refine Finset.sum_eq_zero (fun ν _ => ?_)
        have hBv : P *ᵥ (B ν *ᵥ v) = 0 := hB_ker ν
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_zero]
      rw [hsum0, sub_zero] at h0
      exact h0
    exact ⟨hH_ker, hB_ker⟩

theorem ground_uniqueness_and_strict_bond_rp_proof
    {d m : ℕ}
    (Hminus : Matrix (Fin d) (Fin d) ℂ) (hH : Hminus.IsHermitian)
    (B : Fin m → Matrix (Fin d) (Fin d) ℂ) (hB : ∀ ν : Fin m, (B ν).IsHermitian)
    (hIrred : IsIrreducibleFamily Hminus B)
    (E0 : ℝ) (P : Matrix (Fin d) (Fin d) ℂ)
    (hP_ne : P ≠ 0) (hP_psd : P.PosSemidef)
    (hP_eig : liebSchuppOp Hminus B P = (E0 : ℂ) • P) :
    P.PosDef ∧
    (∀ C : Matrix (Fin d) (Fin d) ℂ,
      liebSchuppOp Hminus B C = (E0 : ℂ) • C → ∃ c : ℂ, C = c • P) ∧
    (∀ X : Matrix (Fin d) (Fin d) ℂ, X ≠ 0 →
      0 < (P * X * P * Xᴴ).trace.re ∧ (P * X * P * Xᴴ).trace.im = 0) := by
  have hLS := lieb_schupp_abs_variational_and_kernel_invariance_proof Hminus hH B hB
  have hPosDef_of_psd : ∀ Q : Matrix (Fin d) (Fin d) ℂ,
      Q ≠ 0 → Q.PosSemidef → liebSchuppOp Hminus B Q = (E0 : ℂ) • Q → Q.PosDef := by
    intro Q hQ_ne hQ_psd hQ_eig
    have hker_inv := hLS.2.2 Q E0 hQ_psd hQ_eig
    have hW := hIrred (LinearMap.ker Q.mulVecLin)
      (fun v hv => (hker_inv v hv).1)
      (fun ν v hv => (hker_inv v hv).2 ν)
    have hker_bot : LinearMap.ker Q.mulVecLin = ⊥ := by
      rcases hW with hbot | htop
      · exact hbot
      · exfalso
        apply hQ_ne
        ext i j
        have hv : Q *ᵥ Pi.single j (1 : ℂ) = 0 := by
          have : Pi.single j (1 : ℂ) ∈ LinearMap.ker Q.mulVecLin := by rw [htop]; trivial
          exact this
        have hij := congr_fun hv i
        simpa [Matrix.mulVec_single] using hij
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hQ_psd.isHermitian, fun v hv => ?_⟩
    have hge := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ_psd).2 v
    have hne0 : star v ⬝ᵥ (Q *ᵥ v) ≠ 0 := by
      intro h0
      have hQv : Q *ᵥ v = 0 := (posSemidef_ker_iff hQ_psd v).mp h0
      have hmem : v ∈ LinearMap.ker Q.mulVecLin := hQv
      rw [hker_bot] at hmem
      exact hv hmem
    exact lt_of_le_of_ne hge (Ne.symm hne0)
  have hP_pd : P.PosDef := hPosDef_of_psd P hP_ne hP_psd hP_eig
  have hd_nonempty : Nonempty (Fin d) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hP_ne (Subsingleton.elim P 0)
  let U : Matrix (Fin d) (Fin d) ℂ := hP_pd.isHermitian.eigenvectorUnitary
  let lam : Fin d → ℝ := hP_pd.isHermitian.eigenvalues
  have hlam_pos : ∀ i : Fin d, 0 < lam i := hP_pd.eigenvalues_pos
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hP_pd.isHermitian.eigenvectorUnitary
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self hP_pd.isHermitian.eigenvectorUnitary
  let R : Matrix (Fin d) (Fin d) ℂ :=
    U * Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * star U
  let Rinv : Matrix (Fin d) (Fin d) ℂ :=
    U * Matrix.diagonal (fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) * star U
  have hR_herm : R.IsHermitian := unitary_diag_isHermitian U (fun i => Real.sqrt (lam i))
  have hRinv_herm : Rinv.IsHermitian := unitary_diag_isHermitian U (fun i => (Real.sqrt (lam i))⁻¹)
  have hRR : R * R = P := by
    dsimp only [R]
    calc (U * Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * star U) *
          (U * Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * star U)
        = U * (Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ))) * star U := by
          simp only [Matrix.mul_assoc]
          have h1 : star U * (U * (Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * star U)) =
              Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * star U := by
            rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
          rw [h1]
      _ = U * Matrix.diagonal (fun i => (lam i : ℂ)) * star U := by
          congr 2
          ext i j
          simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
          split_ifs
          · norm_cast; exact Real.mul_self_sqrt (le_of_lt (hlam_pos i))
          · rfl
      _ = P := hP_pd.isHermitian.spectral_theorem.symm
  have hR_Rinv : R * Rinv = 1 := by
    dsimp only [R, Rinv]
    calc (U * Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * star U) *
          (U * Matrix.diagonal (fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) * star U)
        = U * (Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ))) * star U := by
          simp only [Matrix.mul_assoc]
          have h1 : star U * (U * (Matrix.diagonal (fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) * star U)) =
              Matrix.diagonal (fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) * star U := by
            rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
          rw [h1]
      _ = U * (1 : Matrix (Fin d) (Fin d) ℂ) * star U := by
          congr 2
          ext i j
          simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with hij
          · subst hij
            norm_cast
            exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hlam_pos i)))
          · rfl
      _ = 1 := by rw [Matrix.mul_one, hUU']
  have hRinv_R : Rinv * R = 1 := by
    dsimp only [R, Rinv]
    calc (U * Matrix.diagonal (fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) * star U) *
          (U * Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * star U)
        = U * (Matrix.diagonal (fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ))) * star U := by
          simp only [Matrix.mul_assoc]
          have h1 : star U * (U * (Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * star U)) =
              Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * star U := by
            rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
          rw [h1]
      _ = U * (1 : Matrix (Fin d) (Fin d) ℂ) * star U := by
          congr 2
          ext i j
          simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with hij
          · subst hij
            norm_cast
            exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hlam_pos i)))
          · rfl
      _ = 1 := by rw [Matrix.mul_one, hUU']
  have hlin_add : ∀ A1 A2 : Matrix (Fin d) (Fin d) ℂ,
      liebSchuppOp Hminus B (A1 + A2) = liebSchuppOp Hminus B A1 + liebSchuppOp Hminus B A2 := by
    intro A1 A2; unfold liebSchuppOp
    simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
    abel
  have hlin_sub : ∀ A1 A2 : Matrix (Fin d) (Fin d) ℂ,
      liebSchuppOp Hminus B (A1 - A2) = liebSchuppOp Hminus B A1 - liebSchuppOp Hminus B A2 := by
    intro A1 A2; unfold liebSchuppOp
    simp [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
    abel
  have hlin_smul : ∀ (α : ℂ) (A1 : Matrix (Fin d) (Fin d) ℂ),
      liebSchuppOp Hminus B (α • A1) = α • liebSchuppOp Hminus B A1 := by
    intro α A1; unfold liebSchuppOp
    simp [← Finset.smul_sum, smul_add, smul_sub]
  have hHerm_unique : ∀ Q : Matrix (Fin d) (Fin d) ℂ,
      Q.IsHermitian → liebSchuppOp Hminus B Q = (E0 : ℂ) • Q → ∃ t : ℝ, Q = (t : ℂ) • P := by
    intro Q hQ_herm hQ_eig
    let M : Matrix (Fin d) (Fin d) ℂ := Rinv * Q * Rinv
    have hM_herm : M.IsHermitian := conj_herm_sandwich hRinv_herm hQ_herm
    let μ : Fin d → ℝ := hM_herm.eigenvalues
    let Um : Matrix (Fin d) (Fin d) ℂ := hM_herm.eigenvectorUnitary
    have hUmU : star Um * Um = 1 := Unitary.coe_star_mul_self hM_herm.eigenvectorUnitary
    have hUmU' : Um * star Um = 1 := Unitary.coe_mul_star_self hM_herm.eigenvectorUnitary
    have hMspec : M = Um * Matrix.diagonal (fun i => (μ i : ℂ)) * star Um :=
      hM_herm.spectral_theorem
    have himg_ne : (Finset.univ.image μ).Nonempty := by
      rcases hd_nonempty with ⟨i0⟩
      exact ⟨μ i0, Finset.mem_image_of_mem _ (Finset.mem_univ i0)⟩
    let t : ℝ := (Finset.univ.image μ).min' himg_ne
    have ht_le : ∀ i : Fin d, t ≤ μ i := fun i =>
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have ht_mem : ∃ i0 : Fin d, μ i0 = t := by
      have hm := Finset.min'_mem (Finset.univ.image μ) himg_ne
      rcases Finset.mem_image.mp hm with ⟨i0, _, hi0⟩
      exact ⟨i0, hi0⟩
    rcases ht_mem with ⟨i0, hi0⟩
    have hMt_psd : (M - (t : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
      have h1spec : (t : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
          Um * Matrix.diagonal (fun _ : Fin d => (t : ℂ)) * star Um := by
        have hdiag : Matrix.diagonal (fun _ : Fin d => (t : ℂ)) = (t : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
          ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
        rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUmU']
      have hrew : M - (t : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
          Um * Matrix.diagonal (fun i => ((μ i - t : ℝ) : ℂ)) * star Um := by
        calc M - (t : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
            = Um * Matrix.diagonal (fun i => (μ i : ℂ)) * star Um -
                Um * Matrix.diagonal (fun _ : Fin d => (t : ℂ)) * star Um := by
              rw [hMspec, h1spec]
          _ = Um * (Matrix.diagonal (fun i => (μ i : ℂ)) -
                Matrix.diagonal (fun _ : Fin d => (t : ℂ))) * star Um := by
              rw [← Matrix.sub_mul, ← Matrix.mul_sub]
          _ = Um * Matrix.diagonal (fun i => ((μ i - t : ℝ) : ℂ)) * star Um := by
              congr 2
              ext i j
              simp only [Matrix.sub_apply, Matrix.diagonal_apply]
              split_ifs <;> simp
      rw [hrew]
      have hD_psd : (Matrix.diagonal (fun i => ((μ i - t : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i
        rw [Complex.nonneg_iff]
        exact ⟨sub_nonneg.mpr (ht_le i), rfl⟩
      exact hD_psd.mul_mul_conjTranspose_same Um
    let Q' : Matrix (Fin d) (Fin d) ℂ := Q - (t : ℂ) • P
    have hQ'_eq : Q' = R * (M - (t : ℂ) • 1) * R := by
      dsimp only [Q', M]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRR]
      congr 1
      calc Q = (R * Rinv) * Q * (Rinv * R) := by rw [hR_Rinv, hRinv_R, Matrix.one_mul, Matrix.mul_one]
        _ = R * (Rinv * Q * Rinv) * R := by simp [Matrix.mul_assoc]
    have hQ'_psd : Q'.PosSemidef := by
      rw [hQ'_eq]
      have h1 : R * (M - (t : ℂ) • 1) * R = R * (M - (t : ℂ) • 1) * Rᴴ := by rw [hR_herm.eq]
      rw [h1]
      exact hMt_psd.mul_mul_conjTranspose_same R
    have hQ'_eig : liebSchuppOp Hminus B Q' = (E0 : ℂ) • Q' := by
      change liebSchuppOp Hminus B (Q - (t : ℂ) • P) = (E0 : ℂ) • (Q - (t : ℂ) • P)
      rw [hlin_sub, hlin_smul, hQ_eig, hP_eig, smul_sub, smul_comm]
    let w : Fin d → ℂ := Um *ᵥ Pi.single i0 (1 : ℂ)
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h1 : star Um *ᵥ w = 0 := by rw [hw0, Matrix.mulVec_zero]
      dsimp only [w] at h1
      rw [Matrix.mulVec_mulVec, hUmU, Matrix.one_mulVec] at h1
      have h0 := congr_fun h1 i0
      simp at h0
    have hMw : (M - (t : ℂ) • 1) *ᵥ w = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hMeig : M *ᵥ w = (μ i0 : ℂ) • w := by
        dsimp only [w]
        rw [hMspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec (Pi.single i0 (1 : ℂ)) (star Um) Um, hUmU, Matrix.one_mulVec]
        have hsingle : Matrix.diagonal (fun i => (μ i : ℂ)) *ᵥ Pi.single i0 (1 : ℂ) =
            (μ i0 : ℂ) • Pi.single i0 (1 : ℂ) := by
          funext i
          rw [Matrix.mulVec_diagonal]
          by_cases h : i = i0 <;> simp [h]
        rw [hsingle, Matrix.mulVec_smul]
      rw [hMeig, hi0, sub_self]
    let v : Fin d → ℂ := Rinv *ᵥ w
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h1 : R *ᵥ v = 0 := by rw [hv0, Matrix.mulVec_zero]
      dsimp only [v] at h1
      rw [Matrix.mulVec_mulVec, hR_Rinv, Matrix.one_mulVec] at h1
      exact hw_ne h1
    have hQ'v : Q' *ᵥ v = 0 := by
      rw [hQ'_eq]
      dsimp only [v]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec w R Rinv, hR_Rinv, Matrix.one_mulVec, hMw, Matrix.mulVec_zero]
    have hQ'0 : Q' = 0 := by
      by_contra hne
      have hpd := hPosDef_of_psd Q' hne hQ'_psd hQ'_eig
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv_ne
      rw [hQ'v, dotProduct_zero] at hpos
      exact lt_irrefl _ hpos
    exact ⟨t, sub_eq_zero.mp hQ'0⟩
  refine ⟨hP_pd, ?_, ?_⟩
  · intro C hC_eig
    have hCh_eig : liebSchuppOp Hminus B Cᴴ = (E0 : ℂ) • Cᴴ := by
      rw [hLS.1 C, hC_eig, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    let Q1 : Matrix (Fin d) (Fin d) ℂ := ((1 / 2 : ℝ) : ℂ) • (C + Cᴴ)
    let Q2 : Matrix (Fin d) (Fin d) ℂ := (-(Complex.I / 2)) • (C - Cᴴ)
    have hQ1_herm : Q1.IsHermitian := by
      dsimp only [Q1]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal, add_comm]
    have hQ2_herm : Q2.IsHermitian := by
      dsimp only [Q2]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose]
      have hstarI : star (-(Complex.I / 2)) = Complex.I / 2 := by
        simp; ring
      rw [hstarI]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    have hQ1_eig : liebSchuppOp Hminus B Q1 = (E0 : ℂ) • Q1 := by
      dsimp only [Q1]
      rw [hlin_smul, hlin_add, hC_eig, hCh_eig, ← smul_add, smul_comm]
    have hQ2_eig : liebSchuppOp Hminus B Q2 = (E0 : ℂ) • Q2 := by
      dsimp only [Q2]
      rw [hlin_smul, hlin_sub, hC_eig, hCh_eig, ← smul_sub, smul_comm]
    rcases hHerm_unique Q1 hQ1_herm hQ1_eig with ⟨t1, ht1⟩
    rcases hHerm_unique Q2 hQ2_herm hQ2_eig with ⟨t2, ht2⟩
    refine ⟨(t1 : ℂ) + Complex.I * (t2 : ℂ), ?_⟩
    have hC_decomp : C = Q1 + Complex.I • Q2 := by
      dsimp only [Q1, Q2]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hC_decomp, ht1, ht2, smul_smul, ← add_smul]
  · intro X hX
    let Y : Matrix (Fin d) (Fin d) ℂ := R * X * R
    have hY_ne : Y ≠ 0 := by
      intro hY0
      apply hX
      calc X = (Rinv * R) * X * (R * Rinv) := by rw [hRinv_R, hR_Rinv, Matrix.one_mul, Matrix.mul_one]
        _ = Rinv * Y * Rinv := by dsimp only [Y]; simp [Matrix.mul_assoc]
        _ = 0 := by rw [hY0, Matrix.mul_zero, Matrix.zero_mul]
    have htr : (P * X * P * Xᴴ).trace = (Y * Yᴴ).trace := by
      have hYconj : Yᴴ = R * Xᴴ * R := conj_herm_sandwich_conj hR_herm
      calc (P * X * P * Xᴴ).trace
          = (R * (R * X * R * R * Xᴴ)).trace := by rw [← hRR]; simp [Matrix.mul_assoc]
        _ = ((R * X * R * R * Xᴴ) * R).trace := Matrix.trace_mul_comm _ _
        _ = (Y * Yᴴ).trace := by dsimp only [Y]; rw [hYconj]; simp [Matrix.mul_assoc]
    have hYY : (Y * Yᴴ).trace = ∑ i : Fin d, ∑ j : Fin d, (Complex.normSq (Y i j) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      exact Complex.mul_conj (Y i j)
    rw [htr, hYY]
    have hre : (∑ i : Fin d, ∑ j : Fin d, (Complex.normSq (Y i j) : ℂ)).re =
        ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (Y i j) := by
      simp [Complex.re_sum]
    have him : (∑ i : Fin d, ∑ j : Fin d, (Complex.normSq (Y i j) : ℂ)).im = 0 := by
      simp [Complex.im_sum]
    refine ⟨?_, him⟩
    rw [hre]
    have hex : ∃ i j : Fin d, Y i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hY_ne (Matrix.ext hall)
    rcases hex with ⟨i0, j0, hij0⟩
    exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _))
      ⟨i0, Finset.mem_univ i0,
        Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
          ⟨j0, Finset.mem_univ j0, Complex.normSq_pos.mpr hij0⟩⟩

end J1J2NeelLRO.Proofs.Section2BondRP
end
