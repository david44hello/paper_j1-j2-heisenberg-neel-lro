/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import J1J2NeelLRO.Defs.Core
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Section 3 Proofs: Spacetime Laplace Bond-RP Bootstrap and Bicubic Certification

Pure-Mathlib proofs of the six Section 3 engines: projected-time Laplace kernel,
unbuffered finite-torus lower bound, uniform first-moment and spectral Cauchy–Schwarz
estimates, hat-basis primal-dual PSD pairing, bicubic Bernstein constants and tensor
interpolation error, and the 12-term geometric-remainder inverse-stiffness identity. -/

@[expose] public section
noncomputable section

namespace J1J2NeelLRO.Proofs.Section3Bootstrap

open Matrix Finset MeasureTheory Filter Topology

private lemma spectral_moment_nonneg {α : Type*} (μ : DiscreteSpectralMeasure α) (n : ℤ) :
    0 ≤ μ.moment n := by
  refine Finset.sum_nonneg fun j hj => ?_
  exact mul_nonneg (μ.weight_nonneg j hj) (zpow_nonneg (le_of_lt (μ.omega_pos j hj)) n)

private lemma spectral_cs {α : Type*} (μ : DiscreteSpectralMeasure α) (p q r : ℤ)
    (h : p + q = 2 * r) :
    (μ.moment r) ^ 2 ≤ μ.moment p * μ.moment q := by
  let f : α → ℝ := fun j => Real.sqrt (μ.weight j * (μ.omega j) ^ p)
  let g : α → ℝ := fun j => Real.sqrt (μ.weight j * (μ.omega j) ^ q)
  have hfg : ∀ j ∈ μ.freqs, f j * g j = μ.weight j * (μ.omega j) ^ r := by
    intro j hj
    have hw : 0 ≤ μ.weight j := μ.weight_nonneg j hj
    have ho : 0 < μ.omega j := μ.omega_pos j hj
    have h1 : 0 ≤ μ.weight j * (μ.omega j) ^ p := mul_nonneg hw (zpow_nonneg ho.le p)
    dsimp only [f, g]
    rw [← Real.sqrt_mul h1]
    have harg : μ.weight j * (μ.omega j) ^ p * (μ.weight j * (μ.omega j) ^ q) =
        (μ.weight j * (μ.omega j) ^ r) ^ 2 := by
      have ho2 : (μ.omega j) ^ p * (μ.omega j) ^ q = ((μ.omega j) ^ r) ^ 2 := by
        rw [← zpow_add₀ ho.ne', h, two_mul, zpow_add₀ ho.ne', sq]
      calc
        μ.weight j * (μ.omega j) ^ p * (μ.weight j * (μ.omega j) ^ q)
            = (μ.weight j) ^ 2 * ((μ.omega j) ^ p * (μ.omega j) ^ q) := by ring
        _ = (μ.weight j) ^ 2 * ((μ.omega j) ^ r) ^ 2 := by rw [ho2]
        _ = (μ.weight j * (μ.omega j) ^ r) ^ 2 := by ring
    rw [harg, Real.sqrt_sq (mul_nonneg hw (zpow_nonneg ho.le r))]
  have hf2 : ∀ j ∈ μ.freqs, (f j) ^ 2 = μ.weight j * (μ.omega j) ^ p := by
    intro j hj
    exact Real.sq_sqrt (mul_nonneg (μ.weight_nonneg j hj) (zpow_nonneg (μ.omega_pos j hj).le p))
  have hg2 : ∀ j ∈ μ.freqs, (g j) ^ 2 = μ.weight j * (μ.omega j) ^ q := by
    intro j hj
    exact Real.sq_sqrt (mul_nonneg (μ.weight_nonneg j hj) (zpow_nonneg (μ.omega_pos j hj).le q))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq μ.freqs f g
  have hL : ∑ j ∈ μ.freqs, f j * g j = μ.moment r := Finset.sum_congr rfl hfg
  have hR1 : ∑ j ∈ μ.freqs, (f j) ^ 2 = μ.moment p := Finset.sum_congr rfl hf2
  have hR2 : ∑ j ∈ μ.freqs, (g j) ^ 2 = μ.moment q := Finset.sum_congr rfl hg2
  rw [hL, hR1, hR2] at hcs
  exact hcs

private lemma posSemidef_smul_real {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
    (c • M).PosSemidef := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
    have hsym := congrFun (congrFun hM.isHermitian i) j
    simp only [Matrix.conjTranspose_apply, star_trivial] at hsym
    rw [hsym]
  · intro x
    have hfactor :
        (x.sum fun i xi => x.sum fun j xj => star xi * (c • M) i j * xj) =
          c * (x.sum fun i xi => x.sum fun j xj => star xi * M i j * xj) := by
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun i _ => ?_
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun j _ => ?_
      simp only [Matrix.smul_apply, smul_eq_mul, star_trivial]
      ring
    rw [hfactor]
    exact mul_nonneg hc (hM.2 x)

private lemma posSemidef_finset_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (M : ι → Matrix (Fin d) (Fin d) ℝ) (hM : ∀ i ∈ s, (M i).PosSemidef) :
    (∑ i ∈ s, M i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (hM a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hM i (Finset.mem_insert_of_mem hi))

private lemma trace_mul_nonneg_of_posSemidef {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  let U : Matrix (Fin d) (Fin d) ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal hA.isHermitian.eigenvalues
  have h1 : A = U * D * star U := by
    have hspec := hA.isHermitian.spectral_theorem
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hspec
  have htr : (A * B).trace = (D * (star U * B * U)).trace := by
    calc
      (A * B).trace = (U * D * star U * B).trace := by rw [h1]
      _ = (U * (D * (star U * B))).trace := by simp only [Matrix.mul_assoc]
      _ = ((D * (star U * B)) * U).trace := Matrix.trace_mul_comm U (D * (star U * B))
      _ = (D * (star U * B * U)).trace := by simp only [Matrix.mul_assoc]
  rw [htr]
  have hdiag : (D * (star U * B * U)).trace =
      ∑ i : Fin d, hA.isHermitian.eigenvalues i * (star U * B * U) i i := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, Matrix.diagonal_apply]
  rw [hdiag]
  refine Finset.sum_nonneg fun i _ => ?_
  have heig : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
  have hBdiag : 0 ≤ (star U * B * U) i i := by
    have hU : (star U * B * U).PosSemidef := hB.conjTranspose_mul_mul_same U
    have hv := hU.2 (Finsupp.single i (1 : ℝ))
    simpa [Finsupp.sum_single_index] using hv
  exact mul_nonneg heig hBdiag

private lemma geom_remainder_aux (E0 c : ℝ) (hE0 : E0 ≠ 0) (hc : c ≠ 0) :
    ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (c - E0) ^ n / (2 * c ^ (n + 1))) +
        (c - E0) ^ N / (2 * c ^ N * E0) = 1 / (2 * E0) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep :
        (c - E0) ^ N / (2 * c ^ (N + 1)) + (c - E0) ^ (N + 1) / (2 * c ^ (N + 1) * E0) =
          (c - E0) ^ N / (2 * c ^ N * E0) := by
      have hcN : c ^ N ≠ 0 := pow_ne_zero N hc
      have hcN1 : c ^ (N + 1) ≠ 0 := pow_ne_zero (N + 1) hc
      field_simp [hE0, hc, hcN, hcN1]
      ring
    rw [hstep, ih]

private lemma integral_exp_neg_mul_Ioi (r : ℝ) (hr : 0 < r) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t)) = r⁻¹ := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(r⁻¹) * Real.exp (-r * t)) (Real.exp (-r * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -r * t) (-r) x := by
      simpa using (hasDerivAt_id x).const_mul (-r)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-r * t)) (Real.exp (-r * x) * (-r)) x :=
      h1.exp
    have h3 : HasDerivAt (fun t : ℝ => -(r⁻¹) * Real.exp (-r * t))
        (-(r⁻¹) * (Real.exp (-r * x) * (-r))) x := h2.const_mul (-(r⁻¹))
    have hval : -(r⁻¹) * (Real.exp (-r * x) * (-r)) = Real.exp (-r * x) := by
      field_simp [hr.ne']
    rwa [hval] at h3
  have htendTop : Tendsto (fun t : ℝ => -(r⁻¹) * Real.exp (-r * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ => -r * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have hexp : Tendsto (fun t : ℝ => Real.exp (-r * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa using hexp.const_mul (-(r⁻¹))
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.exp (-r * x) := fun x _ => (Real.exp_pos _).le
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htendTop
  simpa using hint

theorem laplace_projected_time_kernel_proof :
    (∀ a ω : ℝ, 0 < a → 0 < ω →
      (∫ t in Set.Ioi (0 : ℝ), a * Real.exp (-a * t) * Real.exp (-ω * t)) = a / (ω + a)) ∧
    (∀ a b ω : ℝ, 0 < a → 0 < b → 0 < ω →
      1 - a / (ω + a) - b / (ω + b) + (a * b / (a + b)) * (1 / (ω + a) + 1 / (ω + b)) =
        projectedTimeKernel a b ω ∧
      projectedTimeKernel a a ω = laplaceFactor a ω ∧
      0 < projectedTimeKernel a b ω ∧ projectedTimeKernel a b ω < 1) ∧
    (∀ (rates : Finset ℝ) (a : ℝ), a ∈ rates →
      ∀ ω : ℝ, (∀ r ∈ rates, 0 < r) → 0 < ω →
      laplaceFactor a ω * (ω * ∏ r ∈ rates, (ω + r)) =
        ω ^ 2 * ∏ r ∈ rates.erase a, (ω + r)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ω ha hω
    have hpos : 0 < ω + a := by linarith
    have hfun : (fun t : ℝ => a * Real.exp (-a * t) * Real.exp (-ω * t)) =
        fun t : ℝ => a * Real.exp (-(ω + a) * t) := by
      ext t
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hfun, integral_const_mul, integral_exp_neg_mul_Ioi (ω + a) hpos, div_eq_mul_inv]
  · intro a b ω ha hb hω
    have hwa : ω + a ≠ 0 := by linarith
    have hwb : ω + b ≠ 0 := by linarith
    have hab : a + b ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [projectedTimeKernel, laplaceFactor]
      field_simp [hwa, hwb, hab]
      ring
    · simp only [projectedTimeKernel, laplaceFactor]
      field_simp [hwa, ha.ne']
    · simp only [projectedTimeKernel, laplaceFactor]
      have hfa : 0 < ω / (ω + a) := div_pos hω (by linarith)
      have hfb : 0 < ω / (ω + b) := div_pos hω (by linarith)
      exact div_pos (add_pos (mul_pos ha hfa) (mul_pos hb hfb)) (by linarith)
    · simp only [projectedTimeKernel, laplaceFactor]
      have hfa : ω / (ω + a) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      have hfb : ω / (ω + b) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      rw [div_lt_one (by linarith)]
      nlinarith
  · intro rates a ha ω hrates hω
    have ha_pos : 0 < a := hrates a ha
    have hwa : ω + a ≠ 0 := by linarith
    have hprod : ∏ r ∈ rates, (ω + r) = (ω + a) * ∏ r ∈ rates.erase a, (ω + r) :=
      (Finset.mul_prod_erase rates (fun r => ω + r) ha).symm
    rw [hprod, laplaceFactor]
    field_simp [hwa]

theorem unbuffered_finite_torus_lower_bound_proof
    {Λ α : Type*} [Fintype Λ] [DecidableEq Λ]
    (k0 : Λ) (U : Finset Λ) (hk0 : k0 ∈ U)
    (μ : Λ → DiscreteSpectralMeasure α)
    (Eg : Λ → ℝ) (hEg : ∀ k ∈ Uᶜ, 0 < Eg k)
    (hIR : ∀ k ∈ Uᶜ, 2 * (μ k).moment (-1) ≤ 1 / Eg k)
    (qL : ℝ) (hm0 : (μ k0).moment 0 = (Fintype.card Λ : ℝ) * qL)
    (rates : Finset ℝ) (ψ0 : Λ → ℝ) (ψa : ℝ → Λ → ℝ)
    (w b2 b4 lam0 lam1 lam3 lam5 : Λ → ℝ)
    (hlam0 : ∀ k ∈ Uᶜ, 0 ≤ lam0 k)
    (hRP : 0 ≤ ((Fintype.card Λ : ℝ)⁻¹) *
      ∑ k : Λ, (μ k).eval (fun ω => ψ0 k + ∑ a ∈ rates, ψa a k * laplaceFactor a ω))
    (hOuter : ∀ k ∈ Uᶜ, ∀ ω : ℝ, 0 < ω →
      0 ≤ lam0 k / ω + lam1 k * ω + lam3 k * ω ^ 3 + lam5 k * ω ^ 5 +
          w k + b2 k * ω ^ 2 + b4 k * ω ^ 4 -
          (ψ0 k + ∑ a ∈ rates, ψa a k * laplaceFactor a ω)) :
    let N : ℝ := (Fintype.card Λ : ℝ)
    let outerTerm := N⁻¹ * ∑ k ∈ Uᶜ,
      (lam0 k / (2 * Eg k) + lam1 k * (μ k).moment 1 +
        lam3 k * (μ k).moment 3 + lam5 k * (μ k).moment 5)
    let wholeTerm := N⁻¹ * ∑ k : Λ,
      (w k * (μ k).moment 0 + b2 k * (μ k).moment 2 + b4 k * (μ k).moment 4)
    let CL := N⁻¹ * ∑ k ∈ U.erase k0, posPart (ψ0 k - w k) * (μ k).moment 0 +
      N⁻¹ * ∑ k ∈ U,
        (posPart (-b2 k) * (μ k).moment 2 + posPart (-b4 k) * (μ k).moment 4 +
          (μ k).eval (fun ω => ∑ a ∈ rates, ψa a k * laplaceFactor a ω))
    (-w k0 + ψ0 k0) * qL ≥ -outerTerm - wholeTerm - CL := by
  intro N outerTerm wholeTerm CL
  have hNpos : 0 < N := by
    have hcard : 0 < Fintype.card Λ := Fintype.card_pos_iff.mpr ⟨k0⟩
    exact Nat.cast_pos.mpr hcard
  have hNinv_nonneg : 0 ≤ N⁻¹ := inv_nonneg.mpr hNpos.le
  have hUc_le : ∀ k ∈ Uᶜ,
      (μ k).eval (fun ω => ψ0 k + ∑ a ∈ rates, ψa a k * laplaceFactor a ω) ≤
        (lam0 k / (2 * Eg k) + lam1 k * (μ k).moment 1 +
          lam3 k * (μ k).moment 3 + lam5 k * (μ k).moment 5) +
        (w k * (μ k).moment 0 + b2 k * (μ k).moment 2 + b4 k * (μ k).moment 4) := by
    intro k hk
    have hsum_nonneg :
        0 ≤ ∑ j ∈ (μ k).freqs, (μ k).weight j *
          (lam0 k / (μ k).omega j + lam1 k * (μ k).omega j + lam3 k * (μ k).omega j ^ 3 +
            lam5 k * (μ k).omega j ^ 5 + w k + b2 k * (μ k).omega j ^ 2 +
            b4 k * (μ k).omega j ^ 4 -
            (ψ0 k + ∑ a ∈ rates, ψa a k * laplaceFactor a ((μ k).omega j))) := by
      refine Finset.sum_nonneg fun j hj => ?_
      exact mul_nonneg ((μ k).weight_nonneg j hj) (hOuter k hk ((μ k).omega j) ((μ k).omega_pos j hj))
    have hexpand :
        ∑ j ∈ (μ k).freqs, (μ k).weight j *
          (lam0 k / (μ k).omega j + lam1 k * (μ k).omega j + lam3 k * (μ k).omega j ^ 3 +
            lam5 k * (μ k).omega j ^ 5 + w k + b2 k * (μ k).omega j ^ 2 +
            b4 k * (μ k).omega j ^ 4 -
            (ψ0 k + ∑ a ∈ rates, ψa a k * laplaceFactor a ((μ k).omega j))) =
        lam0 k * (μ k).moment (-1) + lam1 k * (μ k).moment 1 + lam3 k * (μ k).moment 3 +
          lam5 k * (μ k).moment 5 + w k * (μ k).moment 0 + b2 k * (μ k).moment 2 +
          b4 k * (μ k).moment 4 -
          (μ k).eval (fun ω => ψ0 k + ∑ a ∈ rates, ψa a k * laplaceFactor a ω) := by
      simp only [DiscreteSpectralMeasure.moment, DiscreteSpectralMeasure.eval,
        Finset.mul_sum, _root_.zpow_neg_one, zpow_zero, zpow_one]
      have hterm : ∀ j ∈ (μ k).freqs,
          (μ k).weight j *
            (lam0 k / (μ k).omega j + lam1 k * (μ k).omega j + lam3 k * (μ k).omega j ^ 3 +
              lam5 k * (μ k).omega j ^ 5 + w k + b2 k * (μ k).omega j ^ 2 +
              b4 k * (μ k).omega j ^ 4 -
              (ψ0 k + ∑ a ∈ rates, ψa a k * laplaceFactor a ((μ k).omega j))) =
          lam0 k * ((μ k).weight j * ((μ k).omega j)⁻¹) +
          lam1 k * ((μ k).weight j * (μ k).omega j) +
          lam3 k * ((μ k).weight j * (μ k).omega j ^ (3 : ℤ)) +
          lam5 k * ((μ k).weight j * (μ k).omega j ^ (5 : ℤ)) +
          w k * ((μ k).weight j * 1) +
          b2 k * ((μ k).weight j * (μ k).omega j ^ (2 : ℤ)) +
          b4 k * ((μ k).weight j * (μ k).omega j ^ (4 : ℤ)) -
          (μ k).weight j * (ψ0 k + ∑ a ∈ rates, ψa a k * laplaceFactor a ((μ k).omega j)) := by
        intro j _
        have hp2 : ((μ k).omega j) ^ (2 : ℤ) = ((μ k).omega j) ^ 2 := rfl
        have hp3 : ((μ k).omega j) ^ (3 : ℤ) = ((μ k).omega j) ^ 3 := rfl
        have hp4 : ((μ k).omega j) ^ (4 : ℤ) = ((μ k).omega j) ^ 4 := rfl
        have hp5 : ((μ k).omega j) ^ (5 : ℤ) = ((μ k).omega j) ^ 5 := rfl
        rw [hp2, hp3, hp4, hp5, div_eq_mul_inv]
        ring
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hlam0_bound : lam0 k * (μ k).moment (-1) ≤ lam0 k / (2 * Eg k) := by
      have hIRk := hIR k hk
      have hEgk := hEg k hk
      have hdiv : (μ k).moment (-1) ≤ 1 / (2 * Eg k) := by
        rw [le_div_iff₀ (by linarith)]
        have h1 : 2 * (μ k).moment (-1) * Eg k ≤ 1 := by
          have := (le_div_iff₀ hEgk).mp hIRk
          linarith
        linarith
      calc
        lam0 k * (μ k).moment (-1) ≤ lam0 k * (1 / (2 * Eg k)) :=
          mul_le_mul_of_nonneg_left hdiv (hlam0 k hk)
        _ = lam0 k / (2 * Eg k) := by ring
    linarith
  have hsplit_RP :
      ∑ k : Λ, (μ k).eval (fun ω => ψ0 k + ∑ a ∈ rates, ψa a k * laplaceFactor a ω) =
        (∑ k ∈ Uᶜ, (μ k).eval (fun ω => ψ0 k + ∑ a ∈ rates, ψa a k * laplaceFactor a ω)) +
        (∑ k ∈ U, (μ k).eval (fun ω => ψ0 k + ∑ a ∈ rates, ψa a k * laplaceFactor a ω)) := by
    rw [← Finset.sum_compl_add_sum U]
  have hUc_sum :
      ∑ k ∈ Uᶜ, (μ k).eval (fun ω => ψ0 k + ∑ a ∈ rates, ψa a k * laplaceFactor a ω) ≤
        (∑ k ∈ Uᶜ, (lam0 k / (2 * Eg k) + lam1 k * (μ k).moment 1 +
          lam3 k * (μ k).moment 3 + lam5 k * (μ k).moment 5)) +
        (∑ k ∈ Uᶜ, (w k * (μ k).moment 0 + b2 k * (μ k).moment 2 + b4 k * (μ k).moment 4)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hUc_le
  have hsplit_whole :
      ∑ k : Λ, (w k * (μ k).moment 0 + b2 k * (μ k).moment 2 + b4 k * (μ k).moment 4) =
        (∑ k ∈ Uᶜ, (w k * (μ k).moment 0 + b2 k * (μ k).moment 2 + b4 k * (μ k).moment 4)) +
        (∑ k ∈ U, (w k * (μ k).moment 0 + b2 k * (μ k).moment 2 + b4 k * (μ k).moment 4)) := by
    rw [← Finset.sum_compl_add_sum U]
  have hU_eval : ∀ k ∈ U,
      (μ k).eval (fun ω => ψ0 k + ∑ a ∈ rates, ψa a k * laplaceFactor a ω) =
        ψ0 k * (μ k).moment 0 +
        (μ k).eval (fun ω => ∑ a ∈ rates, ψa a k * laplaceFactor a ω) := by
    intro k _
    simp only [DiscreteSpectralMeasure.eval, DiscreteSpectralMeasure.moment, zpow_zero, mul_one,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  have hU_bound :
      (∑ k ∈ U, (μ k).eval (fun ω => ψ0 k + ∑ a ∈ rates, ψa a k * laplaceFactor a ω)) -
        (∑ k ∈ U, (w k * (μ k).moment 0 + b2 k * (μ k).moment 2 + b4 k * (μ k).moment 4)) ≤
      (-w k0 + ψ0 k0) * (μ k0).moment 0 +
        (∑ k ∈ U.erase k0, posPart (ψ0 k - w k) * (μ k).moment 0) +
        (∑ k ∈ U, (posPart (-b2 k) * (μ k).moment 2 + posPart (-b4 k) * (μ k).moment 4 +
          (μ k).eval (fun ω => ∑ a ∈ rates, ψa a k * laplaceFactor a ω))) := by
    rw [Finset.sum_congr rfl hU_eval, ← Finset.sum_sub_distrib]
    have hrearr :
        ∑ k ∈ U,
          (ψ0 k * (μ k).moment 0 +
            (μ k).eval (fun ω => ∑ a ∈ rates, ψa a k * laplaceFactor a ω) -
            (w k * (μ k).moment 0 + b2 k * (μ k).moment 2 + b4 k * (μ k).moment 4)) =
        (∑ k ∈ U, (ψ0 k - w k) * (μ k).moment 0) +
        (∑ k ∈ U, ((-b2 k) * (μ k).moment 2 + (-b4 k) * (μ k).moment 4 +
          (μ k).eval (fun ω => ∑ a ∈ rates, ψa a k * laplaceFactor a ω))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrearr, ← Finset.add_sum_erase U (fun k => (ψ0 k - w k) * (μ k).moment 0) hk0]
    have h1 : ∑ k ∈ U.erase k0, (ψ0 k - w k) * (μ k).moment 0 ≤
        ∑ k ∈ U.erase k0, posPart (ψ0 k - w k) * (μ k).moment 0 := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (spectral_moment_nonneg (μ k) 0)
    have h2 : ∑ k ∈ U, ((-b2 k) * (μ k).moment 2 + (-b4 k) * (μ k).moment 4 +
          (μ k).eval (fun ω => ∑ a ∈ rates, ψa a k * laplaceFactor a ω)) ≤
        ∑ k ∈ U, (posPart (-b2 k) * (μ k).moment 2 + posPart (-b4 k) * (μ k).moment 4 +
          (μ k).eval (fun ω => ∑ a ∈ rates, ψa a k * laplaceFactor a ω)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hb2 := mul_le_mul_of_nonneg_right (le_max_left (-b2 k) 0) (spectral_moment_nonneg (μ k) 2)
      have hb4 := mul_le_mul_of_nonneg_right (le_max_left (-b4 k) 0) (spectral_moment_nonneg (μ k) 4)
      dsimp only [posPart]
      linarith
    have h0eq : (ψ0 k0 - w k0) * (μ k0).moment 0 = (-w k0 + ψ0 k0) * (μ k0).moment 0 := by ring
    linarith
  have hsum_nonneg :
      0 ≤ ∑ k : Λ, (μ k).eval (fun ω => ψ0 k + ∑ a ∈ rates, ψa a k * laplaceFactor a ω) := by
    have hNinv_pos : 0 < N⁻¹ := inv_pos.mpr hNpos
    nlinarith [hRP]
  have htotal :
      0 ≤ (∑ k ∈ Uᶜ, (lam0 k / (2 * Eg k) + lam1 k * (μ k).moment 1 +
            lam3 k * (μ k).moment 3 + lam5 k * (μ k).moment 5)) +
          (∑ k : Λ, (w k * (μ k).moment 0 + b2 k * (μ k).moment 2 + b4 k * (μ k).moment 4)) +
          (-w k0 + ψ0 k0) * (μ k0).moment 0 +
          (∑ k ∈ U.erase k0, posPart (ψ0 k - w k) * (μ k).moment 0) +
          (∑ k ∈ U, (posPart (-b2 k) * (μ k).moment 2 + posPart (-b4 k) * (μ k).moment 4 +
            (μ k).eval (fun ω => ∑ a ∈ rates, ψa a k * laplaceFactor a ω))) := by
    linarith [hsum_nonneg, hsplit_RP, hUc_sum, hsplit_whole, hU_bound]
  have hmul := mul_nonneg hNinv_nonneg htotal
  have hcancel : N⁻¹ * ((-w k0 + ψ0 k0) * (μ k0).moment 0) = (-w k0 + ψ0 k0) * qL := by
    rw [hm0]
    have hNne : (Fintype.card Λ : ℝ) ≠ 0 := hNpos.ne'
    dsimp only [N]
    calc
      (Fintype.card Λ : ℝ)⁻¹ * ((-w k0 + ψ0 k0) * ((Fintype.card Λ : ℝ) * qL))
          = ((Fintype.card Λ : ℝ)⁻¹ * (Fintype.card Λ : ℝ)) * ((-w k0 + ψ0 k0) * qL) := by ring
      _ = (-w k0 + ψ0 k0) * qL := by rw [inv_mul_cancel₀ hNne, one_mul]
  dsimp only [outerTerm, wholeTerm, CL]
  linarith [hmul, hcancel]

theorem uniform_first_moment_and_spectral_cs_proof :
    (∀ g u v c1 c2 : ℝ,
      0 ≤ g → g ≤ 1 / 2 → -1 ≤ u → u ≤ 1 → -1 ≤ v → v ≤ 1 →
      -(3 / 2 : ℝ) ≤ 12 * c1 → -(3 / 2 : ℝ) ≤ 12 * c2 →
      -2 * c1 * (2 + u + v) - 4 * g * c2 * (1 - u * v) ≤ (3 + u + v - u * v) / 4 ∧
      (3 + u + v - u * v) / 4 ≤ 1) ∧
    (∀ {α : Type*} (μ : DiscreteSpectralMeasure α),
      (μ.moment 2) ^ 2 ≤ μ.moment 1 * μ.moment 3 ∧
      (μ.moment 4) ^ 2 ≤ μ.moment 3 * μ.moment 5 ∧
      (μ.moment 0) ^ 2 ≤ μ.moment (-1) * μ.moment 1) ∧
    (∀ {α : Type*} (μ : DiscreteSpectralMeasure α) (b h r Eg : ℝ),
      0 ≤ b → b < 1 / 2 → 0 < h → h < 1 → 0 < r →
      (1 - 2 * b) * (1 - h ^ 2) * r ^ 2 ≤ Eg →
      2 * μ.moment (-1) ≤ 1 / Eg → μ.moment 1 ≤ 1 →
      μ.moment 0 ≤ (Real.sqrt (2 * (1 - 2 * b) * (1 - h ^ 2)))⁻¹ * r⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g u v c1 c2 hg0 hg1 hu0 hu1 hv0 hv1 hc1 hc2
    have h2uv : 0 ≤ 2 + u + v := by linarith
    have huv : 0 ≤ 1 - u * v := by nlinarith
    have h1 : -2 * c1 * (2 + u + v) ≤ (2 + u + v) / 4 := by nlinarith
    have h2 : -4 * g * c2 * (1 - u * v) ≤ (1 - u * v) / 4 := by
      have h2a : -4 * c2 ≤ 1 / 2 := by linarith
      have h2b : 0 ≤ g * (1 - u * v) := mul_nonneg hg0 huv
      have h2c : (-4 * c2) * (g * (1 - u * v)) ≤ (1 / 2) * (g * (1 - u * v)) :=
        mul_le_mul_of_nonneg_right h2a h2b
      have h2d : (1 / 2) * (g * (1 - u * v)) ≤ (1 / 2) * ((1 / 2) * (1 - u * v)) := by nlinarith
      linarith
    constructor
    · linarith
    · nlinarith
  · intro α μ
    exact ⟨spectral_cs μ 1 3 2 (by norm_num),
      spectral_cs μ 3 5 4 (by norm_num),
      spectral_cs μ (-1) 1 0 (by norm_num)⟩
  · intro α μ b h r Eg hb0 hb1 hh0 hh1 hr hEg hIR hm1
    have h12b : 0 < 1 - 2 * b := by linarith
    have h1h2 : 0 < 1 - h ^ 2 := by nlinarith
    have hden_pos : 0 < 2 * (1 - 2 * b) * (1 - h ^ 2) := by positivity
    have hEg_pos : 0 < Eg := lt_of_lt_of_le (by positivity) hEg
    have hm0_nonneg : 0 ≤ μ.moment 0 := spectral_moment_nonneg μ 0
    have hmneg1_nonneg : 0 ≤ μ.moment (-1) := spectral_moment_nonneg μ (-1)
    have hcs : (μ.moment 0) ^ 2 ≤ μ.moment (-1) * μ.moment 1 :=
      spectral_cs μ (-1) 1 0 (by norm_num)
    have hmneg1_le : μ.moment (-1) ≤ (2 * (1 - 2 * b) * (1 - h ^ 2) * r ^ 2)⁻¹ := by
      have h1 : μ.moment (-1) ≤ 1 / (2 * Eg) := by
        rw [le_div_iff₀ (by linarith)]
        have := (le_div_iff₀ hEg_pos).mp hIR
        linarith
      have h2 : 1 / (2 * Eg) ≤ 1 / (2 * (1 - 2 * b) * (1 - h ^ 2) * r ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      simpa [one_div] using le_trans h1 h2
    have hsq : (μ.moment 0) ^ 2 ≤
        ((Real.sqrt (2 * (1 - 2 * b) * (1 - h ^ 2)))⁻¹ * r⁻¹) ^ 2 := by
      have hrhs :
          ((Real.sqrt (2 * (1 - 2 * b) * (1 - h ^ 2)))⁻¹ * r⁻¹) ^ 2 =
            (2 * (1 - 2 * b) * (1 - h ^ 2) * r ^ 2)⁻¹ := by
        rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt hden_pos.le, ← mul_inv]
      rw [hrhs]
      calc
        (μ.moment 0) ^ 2 ≤ μ.moment (-1) * μ.moment 1 := hcs
        _ ≤ μ.moment (-1) * 1 := mul_le_mul_of_nonneg_left hm1 hmneg1_nonneg
        _ = μ.moment (-1) := mul_one _
        _ ≤ (2 * (1 - 2 * b) * (1 - h ^ 2) * r ^ 2)⁻¹ := hmneg1_le
    have hrhs_nonneg : 0 ≤ (Real.sqrt (2 * (1 - 2 * b) * (1 - h ^ 2)))⁻¹ * r⁻¹ := by positivity
    nlinarith [sq_nonneg (μ.moment 0 - (Real.sqrt (2 * (1 - 2 * b) * (1 - h ^ 2)))⁻¹ * r⁻¹)]

theorem hat_basis_primal_dual_psd_proof
    {K Nquad d : ℕ}
    (φ : Fin K → ℝ → ℝ) (hφ_nonneg : ∀ j θ, 0 ≤ φ j θ) (hφ_cont : ∀ j, Continuous (φ j))
    (R : Fin K → Matrix (Fin d) (Fin d) ℝ) (hR_psd : ∀ j, (R j).PosSemidef)
    (p : Fin Nquad → ℝ) (hp_nonneg : ∀ q, 0 ≤ p q)
    (θq : Fin Nquad → ℝ)
    (H : Fin Nquad → Matrix (Fin d) (Fin d) ℝ) (hH_psd : ∀ q, (H q).PosSemidef) :
    let Rprof : ℝ → Matrix (Fin d) (Fin d) ℝ := fun θ => ∑ j : Fin K, φ j θ • R j
    let Hhat : Fin K → Matrix (Fin d) (Fin d) ℝ :=
      fun j => ∑ q : Fin Nquad, (p q * φ j (θq q)) • H q
    Continuous Rprof ∧
    (∀ θ : ℝ, (Rprof θ).PosSemidef) ∧
    (∀ j : Fin K, (Hhat j).PosSemidef) ∧
    (∑ j : Fin K, (R j * Hhat j).trace = ∑ q : Fin Nquad, p q * (Rprof (θq q) * H q).trace) ∧
    0 ≤ ∑ j : Fin K, (R j * Hhat j).trace := by
  intro Rprof Hhat
  have hHhat_psd : ∀ j : Fin K, (Hhat j).PosSemidef := by
    intro j
    refine posSemidef_finset_sum Finset.univ _ fun q _ => ?_
    exact posSemidef_smul_real (mul_nonneg (hp_nonneg q) (hφ_nonneg j (θq q))) (hH_psd q)
  refine ⟨?_, ?_, hHhat_psd, ?_, ?_⟩
  · refine continuous_finsetSum Finset.univ fun j _ => ?_
    exact (hφ_cont j).smul continuous_const
  · intro θ
    refine posSemidef_finset_sum Finset.univ _ fun j _ => ?_
    exact posSemidef_smul_real (hφ_nonneg j θ) (hR_psd j)
  · simp only [Hhat, Rprof, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => by ring
  · refine Finset.sum_nonneg fun j _ => ?_
    exact trace_mul_nonneg_of_posSemidef (hR_psd j) (hHhat_psd j)

theorem bicubic_bernstein_constants_and_tensor_error_proof :
    (∀ (y : Fin 4 → ℝ) (s : ℝ),
      ∑ j : Fin 4, y j * cubicLagrange j s =
        ∑ i : Fin 4, (bernsteinTransformMatrix *ᵥ y) i * cubicBernstein i s) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      |t * (t - 1 / 4) * (t - 3 / 4) * (t - 1)| / 24 ≤ 1 / 1536) ∧
    (|(1 / 2 : ℝ) * (1 / 2 - 1 / 4) * (1 / 2 - 3 / 4) * (1 / 2 - 1)| / 24 = 1 / 1536) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ i : Fin 4, |cubicLagrange i t| ≤ 5 / 3) ∧
    (∑ i : Fin 4, |cubicLagrange i (1 / 2)| = 5 / 3) ∧
    (∀ (F : ℝ → ℝ → ℝ) (eu ev : ℝ), 0 ≤ eu → 0 ≤ ev →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        |cubicInterp1D (fun x => F x v) u - F u v| ≤ eu) →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        |cubicInterp1D (fun y => F u y) v - F u v| ≤ ev) →
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        |bicubicInterp2D F u v - F u v| ≤ min (eu + (5 / 3) * ev) ((5 / 3) * eu + ev)) ∧
    (∀ (c : Fin 4 → Fin 4 → ℝ), (∀ i j, 0 ≤ c i j) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, c i j * cubicBernstein i s * cubicBernstein j t) := by
  have hLeb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ i : Fin 4, |cubicLagrange i t| ≤ 5 / 3 := by
    intro t ⟨ht0, ht1⟩
    rw [Fin.sum_univ_four]
    simp only [cubicLagrange]
    rcases le_total t (1 / 4) with h1 | h1
    · have ha1 : 0 ≤ 1 / 4 - t := by linarith
      have ha2 : 0 ≤ 3 / 4 - t := by linarith
      have ha3 : 0 ≤ 1 - t := by linarith
      have h0 : 0 ≤ -(16 / 3 : ℝ) * (t - 1 / 4) * (t - 3 / 4) * (t - 1) := by
        have : -(16 / 3 : ℝ) * (t - 1 / 4) * (t - 3 / 4) * (t - 1) =
            (16 / 3 : ℝ) * (1 / 4 - t) * (3 / 4 - t) * (1 - t) := by ring
        rw [this]; positivity
      have h1' : 0 ≤ (32 / 3 : ℝ) * t * (t - 3 / 4) * (t - 1) := by
        have : (32 / 3 : ℝ) * t * (t - 3 / 4) * (t - 1) =
            (32 / 3 : ℝ) * t * (3 / 4 - t) * (1 - t) := by ring
        rw [this]; positivity
      have h2' : -(32 / 3 : ℝ) * t * (t - 1 / 4) * (t - 1) ≤ 0 := by
        have : -(32 / 3 : ℝ) * t * (t - 1 / 4) * (t - 1) =
            -((32 / 3 : ℝ) * t * (1 / 4 - t) * (1 - t)) := by ring
        rw [this]; linarith [show 0 ≤ (32 / 3 : ℝ) * t * (1 / 4 - t) * (1 - t) by positivity]
      have h3' : 0 ≤ (16 / 3 : ℝ) * t * (t - 1 / 4) * (t - 3 / 4) := by
        have : (16 / 3 : ℝ) * t * (t - 1 / 4) * (t - 3 / 4) =
            (16 / 3 : ℝ) * t * (1 / 4 - t) * (3 / 4 - t) := by ring
        rw [this]; positivity
      rw [abs_of_nonneg h0, abs_of_nonneg h1', abs_of_nonpos h2', abs_of_nonneg h3']
      have hquad : t * (1 / 4 - t) ≤ 1 / 64 := by nlinarith [sq_nonneg (t - 1 / 8)]
      have hprod : t * (1 / 4 - t) * (1 - t) ≤ 1 / 64 := by nlinarith [mul_nonneg ht0 ha1]
      nlinarith
    · rcases le_total t (3 / 4) with h2 | h2
      · have hb1 : 0 ≤ t - 1 / 4 := by linarith
        have hb2 : 0 ≤ 3 / 4 - t := by linarith
        have hb3 : 0 ≤ 1 - t := by linarith
        have h0 : -(16 / 3 : ℝ) * (t - 1 / 4) * (t - 3 / 4) * (t - 1) ≤ 0 := by
          have : -(16 / 3 : ℝ) * (t - 1 / 4) * (t - 3 / 4) * (t - 1) =
              -((16 / 3 : ℝ) * (t - 1 / 4) * (3 / 4 - t) * (1 - t)) := by ring
          rw [this]; linarith [show 0 ≤ (16 / 3 : ℝ) * (t - 1 / 4) * (3 / 4 - t) * (1 - t) by positivity]
        have h1' : 0 ≤ (32 / 3 : ℝ) * t * (t - 3 / 4) * (t - 1) := by
          have : (32 / 3 : ℝ) * t * (t - 3 / 4) * (t - 1) =
              (32 / 3 : ℝ) * t * (3 / 4 - t) * (1 - t) := by ring
          rw [this]; positivity
        have h2' : 0 ≤ -(32 / 3 : ℝ) * t * (t - 1 / 4) * (t - 1) := by
          have : -(32 / 3 : ℝ) * t * (t - 1 / 4) * (t - 1) =
              (32 / 3 : ℝ) * t * (t - 1 / 4) * (1 - t) := by ring
          rw [this]; positivity
        have h3' : (16 / 3 : ℝ) * t * (t - 1 / 4) * (t - 3 / 4) ≤ 0 := by
          have : (16 / 3 : ℝ) * t * (t - 1 / 4) * (t - 3 / 4) =
              -((16 / 3 : ℝ) * t * (t - 1 / 4) * (3 / 4 - t)) := by ring
          rw [this]; linarith [show 0 ≤ (16 / 3 : ℝ) * t * (t - 1 / 4) * (3 / 4 - t) by positivity]
        rw [abs_of_nonpos h0, abs_of_nonneg h1', abs_of_nonneg h2', abs_of_nonpos h3']
        nlinarith [sq_nonneg (t - 1 / 2)]
      · have hc1 : 0 ≤ t - 1 / 4 := by linarith
        have hc2 : 0 ≤ t - 3 / 4 := by linarith
        have hc3 : 0 ≤ 1 - t := by linarith
        have h0 : 0 ≤ -(16 / 3 : ℝ) * (t - 1 / 4) * (t - 3 / 4) * (t - 1) := by
          have : -(16 / 3 : ℝ) * (t - 1 / 4) * (t - 3 / 4) * (t - 1) =
              (16 / 3 : ℝ) * (t - 1 / 4) * (t - 3 / 4) * (1 - t) := by ring
          rw [this]; positivity
        have h1' : (32 / 3 : ℝ) * t * (t - 3 / 4) * (t - 1) ≤ 0 := by
          have : (32 / 3 : ℝ) * t * (t - 3 / 4) * (t - 1) =
              -((32 / 3 : ℝ) * t * (t - 3 / 4) * (1 - t)) := by ring
          rw [this]; linarith [show 0 ≤ (32 / 3 : ℝ) * t * (t - 3 / 4) * (1 - t) by positivity]
        have h2' : 0 ≤ -(32 / 3 : ℝ) * t * (t - 1 / 4) * (t - 1) := by
          have : -(32 / 3 : ℝ) * t * (t - 1 / 4) * (t - 1) =
              (32 / 3 : ℝ) * t * (t - 1 / 4) * (1 - t) := by ring
          rw [this]; positivity
        have h3' : 0 ≤ (16 / 3 : ℝ) * t * (t - 1 / 4) * (t - 3 / 4) := by positivity
        rw [abs_of_nonneg h0, abs_of_nonpos h1', abs_of_nonneg h2', abs_of_nonneg h3']
        have hquad : (1 - t) * (t - 3 / 4) ≤ 1 / 64 := by nlinarith [sq_nonneg (t - 7 / 8)]
        have hprod : t * (t - 3 / 4) * (1 - t) ≤ 1 / 64 := by
          nlinarith [mul_nonneg hc3 hc2]
        nlinarith
  refine ⟨?_, ?_, ?_, hLeb, ?_, ?_, ?_⟩
  · intro y s
    have hmul : ∀ i : Fin 4, (bernsteinTransformMatrix *ᵥ y) i =
        match i with
        | 0 => y 0
        | 1 => (-10 * y 0 + 24 * y 1 - 8 * y 2 + 3 * y 3) / 9
        | 2 => (3 * y 0 - 8 * y 1 + 24 * y 2 - 10 * y 3) / 9
        | 3 => y 3 := by
      intro i
      fin_cases i <;>
        simp [bernsteinTransformMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [hmul, cubicLagrange, cubicBernstein]
    ring
  · intro t ⟨ht0, ht1⟩
    set v : ℝ := (t - 1 / 2) ^ 2
    have hv0 : 0 ≤ v := sq_nonneg _
    have hv1 : v ≤ 1 / 4 := by dsimp only [v]; nlinarith
    have hpoly : t * (t - 1 / 4) * (t - 3 / 4) * (t - 1) = (v - 1 / 4) * (v - 1 / 16) := by
      dsimp only [v]; ring
    rw [hpoly]
    have hle : (v - 1 / 4) * (v - 1 / 16) ≤ 1 / 64 := by nlinarith
    have hge : -(1 / 64 : ℝ) ≤ (v - 1 / 4) * (v - 1 / 16) := by
      nlinarith [sq_nonneg (v - 5 / 32)]
    have habs : |(v - 1 / 4) * (v - 1 / 16)| ≤ 1 / 64 := abs_le.mpr ⟨hge, hle⟩
    linarith
  · norm_num
  · rw [Fin.sum_univ_four]
    simp only [cubicLagrange]
    norm_num
  · intro F eu ev heu hev hU hV u hu v hv
    have hnode : ∀ i : Fin 4, lagrangeNode i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i; fin_cases i <;> simp [lagrangeNode] <;> norm_num
    have h1 : |bicubicInterp2D F u v - F u v| ≤ eu + (5 / 3) * ev := by
      have hdecomp :
          bicubicInterp2D F u v - F u v =
            (∑ i : Fin 4,
              (cubicInterp1D (fun y => F (lagrangeNode i) y) v - F (lagrangeNode i) v) *
                cubicLagrange i u) +
            (cubicInterp1D (fun x => F x v) u - F u v) := by
        simp only [bicubicInterp2D, cubicInterp1D, sub_mul, Finset.sum_sub_distrib,
          Finset.sum_mul]
        have hswap :
            ∑ x : Fin 4, ∑ y : Fin 4, F (lagrangeNode x) (lagrangeNode y) * cubicLagrange y v *
              cubicLagrange x u =
            ∑ x : Fin 4, ∑ y : Fin 4, F (lagrangeNode x) (lagrangeNode y) * cubicLagrange x u *
              cubicLagrange y v :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        rw [hswap]
        ring
      rw [hdecomp]
      calc
        |(∑ i : Fin 4,
            (cubicInterp1D (fun y => F (lagrangeNode i) y) v - F (lagrangeNode i) v) *
              cubicLagrange i u) +
          (cubicInterp1D (fun x => F x v) u - F u v)|
            ≤ |∑ i : Fin 4,
                (cubicInterp1D (fun y => F (lagrangeNode i) y) v - F (lagrangeNode i) v) *
                  cubicLagrange i u| +
              |cubicInterp1D (fun x => F x v) u - F u v| := abs_add_le _ _
        _ ≤ (∑ i : Fin 4,
              |(cubicInterp1D (fun y => F (lagrangeNode i) y) v - F (lagrangeNode i) v) *
                cubicLagrange i u|) + eu := by
          gcongr
          · exact Finset.abs_sum_le_sum_abs _ _
          · exact hU u hu v hv
        _ ≤ (∑ i : Fin 4, ev * |cubicLagrange i u|) + eu := by
          gcongr with i
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hV (lagrangeNode i) (hnode i) v hv) (abs_nonneg _)
        _ = ev * (∑ i : Fin 4, |cubicLagrange i u|) + eu := by rw [← Finset.mul_sum]
        _ ≤ ev * (5 / 3) + eu := by gcongr; exact hLeb u hu
        _ = eu + (5 / 3) * ev := by ring
    have h2 : |bicubicInterp2D F u v - F u v| ≤ (5 / 3) * eu + ev := by
      have hdecomp :
          bicubicInterp2D F u v - F u v =
            (∑ j : Fin 4,
              (cubicInterp1D (fun x => F x (lagrangeNode j)) u - F u (lagrangeNode j)) *
                cubicLagrange j v) +
            (cubicInterp1D (fun y => F u y) v - F u v) := by
        simp only [bicubicInterp2D, cubicInterp1D, sub_mul, Finset.sum_sub_distrib,
          Finset.sum_mul]
        have hswap :
            ∑ j : Fin 4, ∑ i : Fin 4, F (lagrangeNode i) (lagrangeNode j) * cubicLagrange i u *
              cubicLagrange j v =
            ∑ i : Fin 4, ∑ j : Fin 4, F (lagrangeNode i) (lagrangeNode j) * cubicLagrange i u *
              cubicLagrange j v := Finset.sum_comm
        rw [hswap]
        ring
      rw [hdecomp]
      calc
        |(∑ j : Fin 4,
            (cubicInterp1D (fun x => F x (lagrangeNode j)) u - F u (lagrangeNode j)) *
              cubicLagrange j v) +
          (cubicInterp1D (fun y => F u y) v - F u v)|
            ≤ |∑ j : Fin 4,
                (cubicInterp1D (fun x => F x (lagrangeNode j)) u - F u (lagrangeNode j)) *
                  cubicLagrange j v| +
              |cubicInterp1D (fun y => F u y) v - F u v| := abs_add_le _ _
        _ ≤ (∑ j : Fin 4,
              |(cubicInterp1D (fun x => F x (lagrangeNode j)) u - F u (lagrangeNode j)) *
                cubicLagrange j v|) + ev := by
          gcongr
          · exact Finset.abs_sum_le_sum_abs _ _
          · exact hV u hu v hv
        _ ≤ (∑ j : Fin 4, eu * |cubicLagrange j v|) + ev := by
          gcongr with j
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hU u hu (lagrangeNode j) (hnode j)) (abs_nonneg _)
        _ = eu * (∑ j : Fin 4, |cubicLagrange j v|) + ev := by rw [← Finset.mul_sum]
        _ ≤ eu * (5 / 3) + ev := by gcongr; exact hLeb v hv
        _ = (5 / 3) * eu + ev := by ring
    exact le_min h1 h2
  · intro c hc s ⟨hs0, hs1⟩ t ⟨ht0, ht1⟩
    have hB : ∀ (i : Fin 4) (x : ℝ), 0 ≤ x → x ≤ 1 → 0 ≤ cubicBernstein i x := by
      intro i x hx0 hx1
      fin_cases i <;> simp only [cubicBernstein] <;> positivity
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (mul_nonneg (hc i j) (hB i s hs0 hs1)) (hB j t ht0 ht1)

theorem geometric_remainder_inverse_stiffness_proof :
    (∀ E0 c : ℝ, 0 < E0 → 0 < c →
      1 / (2 * E0) =
        (∑ n ∈ Finset.range 12, (c - E0) ^ n / (2 * c ^ (n + 1))) +
          (c - E0) ^ 12 / (2 * c ^ 12 * E0)) ∧
    (∀ a b E0 : ℝ, 0 < a → a ≤ E0 → E0 ≤ b → b < 2 * a →
      let c := (a + b) / 2
      |c - E0| / c < 1 / 3 ∧
      0 ≤ (c - E0) ^ 12 / (2 * c ^ 12 * E0) ∧
      (c - E0) ^ 12 / (2 * c ^ 12 * E0) ≤ (1 / 3 : ℝ) ^ 12 / (2 * a)) := by
  refine ⟨?_, ?_⟩
  · intro E0 c hE0 hc
    exact (geom_remainder_aux E0 c hE0.ne' hc.ne' 12).symm
  · intro a b E0 ha haE hEb hba c
    have hc_pos : 0 < c := by dsimp only [c]; linarith
    have hE0_pos : 0 < E0 := lt_of_lt_of_le ha haE
    have hratio : |c - E0| / c < 1 / 3 := by
      rw [div_lt_div_iff₀ hc_pos (by norm_num : (0 : ℝ) < 3)]
      have habs : |c - E0| ≤ (b - a) / 2 := abs_le.mpr ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩
      dsimp only [c] at habs ⊢
      linarith
    have hpow_eq : (c - E0) ^ 12 = |c - E0| ^ 12 := by
      have h2 : (c - E0) ^ 2 = |c - E0| ^ 2 := (sq_abs (c - E0)).symm
      calc
        (c - E0) ^ 12 = ((c - E0) ^ 2) ^ 6 := by ring
        _ = (|c - E0| ^ 2) ^ 6 := by rw [h2]
        _ = |c - E0| ^ 12 := by ring
    refine ⟨hratio, ?_, ?_⟩
    · rw [hpow_eq]
      positivity
    · rw [hpow_eq]
      have hpow_le : (|c - E0| / c) ^ 12 ≤ (1 / 3 : ℝ) ^ 12 :=
        pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hc_pos.le) hratio.le 12
      calc
        |c - E0| ^ 12 / (2 * c ^ 12 * E0)
            = (|c - E0| / c) ^ 12 / (2 * E0) := by
              have hdiv : (|c - E0| / c) ^ 12 = |c - E0| ^ 12 / c ^ 12 := div_pow _ _ _
              rw [hdiv, div_div]
              congr 1
              ring
        _ ≤ (1 / 3 : ℝ) ^ 12 / (2 * E0) :=
          div_le_div_of_nonneg_right hpow_le (by positivity)
        _ ≤ (1 / 3 : ℝ) ^ 12 / (2 * a) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

end J1J2NeelLRO.Proofs.Section3Bootstrap
end
