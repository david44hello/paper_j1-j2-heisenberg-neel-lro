-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Signs.Frame
public import J1J2NeelLRO.Strip.Exchange

/-!
# From a norm bound to an inequality of expectations
-/

public section

open Matrix Finset Complex
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace J1J2NeelLRO

/-- **Logarithm of a norm bound.** Let `e^K ≤ F` for Hermitian `K`, and `‖F e^S‖ ≤ C`. Then `K + S ≤ log C`. The matrix `e^(S/2) F e^(S/2)` has the same eigenvalues as `F e^S`, so
it is at most `C`; then `e^(S/2) e^K e^(S/2) ≤ C`, so `e^K ≤ C e^(-S)`, and the logarithm is operator monotone. -/
theorem add_le_log_of_norm_le {n : Type*} [Fintype n] [DecidableEq n] {K F S : Matrix n n ℂ} (hK : K.IsHermitian) (hS : S.IsHermitian) (hF : F.IsHermitian)
    (hKF : (F - NormedSpace.exp K).PosSemidef) {C : ℝ} (hC : 0 < C) (h : ‖F * NormedSpace.exp S‖ ≤ C) :
    ((Real.log C : ℂ) • 1 - (K + S)).PosSemidef := by
  -- the square root of `e^S`
  set T : Matrix n n ℂ := (1 / 2 : ℂ) • S with hT
  have hTS : T + T = S := by rw [hT, ← add_smul]; norm_num
  have hTh : T.IsHermitian := by
    rw [hT, Matrix.IsHermitian, Matrix.conjTranspose_smul, hS.eq]
    congr 1
    simp
  set E : Matrix n n ℂ := NormedSpace.exp T with hE
  set E' : Matrix n n ℂ := NormedSpace.exp (-T) with hE'
  have hEE : E * E = NormedSpace.exp S := by
    rw [hE, ← Matrix.exp_add_of_commute _ _ (Commute.refl T), hTS]
  have hEE' : E * E' = 1 := by
    rw [hE, hE', ← Matrix.exp_add_of_commute _ _ ((Commute.refl T).neg_right), add_neg_cancel, NormedSpace.exp_zero]
  have hE'E : E' * E = 1 := by
    rw [hE, hE', ← Matrix.exp_add_of_commute _ _ ((Commute.refl T).neg_left), neg_add_cancel, NormedSpace.exp_zero]
  have hEh : E.IsHermitian := hTh.exp
  have hE'h : E'.IsHermitian := hTh.neg.exp
  -- the matrix `e^(S/2) F e^(S/2)` is at most `C`
  have hG : (E * F * E).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hEh.eq, hF.eq, Matrix.mul_assoc]
  have hnorm : ‖E * F * E‖ ≤ C := by
    have hs : spectrum ℂ (E * F * E) = spectrum ℂ (F * NormedSpace.exp S) := by
      let u : (Matrix n n ℂ)ˣ := ⟨E, E', hEE', hE'E⟩
      have h1 : E * F * E = (u : Matrix n n ℂ) * (F * NormedSpace.exp S) * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
        change E * F * E = E * (F * NormedSpace.exp S) * E'
        rw [← hEE]
        simp only [Matrix.mul_assoc]
        rw [hEE', Matrix.mul_one]
      rw [h1, spectrum.units_conjugate]
    have hr : spectralRadius ℂ (E * F * E) = ‖E * F * E‖₊ := IsSelfAdjoint.spectralRadius_eq_nnnorm hG
    have hr' : spectralRadius ℂ (F * NormedSpace.exp S) ≤ ‖F * NormedSpace.exp S‖₊ := spectrum.spectralRadius_le_nnnorm _
    have h2 : (‖E * F * E‖₊ : ENNReal) ≤ ‖F * NormedSpace.exp S‖₊ := by
      rw [← hr]
      refine le_trans (le_of_eq ?_) hr'
      simp only [spectralRadius, quasispectrum_eq_spectrum_union_zero ℂ, hs]
    have h3 : ‖E * F * E‖₊ ≤ ‖F * NormedSpace.exp S‖₊ := by exact_mod_cast h2
    exact (by exact_mod_cast h3 : ‖E * F * E‖ ≤ ‖F * NormedSpace.exp S‖).trans h
  have hGC : E * F * E ≤ (C : ℂ) • 1 := by
    have h1 : E * F * E ≤ algebraMap ℝ (Matrix n n ℂ) ‖E * F * E‖ := IsSelfAdjoint.le_algebraMap_norm_self _ hG
    refine h1.trans ?_
    rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one]
    have h2 : (C : ℂ) • (1 : Matrix n n ℂ) - ‖E * F * E‖ • 1 = ((C - ‖E * F * E‖ : ℝ) : ℂ) • 1 := by
      simp only [Complex.ofReal_sub, sub_smul, Complex.coe_smul]
    rw [h2]
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hnorm))
  -- so `e^K ≤ C e^(-S)`
  have hK1 : E * NormedSpace.exp K * E ≤ (C : ℂ) • 1 := by
    refine le_trans ?_ hGC
    rw [Matrix.le_iff]
    have h1 := hKF.mul_mul_conjTranspose_same E
    rwa [hEh.eq, Matrix.mul_sub, Matrix.sub_mul] at h1
  have hK2 : NormedSpace.exp K ≤ NormedSpace.exp ((Real.log C : ℂ) • (1 : Matrix n n ℂ) - S) := by
    have h1 := (Matrix.le_iff.mp hK1).mul_mul_conjTranspose_same E'
    have h2 : E' * ((C : ℂ) • 1 - E * NormedSpace.exp K * E) * E'ᴴ = (C : ℂ) • (E' * E') - NormedSpace.exp K := by
      rw [hE'h.eq, Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      · calc E' * (E * NormedSpace.exp K * E) * E' = (E' * E) * NormedSpace.exp K * (E * E') := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hE'E, hEE', Matrix.one_mul, Matrix.mul_one]
    rw [h2] at h1
    have h3 : NormedSpace.exp ((Real.log C : ℂ) • (1 : Matrix n n ℂ) - S) = (C : ℂ) • (E' * E') := by
      have h4 : E' * E' = NormedSpace.exp (-S) := by
        rw [hE', ← Matrix.exp_add_of_commute _ _ (Commute.refl (-T)), ← neg_add, hTS]
      have h5 : NormedSpace.exp ((Real.log C : ℂ) • (1 : Matrix n n ℂ)) = (C : ℂ) • 1 := by
        rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp,
          Real.exp_log hC, Algebra.algebraMap_eq_smul_one]
      rw [sub_eq_add_neg, Matrix.exp_add_of_commute _ _ ((Commute.one_left (-S)).smul_left _), h5, h4, Matrix.smul_mul, Matrix.one_mul]
    rw [Matrix.le_iff, h3]
    exact h1
  -- the logarithm is operator monotone
  have hL : ((Real.log C : ℂ) • (1 : Matrix n n ℂ) - S).IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ hS
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    congr 1
    exact Complex.conj_ofReal _
  have hpos : ∀ M : Matrix n n ℂ, M.IsHermitian → IsStrictlyPositive (NormedSpace.exp M) := fun M hM =>
    IsStrictlyPositive.iff_of_unital.mpr ⟨IsSelfAdjoint.exp_nonneg hM, Matrix.isUnit_exp M⟩
  have hlog := CFC.log_monotoneOn (hpos K hK) (hpos _ hL) hK2
  rw [CFC.log_exp K hK, CFC.log_exp _ hL, Matrix.le_iff] at hlog
  have h6 : (Real.log C : ℂ) • (1 : Matrix n n ℂ) - (K + S) = (Real.log C : ℂ) • 1 - S - K := by abel
  rwa [h6]

private theorem norm_le_of_sq_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : n → 𝕜, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ C ^ 2 * ∑ i, ‖x i‖ ^ 2) : ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact h x.ofLp

private theorem sq_mulVec_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) (x : n → 𝕜) :
    ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  exact h

/-- Complexification keeps the operator norm. -/
theorem norm_map_ofReal {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : ‖A.map (Complex.ofReal : ℝ → ℂ)‖ = ‖A‖ := by
  apply le_antisymm
  · refine norm_le_of_sq_le _ (norm_nonneg A) fun x => ?_
    have hre : ∀ i, ((A.map (Complex.ofReal : ℝ → ℂ) *ᵥ x) i).re = (A *ᵥ fun j => (x j).re) i := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.re_ofReal_mul]
    have him : ∀ i, ((A.map (Complex.ofReal : ℝ → ℂ) *ᵥ x) i).im = (A *ᵥ fun j => (x j).im) i := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Complex.im_ofReal_mul]
    have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h1 := sq_mulVec_le A fun j => (x j).re
    have h2 := sq_mulVec_le A fun j => (x j).im
    simp only [Real.norm_eq_abs, sq_abs] at h1 h2
    simp only [hsq, hre, him, Finset.sum_add_distrib, mul_add]
    exact add_le_add h1 h2
  · refine norm_le_of_sq_le _ (norm_nonneg _) fun x => ?_
    have h := sq_mulVec_le (A.map (Complex.ofReal : ℝ → ℂ)) fun j => (x j : ℂ)
    have h1 : ∀ i, (A.map (Complex.ofReal : ℝ → ℂ) *ᵥ fun j => (x j : ℂ)) i = (((A *ᵥ x) i : ℝ) : ℂ) := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    simp only [h1, Complex.norm_real] at h
    exact h

theorem exp_map_ofReal {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    (NormedSpace.exp A).map (Complex.ofReal : ℝ → ℂ) = NormedSpace.exp (A.map (Complex.ofReal : ℝ → ℂ)) := by
  have hc : Continuous (Complex.ofRealHom.mapMatrix : Matrix n n ℝ →+* Matrix n n ℂ) := by
    refine continuous_matrix fun i j => ?_
    exact Complex.continuous_ofReal.comp (continuous_id.matrix_elem i j)
  letI : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact NormedSpace.map_exp (Complex.ofRealHom.mapMatrix : Matrix n n ℝ →+* Matrix n n ℂ) hc A

private theorem list_prod_mono_aux {n : Type*} [Fintype n] [DecidableEq n] (l : List (Matrix n n ℂ × Matrix n n ℂ))
    (h0 : ∀ q ∈ l, q.1.PosSemidef ∧ (q.2 - q.1).PosSemidef)
    (hc : ∀ q ∈ l, ∀ q' ∈ l, Commute q.1 q'.1 ∧ Commute q.1 q'.2 ∧ Commute q.2 q'.2) :
    (l.map Prod.fst).prod.PosSemidef ∧ (l.map Prod.snd).prod.PosSemidef ∧ ((l.map Prod.snd).prod - (l.map Prod.fst).prod).PosSemidef := by
  have hmul : ∀ {A B : Matrix n n ℂ}, A.PosSemidef → B.PosSemidef → Commute A B → (A * B).PosSemidef := fun hA hB h =>
    Matrix.nonneg_iff_posSemidef.mp (Commute.mul_nonneg hA.nonneg hB.nonneg h)
  induction l with
  | nil => simp [Matrix.PosSemidef.one, Matrix.PosSemidef.zero]
  | cons q l ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun q' hq' => h0 q' (List.mem_cons_of_mem _ hq')) fun q' hq' q'' hq'' =>
      hc q' (List.mem_cons_of_mem _ hq') q'' (List.mem_cons_of_mem _ hq'')
    obtain ⟨hA, hAA⟩ := h0 q List.mem_cons_self
    have hA' : q.2.PosSemidef := by simpa using hAA.add hA
    have c11 : Commute q.1 (l.map Prod.fst).prod := Commute.list_prod_right _ _ fun x hx => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hx
      exact (hc q List.mem_cons_self q' (List.mem_cons_of_mem _ hq')).1
    have c12 : Commute q.1 (l.map Prod.snd).prod := Commute.list_prod_right _ _ fun x hx => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hx
      exact (hc q List.mem_cons_self q' (List.mem_cons_of_mem _ hq')).2.1
    have c22 : Commute q.2 (l.map Prod.snd).prod := Commute.list_prod_right _ _ fun x hx => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hx
      exact (hc q List.mem_cons_self q' (List.mem_cons_of_mem _ hq')).2.2
    simp only [List.map_cons, List.prod_cons]
    refine ⟨hmul hA h1 c11, hmul hA' h2 c22, ?_⟩
    have h4 : q.2 * (l.map Prod.snd).prod - q.1 * (l.map Prod.fst).prod =
        (q.2 - q.1) * (l.map Prod.snd).prod + q.1 * ((l.map Prod.snd).prod - (l.map Prod.fst).prod) := by
      rw [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [h4]
    exact (hmul hAA h2 (c22.sub_left c12)).add (hmul hA h3 (c12.sub_right c11))

/-- A product of commuting positive matrices is monotone. -/
theorem list_prod_mono {n : Type*} [Fintype n] [DecidableEq n] (l : List (Matrix n n ℂ × Matrix n n ℂ)) (h0 : ∀ q ∈ l, q.1.PosSemidef ∧ (q.2 - q.1).PosSemidef)
    (hc : ∀ q ∈ l, ∀ q' ∈ l, Commute q.1 q'.1 ∧ Commute q.1 q'.2 ∧ Commute q.2 q'.2) :
    ((l.map Prod.snd).prod - (l.map Prod.fst).prod).PosSemidef := by
  exact (list_prod_mono_aux l h0 hc).2.2

/-- For a Hermitian `X` with `X^3 = X`, that is, with the eigenvalues `0, 1, -1`, and `P = X^2`: if `e^(κ' ∓ a) ≤ 1 + κ ∓ a`, then `e^(κ' P - a X) ≤ 1 + κ P - a X`. -/
theorem exp_flip_le {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} (hX : X.IsHermitian) (hX3 : X * X * X = X) {κ κ' a : ℝ}
    (h1 : Real.exp (κ' - a) ≤ 1 + κ - a) (h2 : Real.exp (κ' + a) ≤ 1 + κ + a) :
    ((1 + (κ : ℂ) • (X * X) - (a : ℂ) • X) - NormedSpace.exp ((κ' : ℂ) • (X * X) - (a : ℂ) • X)).PosSemidef := by
  have hXs : IsSelfAdjoint X := hX
  have hsq : cfc (fun x : ℝ => x ^ 2) X = X * X := by
    rw [cfc_pow_id X 2, sq]
  have hid : cfc (fun x : ℝ => x) X = X := cfc_id' ℝ X
  -- the spectrum
  have hspec : ∀ x ∈ spectrum ℝ X, x = 0 ∨ x = 1 ∨ x = -1 := by
    intro x hx
    have h3 : cfc (fun x : ℝ => x ^ 3 - x) X = 0 := by
      rw [cfc_sub (fun x : ℝ => x ^ 3) (fun x => x) X, cfc_pow_id X 3, hid, pow_succ, sq, hX3, sub_self]
    have h4 : x ^ 3 - x ∈ spectrum ℝ (cfc (fun x : ℝ => x ^ 3 - x) X) := by
      rw [cfc_map_spectrum (R := ℝ) (fun x : ℝ => x ^ 3 - x) X]
      exact ⟨x, hx, rfl⟩
    rw [h3] at h4
    have h5 : x ^ 3 - x = 0 := by
      rcases subsingleton_or_nontrivial (Matrix n n ℂ) with h | h
      · rw [spectrum.of_subsingleton] at h4; exact absurd h4 (Set.notMem_empty _)
      · rw [spectrum.zero_eq] at h4; exact h4
    have h6 : x * ((x - 1) * (x + 1)) = 0 := by linear_combination h5
    rcases mul_eq_zero.mp h6 with h | h
    · exact Or.inl h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  have hexp : NormedSpace.exp ((κ' : ℂ) • (X * X) - (a : ℂ) • X) = cfc (fun x : ℝ => Real.exp (κ' * x ^ 2 - a * x)) X := by
    have h1 : (κ' : ℂ) • (X * X) - (a : ℂ) • X = cfc (fun x : ℝ => κ' * x ^ 2 - a * x) X := by
      rw [cfc_sub (fun x : ℝ => κ' * x ^ 2) (fun x => a * x) X, cfc_const_mul κ' (fun x : ℝ => x ^ 2) X, cfc_const_mul a (fun x : ℝ => x) X,
        hsq, hid, Complex.coe_smul, Complex.coe_smul]
    rw [h1, ← CFC.real_exp_eq_normedSpace_exp (cfc_predicate _ _), ← cfc_comp' Real.exp (fun x : ℝ => κ' * x ^ 2 - a * x) X]
  have hpol : 1 + (κ : ℂ) • (X * X) - (a : ℂ) • X = cfc (fun x : ℝ => 1 + κ * x ^ 2 - a * x) X := by
    rw [cfc_sub (fun x : ℝ => 1 + κ * x ^ 2) (fun x => a * x) X, cfc_add X (fun _ : ℝ => (1 : ℝ)) (fun x => κ * x ^ 2),
      cfc_const_mul κ (fun x : ℝ => x ^ 2) X, cfc_const_mul a (fun x : ℝ => x) X, hsq, hid, cfc_const_one ℝ X, Complex.coe_smul, Complex.coe_smul]
  rw [hexp, hpol, ← cfc_sub (fun x : ℝ => 1 + κ * x ^ 2 - a * x) (fun x => Real.exp (κ' * x ^ 2 - a * x)) X, ← Matrix.nonneg_iff_posSemidef]
  refine cfc_nonneg fun x hx => ?_
  rcases hspec x hx with rfl | rfl | rfl
  · norm_num
  · norm_num at h1 ⊢; linarith
  · norm_num at h2 ⊢; linarith

/-- `log(1 + u) ≥ u - u^2` for `|u| ≤ 1/2`, for the pulses of Theorem 4.2 and of Lemma 4.3. -/
theorem pulse_exponents {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1 / 2) :
    (Real.exp (b / 8 * b / 4 - b / 8) ≤ 1 + b / 8 * b / 2 - b / 8 ∧ Real.exp (b / 8 * b / 4 + b / 8) ≤ 1 + b / 8 * b / 2 + b / 8) ∧
    (Real.exp (b / 8 * b / 2 - b / 8) ≤ 1 + b / 8 * b - b / 8 ∧ Real.exp (b / 8 * b / 2 + b / 8) ≤ 1 + b / 8 * b + b / 8) := by
  have key : ∀ x y : ℝ, |x| ≤ 1 → x ^ 2 ≤ y → Real.exp x ≤ 1 + x + y := by
    intro x y hx hy
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
    linarith
  have hbb : b * b ≤ b * (1 / 2) := mul_le_mul_of_nonneg_left hb1 hb.le
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine (key _ (b ^ 2 / 32) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) ?_).trans (le_of_eq (by ring))
    have h : b / 8 * b / 4 - b / 8 = -(b * (1 - b / 4) / 8) := by ring
    rw [h, neg_sq, div_pow, mul_pow]
    have h2 : (1 - b / 4) ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg b)]
  · refine (key _ (b ^ 2 / 32) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) ?_).trans (le_of_eq (by ring))
    have h : b / 8 * b / 4 + b / 8 = b * (1 + b / 4) / 8 := by ring
    rw [h, div_pow, mul_pow]
    have h2 : (1 + b / 4) ^ 2 ≤ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg b)]
  · refine (key _ (b ^ 2 / 16) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) ?_).trans (le_of_eq (by ring))
    have h : b / 8 * b / 2 - b / 8 = -(b * (1 - b / 2) / 8) := by ring
    rw [h, neg_sq, div_pow, mul_pow]
    have h2 : (1 - b / 2) ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg b)]
  · refine (key _ (b ^ 2 / 16) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) ?_).trans (le_of_eq (by ring))
    have h : b / 8 * b / 2 + b / 8 = b * (1 + b / 2) / 8 := by ring
    rw [h, div_pow, mul_pow]
    have h2 : (1 + b / 2) ^ 2 ≤ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg b)]

end J1J2NeelLRO
