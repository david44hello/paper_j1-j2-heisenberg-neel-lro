-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The unique ground state of a reflected spin system, in matrix form

The general part of Section 2.3: an operator `C ↦ H C + C H - ∑ B_i C B_i` with Hermitian matrices has a positive definite ground state, unique up to a
factor, if no proper subspace is invariant under `H` and all `B_i`. For Pauli matrices with a layered coupling this holds up to the coupling `g = 1/2`.
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped ComplexOrder

namespace PauliGround

/-- Matrix absolute value `|C|` of a Hermitian matrix via its spectral decomposition. -/
def hermitianAbs {d : ℕ} {C : Matrix (Fin d) (Fin d) ℂ} (hC : C.IsHermitian) :
    Matrix (Fin d) (Fin d) ℂ :=
  (hC.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
    Matrix.diagonal (fun i => ((|hC.eigenvalues i| : ℝ) : ℂ)) *
    star (hC.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)

/-- The Lieb–Schupp coefficient-matrix superoperator `ℋ(C) = H_- C + C H_- - ∑ B_ν C B_ν`
of eq. (2.7). -/
def liebSchuppOp {d m : ℕ}
    (Hminus : Matrix (Fin d) (Fin d) ℂ)
    (B : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (C : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Hminus * C + C * Hminus - ∑ ν : Fin m, B ν * C * B ν

/-- Irreducibility of the action of `{H_-} ∪ {B_ν}` on `ℂ^d`: no nontrivial common invariant
subspace exists. -/
def IsIrreducibleFamily {d m : ℕ}
    (Hminus : Matrix (Fin d) (Fin d) ℂ)
    (B : Fin m → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ W : Submodule ℂ (Fin d → ℂ),
    (∀ v ∈ W, Hminus *ᵥ v ∈ W) →
    (∀ ν : Fin m, ∀ v ∈ W, B ν *ᵥ v ∈ W) →
    W = ⊥ ∨ W = ⊤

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

theorem lieb_schupp_abs_variational_and_kernel_invariance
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

theorem ground_uniqueness_and_strict_bond_rp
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
  have hLS := lieb_schupp_abs_variational_and_kernel_invariance Hminus hH B hB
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


variable {d m : ℕ} {V : Type} [Fintype V]

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Spins (V : Type) (d : ℕ) := V → Fin 3 → Mat d

/-- Pauli normalization. Matrices on distinct sites commute. -/
def pauli (S : Spins V d) : Prop :=
  (∀ x a, (S x a).IsHermitian) ∧
  (∀ x a, S x a * S x a = 1) ∧
  (∀ x a b, a ≠ b → S x a * S x b = -(S x b * S x a)) ∧
  (∀ x a, S x (a + 1) * S x (a + 2) = Complex.I • S x a) ∧
  (∀ x y, x ≠ y → ∀ a b, S x a * S y b = S y b * S x a)

def fieldAt (S : Spins V d) (w : V → ℝ) (a : Fin 3) : Mat d :=
  ∑ x, (w x : ℂ) • S x a

/-- Boundary channels, with one copy for each spin axis. -/
def channels (S : Spins V d) (b : Fin m → V → ℝ) (i : Fin (m * 3)) : Mat d :=
  fieldAt S (b (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

def crossing (b : Fin m → V → ℝ) (x y : V) : ℝ :=
  ∑ i, b i x * b i y

/-- Each exchange pair occurs twice in this sum. -/
def half (S : Spins V d) (J : V → V → ℝ) : Mat d :=
  (2 : ℂ)⁻¹ • ∑ x, ∑ y, ∑ a : Fin 3, (J x y : ℂ) • (S x a * S y a)

/-- The coefficient-matrix Hamiltonian. -/
def action (H : Mat d) (B : Fin m → Mat d) (C : Mat d) : Mat d :=
  H * C + C * H - ∑ i, B i * C * B i

/-- Every site in the starting layer is distinguished by a crossing row.
Each later site is distinguished among the remaining sites by an exchange
row of an earlier site. -/
def layered (g : ℝ) (level : V → ℕ) (J : V → V → ℝ) (b : Fin m → V → ℝ) : Prop :=
  (∀ x, level x = 0 → crossing b x x = 1 ∧
    ∀ y, y ≠ x → crossing b x y = 0 ∨ crossing b x y = g) ∧
  (∀ x, 0 < level x → ∃ z, level z < level x ∧ J z x = 1 ∧
    ∀ y, level x ≤ level y → y ≠ x → J z y = 0 ∨ J z y = g)


section Weights
variable {S : Spins V d} {g : ℝ} {A : Subalgebra ℂ (Mat d)}

private theorem field_comm (hp : pauli S) (w : V → ℝ) (a : Fin 3) :
    fieldAt S w (a+1) * fieldAt S w (a+2) - fieldAt S w (a+2) * fieldAt S w (a+1) =
      (2 * Complex.I) • fieldAt S (fun x => w x ^ 2) a := by
  classical
  let U := fun x => (w x : ℂ) • S x (a+1)
  let T := fun x => (w x : ℂ) • S x (a+2)
  change (∑ x, U x) * (∑ y, T y) - (∑ y, T y) * (∑ x, U x) = _
  rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib, fieldAt, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_eq_single x]
  · have hne : a+2 ≠ a+1 := by fin_cases a <;> decide
    simp only [U, T, Matrix.smul_mul, Matrix.mul_smul,
      hp.2.2.1 x _ _ hne, hp.2.2.2.1 x a, smul_neg, sub_neg_eq_add, smul_smul, Complex.ofReal_pow]
    rw [← add_smul]
    congr 1
    ring
  · intro y _ hy
    simp only [U,T,Matrix.smul_mul, Matrix.mul_smul, hp.2.2.2.2 x y (Ne.symm hy)]
    rw [smul_comm]
    exact sub_self _
  · simp

private theorem field_sq (hp : pauli S) {w : V → ℝ}
    (hw : ∀ a, fieldAt S w a ∈ A) (a : Fin 3) :
    fieldAt S (fun x => w x ^ 2) a ∈ A := by
  have h := A.sub_mem (A.mul_mem (hw (a+1)) (hw (a+2))) (A.mul_mem (hw (a+2)) (hw (a+1)))
  rw [field_comm hp] at h
  have hne : (2 * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  simpa only [inv_smul_smul₀ hne] using A.smul_mem h (2 * Complex.I)⁻¹

/-- The two surviving coefficients are 1 and g before the commutator,
and 1 and g² afterwards. Subtraction isolates the prescribed site. -/
private theorem isolate (hp : pauli S) (hg : g < 1) (x : V) (w : V → ℝ)
    (hx : w x = 1) (hw : ∀ a, fieldAt S w a ∈ A)
    (hother : ∀ y, y ≠ x → w y = 0 ∨ w y = g ∨ ∀ a, S y a ∈ A)
    (a : Fin 3) : S x a ∈ A := by
  classical
  let t := fun y => ((w y : ℂ)^2 - (g : ℂ)*w y) • S y a
  have h : ∑ y, t y ∈ A := by
    have h' := A.sub_mem (field_sq hp hw a) (A.smul_mem (hw a) (g : ℂ))
    simp only [fieldAt, Finset.smul_sum, ← Finset.sum_sub_distrib, Complex.ofReal_pow,
      smul_smul, ← sub_smul] at h'
    exact h'
  have hrest : ∑ y ∈ univ.erase x, t y ∈ A := by
    refine A.sum_mem fun y hy => ?_
    rcases hother y (mem_erase.mp hy).1 with hz | he | hm
    · simp [t,hz]
    · simp [t,he,pow_two]
    exact A.smul_mem (hm a) _
  have hterm : t x ∈ A := by
    rw [← Finset.sum_erase_add _ _ (mem_univ x)] at h
    simpa using A.sub_mem h hrest
  have hn : 1 - (g : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hg.ne')
  simp only [t, hx, Complex.ofReal_one, one_pow, mul_one] at hterm
  simpa only [inv_smul_smul₀ hn] using A.smul_mem hterm (1 - (g : ℂ))⁻¹

private theorem boundary {b : Fin m → V → ℝ}
    (hb : ∀ i, channels S b i ∈ A) (x : V) (a : Fin 3) :
    fieldAt S (crossing b x) a ∈ A := by
  have he : fieldAt S (crossing b x) a =
      ∑ i, (b i x : ℂ) • fieldAt S (b i) a := by
    simp only [fieldAt, crossing, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  rw [he]
  refine A.sum_mem fun i _ => A.smul_mem ?_ _
  simpa only [channels, Equiv.symm_apply_apply] using hb (finProdFinEquiv (i, a))
end Weights

section Extraction
variable {S : Spins V d} {g : ℝ} {J : V → V → ℝ} {b : Fin m → V → ℝ}
  {A : Subalgebra ℂ (Mat d)}

private def selectAxis (P Q : Mat d) : Mat d →ₗ[ℂ] Mat d where
  toFun M := (4 : ℂ)⁻¹ • (P * ((M + P*M*P) - Q*(M + P*M*P)*Q))
  map_add' M N := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, smul_add,
      smul_sub]
    abel
  map_smul' t M := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, ← smul_add, ← smul_sub]
    rw [smul_comm]

private theorem select_comm {P Q T : Mat d} (hP : P*P = 1) (hQ : Q*Q = 1)
    (hp : P*T = T*P) (hq : Q*T = T*Q) : selectAxis P Q T = 0 := by
  have hpt : P*T*P = T := by rw [hp, Matrix.mul_assoc, hP, Matrix.mul_one]
  have hqt : Q*T*Q = T := by rw [hq, Matrix.mul_assoc, hQ, Matrix.mul_one]
  simp [selectAxis,hpt,Matrix.mul_add,Matrix.add_mul,hqt]

omit [Fintype V] in
private theorem select_edge (hp : pauli S) (x y : V) (hxy : x ≠ y) (a c : Fin 3) :
    selectAxis (S x a) (S x (a+1)) (S x c * S y c) = if c = a then S y a else 0 := by
  have hcomm := hp.2.2.2.2 x y hxy
  have hsq := hp.2.1 x
  have hanti := hp.2.2.1 x
  have swap (b : Fin 3) : S x b * (S x c * S y c) * S x b =
      S x b * S x c * S x b * S y c := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (S y c), ← hcomm, ← Matrix.mul_assoc]
  by_cases hca : c = a
  · subst c
    have hba : a+1 ≠ a := by fin_cases a <;> decide
    have ht : S x (a+1) * S x a * S x (a+1) = - S x a := by
      rw [hanti _ _ hba, neg_mul, Matrix.mul_assoc, hsq, Matrix.mul_one]
    simp only [selectAxis, LinearMap.coe_mk, AddHom.coe_mk, ite_true, swap a, hsq, Matrix.one_mul]
    rw [Matrix.mul_add (S x (a+1)), Matrix.add_mul, swap (a+1), ht, neg_mul]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc, hsq, Matrix.one_mul]
    rw [show (4:ℂ)⁻¹ • (S y a + S y a - (- S y a + - S y a)) = S y a by
      rw [show S y a + S y a - (- S y a + - S y a) = (4:ℂ) • S y a by
        rw [show (4:ℂ) = ((4:ℕ) : ℂ) by norm_num, Nat.cast_smul_eq_nsmul]
        abel]
      exact inv_smul_smul₀ (by norm_num) _]
  · have ht : S x a * S x c * S x a = - S x c := by
      rw [hanti _ _ (Ne.symm hca), neg_mul, Matrix.mul_assoc, hsq, Matrix.mul_one]
    simp [selectAxis,swap a,ht,hca]

private theorem select_half (hp : pauli S) (hdiag : ∀ x, J x x = 0)
    (hsym : ∀ x y, J x y = J y x) (z : V) (a : Fin 3) :
    selectAxis (S z a) (S z (a+1)) (half S J) = fieldAt S (J z) a := by
  classical
  let T := selectAxis (S z a) (S z (a+1))
  let w := fun x => (J z x : ℂ) • S x a
  have edge (x y : V) :
      T (∑ c, (J x y : ℂ) • (S x c * S y c)) =
        (if x = z then w y else 0) + (if y = z then w x else 0) := by
    by_cases h : x = y
    · subst y
      by_cases he : x = z
      · subst x; simp [hdiag,w]
      simp [hdiag,he]
    rw [map_sum]
    by_cases hx : x = z
    · subst x
      simp [T,select_edge hp z y h,Ne.symm h,w]
    by_cases hy : y = z
    · subst y
      simp_rw [hp.2.2.2.2 x z h]
      simp [T,select_edge hp z x (Ne.symm h),hx,w,hsym x z]
    have comm (k c : Fin 3) :
        S z k * (S x c * S y c) = (S x c * S y c) * S z k := by
      rw [← Matrix.mul_assoc, hp.2.2.2.2 z x (Ne.symm hx), Matrix.mul_assoc,
        hp.2.2.2.2 z y (Ne.symm hy), ← Matrix.mul_assoc]
    simp only [hx,hy, ite_false, add_zero, map_smul]
    exact Finset.sum_eq_zero fun c _ => by
      rw [show T (S x c * S y c) = 0 from
        select_comm (hp.2.1 _ _) (hp.2.1 _ _) (comm _ c) (comm _ c),smul_zero]
  change T _ = ∑ x, w x
  rw [half,map_smul,map_sum]
  simp_rw [map_sum T (fun y => ∑ c, (J _ y : ℂ) • (S _ c * S y c)),edge]
  simp only [Finset.sum_add_distrib, ← ite_sum_zero, Finset.sum_ite_eq',mem_univ, ite_true]
  rw [← two_smul ℂ,inv_smul_smul₀ (by norm_num)]

private theorem recovered (hp : pauli S) (hdiag : ∀ x, J x x = 0)
    (hsym : ∀ x y, J x y = J y x) (hg : g < 1)
    {level : V → ℕ} (hl : layered g level J b)
    (hH : half S J ∈ A) (hB : ∀ i, channels S b i ∈ A) :
    ∀ x a, S x a ∈ A := by
  intro x
  induction hx : level x using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases hz : level x = 0
    · obtain ⟨hd,ho⟩ := hl.1 x hz
      exact isolate hp hg x _ hd (boundary hB x) fun y hy =>
        (ho y hy).imp_right Or.inl
    obtain ⟨z,hz',hj,ho⟩ := hl.2 x (Nat.pos_of_ne_zero hz)
    have hS : ∀ a, S z a ∈ A := ih (level z) (by omega) z rfl
    have hw (a : Fin 3) : fieldAt S (J z) a ∈ A := by
      rw [← select_half hp hdiag hsym z a]
      have hsum := A.add_mem hH (A.mul_mem (A.mul_mem (hS a) hH) (hS a))
      exact A.smul_mem (A.mul_mem (hS a) (A.sub_mem hsum
        (A.mul_mem (A.mul_mem (hS (a+1)) hsum) (hS (a+1))))) _
    refine isolate hp hg x _ hj hw ?_
    intro y hy
    rcases lt_or_ge (level y) (level x) with hlt | hge
    · exact Or.inr (Or.inr (ih (level y) (by omega) y rfl))
    exact (ho y hge hy).imp_right Or.inl
end Extraction

section Dimension
open Module
private def keep (W : Submodule ℂ (Fin d → ℂ)) : Subalgebra ℂ (Mat d) where
  carrier := {T | ∀ v ∈ W, T *ᵥ v ∈ W}
  add_mem' := fun {M N} h k v hv => by rw [Matrix.add_mulVec]; exact W.add_mem (h v hv) (k v hv)
  mul_mem' := fun {M N} h k v hv => by rw [← Matrix.mulVec_mulVec]; exact h _ (k v hv)
  one_mem' := fun v hv => by simpa
  zero_mem' := fun v _ => by simp
  algebraMap_mem' := by
    intro z v hv
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact W.smul_mem z hv

private def sector (W : Submodule ℂ (Fin d → ℂ)) (Z : Mat d) (e : ℂ) :
    Submodule ℂ (Fin d → ℂ) where
  carrier := {v | v ∈ W ∧ Z *ᵥ v = e • v}
  zero_mem' := by simp
  add_mem' := fun {u v} hu hv => ⟨W.add_mem hu.1 hv.1, by
    rw [Matrix.mulVec_add, hu.2, hv.2, smul_add]⟩
  smul_mem' := fun c v hv => ⟨W.smul_mem c hv.1, by rw [Matrix.mulVec_smul, hv.2, smul_comm]⟩

private theorem sector_stable {W : Submodule ℂ (Fin d → ℂ)} {T Z : Mat d} (e : ℂ)
    (hT : T ∈ keep W) (hcomm : Z*T = T*Z) : T ∈ keep (sector W Z e) := by
  intro v hv
  change v ∈ W ∧ Z *ᵥ v = e • v at hv
  refine ⟨hT _ hv.1, ?_⟩
  rw [mulVec_mulVec, hcomm, ← mulVec_mulVec, hv.2, mulVec_smul]

private theorem sector_pair {W : Submodule ℂ (Fin d → ℂ)} {X Z : Mat d}
    (hW : W ≠ ⊥) (hx : X ∈ keep W) (hz : Z ∈ keep W)
    (hxx : X*X = 1) (hzz : Z*Z = 1) (hanti : Z*X = -(X*Z)) :
    sector W Z 1 ≠ ⊥ ∧ sector W Z (-1) ≠ ⊥ ∧ sector W Z 1 ⊓ sector W Z (-1) = ⊥ := by
  have hnx (v : Fin d → ℂ) (hv : v ≠ 0) : X *ᵥ v ≠ 0 := by
    intro h
    have hh := congrArg (X *ᵥ ·) h
    rw [mulVec_mulVec, hxx, one_mulVec, mulVec_zero] at hh
    exact hv hh
  have ha : ∃ v ∈ W, v ≠ 0 ∧ Z *ᵥ v = v := by
    obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    by_cases he : v + Z *ᵥ v = 0
    · have hm : Z *ᵥ v = -v := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)
      refine ⟨_, hx _ hv, hnx v hn, ?_⟩
      rw [mulVec_mulVec, hanti, neg_mulVec, ← mulVec_mulVec, hm, mulVec_neg, neg_neg]
    refine ⟨v + Z *ᵥ v, W.add_mem hv (hz v hv), he, ?_⟩
    rw [mulVec_add, mulVec_mulVec, hzz, one_mulVec, add_comm]
  obtain ⟨v,hv,hn,he⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · have h : v ∈ sector W Z 1 := ⟨hv, by rw [one_smul, he]⟩
    exact fun hbot => hn (by simpa [hbot] using h)
  · have h : X *ᵥ v ∈ sector W Z (-1) := ⟨hx _ hv, by
      rw [mulVec_mulVec, hanti, neg_mulVec, ← mulVec_mulVec, he, neg_one_smul]⟩
    exact fun hbot => hnx v hn (by simpa [hbot] using h)
  · refine eq_bot_iff.mpr fun w hw => ?_
    have hp : Z *ᵥ w = (1:ℂ) • w := hw.1.2
    have hm : Z *ᵥ w = (-1:ℂ) • w := hw.2.2
    have hzero : ((1:ℂ) - (-1)) • w = 0 := by rw [sub_smul, ← hp, ← hm, sub_self]
    exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)

omit [Fintype V] in
private theorem doubling {S : Spins V d} (hp : pauli S) (t : Finset V)
    (W : Submodule ℂ (Fin d → ℂ)) (hW : W ≠ ⊥) (h : ∀ x ∈ t, ∀ a, S x a ∈ keep W) :
    2 ^ t.card ≤ finrank ℂ W := by
  classical
  induction t using Finset.induction_on generalizing W with
  | empty =>
    have : Nontrivial W := (Submodule.nontrivial_iff_ne_bot).mpr hW
    simpa using (show 1 ≤ finrank ℂ W from Module.finrank_pos)
  | @insert x t hx ih =>
    let Z := S x 2
    obtain ⟨hp1,hm1,hd⟩ := sector_pair hW (h x (by simp) 0) (h x (by simp) 2)
      (hp.2.1 _ _) (hp.2.1 _ _) (hp.2.2.1 _ _ _ (by decide))
    have hi (e : ℂ) (hh : sector W Z e ≠ ⊥) :
        2 ^ t.card ≤ finrank ℂ (sector W Z e) := by
      refine ih _ hh fun y hy a => sector_stable e (h y (mem_insert_of_mem hy) a) ?_
      exact hp.2.2.2.2 x y (by rintro rfl; contradiction) _ _
    have hle : sector W Z 1 ⊔ sector W Z (-1) ≤ W :=
      sup_le (fun _ hv => hv.1) (fun _ hv => hv.1)
    have he := Submodule.finrank_sup_add_finrank_inf_eq (sector W Z 1) (sector W Z (-1))
    rw [hd, finrank_bot, add_zero] at he
    rw [Finset.card_insert_of_notMem hx, pow_succ, mul_two]
    exact (Nat.add_le_add (hi 1 hp1) (hi (-1) hm1)).trans
      (he.ge.trans (Submodule.finrank_mono hle))

private theorem irreducible {S : Spins V d} {g : ℝ} {J : V → V → ℝ} {b : Fin m → V → ℝ}
    (hd : d = 2 ^ Fintype.card V) (hp : pauli S) (hdiag : ∀ x, J x x = 0)
    (hsym : ∀ x y, J x y = J y x) (hg : g < 1)
    {level : V → ℕ} (hl : layered g level J b) :
    IsIrreducibleFamily (half S J) (channels S b) := by
  intro W hH hB
  by_cases hw : W = ⊥
  · exact Or.inl hw
  have h := recovered (A := keep W) hp hdiag hsym hg hl hH hB
  have hw' := doubling hp univ W hw (fun x _ => h x)
  right
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le W)
  simpa [finrank_pi, hd] using hw'
end Dimension

section Rayleigh
open Module
private theorem minimum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (T : E →ₗ[ℂ] E) (hs : T.IsSymmetric) :
    ∃ e : ℝ, (∃ X : E, X ≠ 0 ∧ T X = (e : ℂ) • X) ∧
    (∀ X : E, e * (inner ℂ X X).re ≤ (inner ℂ X (T X)).re) ∧
    (∀ X : E, (inner ℂ X (T X)).re = e * (inner ℂ X X).re →
        T X = (e : ℂ) • X) := by
  have := FiniteDimensional.proper_rclike ℂ E
  let A := T.toContinuousLinearMap
  have hA : IsSelfAdjoint A := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hs
  let e := ⨅ x : {x : E // x ≠ 0}, A.rayleighQuotient x
  have he : Module.End.HasEigenvalue T (e : ℂ) := hs.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨x,hx⟩ := he.exists_hasEigenvector
  have hlow (y : E) (hy : y ≠ 0) : e ≤ A.rayleighQuotient y := by
    have hb : BddBelow (Set.range fun z : {x : E // x ≠ 0} => A.rayleighQuotient z) := by
      refine ⟨-‖A‖, ?_⟩
      rintro _ ⟨z,rfl⟩
      exact (abs_le.mp (A.rayleighQuotient_le_norm z)).1
    exact ciInf_le hb ⟨y,hy⟩
  have hn (y : E) : (inner ℂ y y).re = ‖y‖^2 := by
    exact inner_self_eq_norm_sq (𝕜 := ℂ) y
  have ht (y : E) : (inner ℂ y (T y)).re = A.reApplyInnerSelf y := by
    rw [← hs y y]
    rfl
  have hbound (y : E) : e * ‖y‖^2 ≤ A.reApplyInnerSelf y := by
    by_cases hy : y = 0
    · simp [hy, ContinuousLinearMap.reApplyInnerSelf_apply]
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hy) 2)).mp (hlow y hy)
  refine ⟨e, ⟨x,hx.2,hx.apply_eq_smul⟩, fun y => ?_, fun y h => ?_⟩
  · rw [hn,ht]
    exact hbound y
  · by_cases hy : y = 0
    · simp [hy]
    rw [ht, hn] at h
    have hmin : IsMinOn A.reApplyInnerSelf (Metric.sphere 0 ‖y‖) y := by
      intro z hz
      have hz' : ‖z‖ = ‖y‖ := by simpa using hz
      change A.reApplyInnerSelf y ≤ A.reApplyInnerSelf z
      rw [h, ← hz']
      exact hbound z
    exact (hA.hasEigenvector_of_isMinOn hy hmin).apply_eq_smul

private def op (H : Mat d) (B : Fin m → Mat d) : Mat d →ₗ[ℂ] Mat d where
  toFun := action H B
  map_add' X Y := by
    simp only [action, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
    abel
  map_smul' r X := by
    simp only [action, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, smul_add,
      smul_sub,RingHom.id_apply]

private theorem symm_op {H : Mat d} {B : Fin m → Mat d} (hh : H.IsHermitian)
    (hb : ∀ i, (B i).IsHermitian) (X Y : Mat d) :
    ((action H B X)ᴴ * Y).trace = (Xᴴ * action H B Y).trace := by
  simp only [action, conjTranspose_sub, conjTranspose_add, conjTranspose_mul,
    conjTranspose_sum, hh.eq, (hb _).eq, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub,
    Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum, trace_add, trace_sub, trace_sum]
  congr 1
  · simp only [Matrix.mul_assoc]
    rw [trace_mul_comm H (Xᴴ * Y), Matrix.mul_assoc]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm (B i) (Xᴴ * (B i * Y))]
    simp only [Matrix.mul_assoc]

private theorem ground [NeZero d] {H : Mat d} {B : Fin m → Mat d}
    (hh : H.IsHermitian) (hb : ∀ i, (B i).IsHermitian) :
    ∃ e : ℝ, (∃ X : Mat d, X ≠ 0 ∧ action H B X = (e : ℂ) • X) ∧
    (∀ X : Mat d, e * (Xᴴ * X).trace.re ≤ (Xᴴ * action H B X).trace.re) ∧
    (∀ X : Mat d, (Xᴴ * action H B X).trace.re = e * (Xᴴ * X).trace.re →
        action H B X = (e : ℂ) • X) := by
  let := Matrix.toMatrixNormedAddCommGroup (1 : Mat d) Matrix.PosDef.one
  let := Matrix.toMatrixInnerProductSpace (1 : Mat d) Matrix.PosSemidef.one
  have ht (X Y : Mat d) : inner ℂ X Y = (Xᴴ * Y).trace := by
    change (Y * 1 * Xᴴ).trace = _
    rw [Matrix.mul_one,trace_mul_comm]
  have hs : (op H B).IsSymmetric := by
    intro X Y
    rw [ht,ht]
    exact symm_op hh hb X Y
  obtain ⟨e, he, hlow, hmin⟩ := minimum (op H B) hs
  simp only [ht] at hlow hmin
  exact ⟨e,he,hlow,hmin⟩
end Rayleigh

section Ground
variable {H : Mat d} {B : Fin m → Mat d}

private theorem hermitian_ground (hh : H.IsHermitian) (hb : ∀ i, (B i).IsHermitian)
    (e : ℝ) (X : Mat d) (hne : X ≠ 0) (he : action H B X = (e : ℂ) • X) :
    ∃ C : Mat d, C ≠ 0 ∧ C.IsHermitian ∧ action H B C = (e : ℂ) • C := by
  change op H B X = _ at he
  by_cases hz : X + Xᴴ = 0
  · have hx : Xᴴ = -X := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)
    refine ⟨Complex.I • X, smul_ne_zero Complex.I_ne_zero hne, ?_, ?_⟩
    · simp [Matrix.IsHermitian, hx]
    change op H B (_ • X) = _
    rw [map_smul,he,smul_comm]
  · refine ⟨X + Xᴴ, hz, ?_, ?_⟩
    · simp [Matrix.IsHermitian,add_comm]
    have hadj : op H B Xᴴ = (op H B X)ᴴ :=
      (lieb_schupp_abs_variational_and_kernel_invariance H hh B hb).1 X
    change op H B (X + Xᴴ) = _
    rw [map_add, hadj, he, conjTranspose_smul, smul_add]
    simp

private theorem positive_ground [NeZero d] (hh : H.IsHermitian) (hb : ∀ i, (B i).IsHermitian) :
    ∃ (e : ℝ) (P : Mat d), P ≠ 0 ∧ P.PosSemidef ∧ action H B P = (e : ℂ) • P ∧
      (∀ X : Mat d, e * (Xᴴ * X).trace.re ≤ (Xᴴ * action H B X).trace.re) ∧
      (∀ X : Mat d, (Xᴴ * action H B X).trace.re = e * (Xᴴ * X).trace.re →
        action H B X = (e : ℂ) • X) := by
  obtain ⟨e,⟨X,hx,hxe⟩,hlow,hmin⟩ := ground hh hb
  obtain ⟨C,hne,hc,he⟩ := hermitian_ground hh hb e X hx hxe
  let P := hermitianAbs hc
  have h := (lieb_schupp_abs_variational_and_kernel_invariance H hh B hb).2.1 C hc
  have hn : P ≠ 0 := by
    intro ht
    have hzero : (Cᴴ * C).trace = 0 := by
      rw [← h.2.1,show hermitianAbs hc = 0 from ht]
      simp
    exact hne (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hzero)
  refine ⟨e,P,hn,h.1,hmin P (le_antisymm (h.2.2.trans ?_) (hlow P)),hlow,hmin⟩
  change (Cᴴ * action H B C).trace.re ≤ _
  rw [he,Matrix.mul_smul,trace_smul]
  change ((e : ℂ) * (Cᴴ * C).trace).re ≤ e * ((hermitianAbs hc)ᴴ * hermitianAbs hc).trace.re
  rw [h.2.1]
  simp

private theorem hermitian_half {S : Spins V d} (hp : pauli S) (J : V → V → ℝ) :
    (half S J).IsHermitian := by
  unfold half
  apply Matrix.IsHermitian.smul _ (by simp [IsSelfAdjoint])
  unfold Matrix.IsHermitian
  simp only [conjTranspose_sum,conjTranspose_smul,conjTranspose_mul,(hp.1 _ _).eq,
    Complex.star_def,Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => ?_
  by_cases h : y = x
  · rw [h]
  rw [hp.2.2.2.2 y x h]

private theorem hermitian_channels {S : Spins V d} (hp : pauli S) (b : Fin m → V → ℝ)
    (i : Fin (m * 3)) : (channels S b i).IsHermitian := by
  simp only [channels, fieldAt, Matrix.IsHermitian,conjTranspose_sum,conjTranspose_smul,
    (hp.1 _ _).eq,Complex.star_def,Complex.conj_ofReal]
end Ground

/-- For a layered Pauli exchange system, the half Hamiltonian and boundary
channels have no proper nonzero common invariant subspace. The associated
coefficient-matrix Hamiltonian attains its minimum energy at a positive
definite matrix. Its ground space is one-dimensional and every nonzero
half-system observable has strictly positive reflected trace. The hypothesis
on g includes the singular endpoint. No spectral gap, invertible crossing
matrix, irreducibility or minimizing state is assumed. -/
theorem layered_ground_simplicity
    (V : Type) [Fintype V] (d m : ℕ) (hd : d = 2 ^ Fintype.card V)
    (S : Spins V d) (hp : pauli S) (g : ℝ) (_hg : 0 ≤ g) (hg' : g ≤ 1/2)
    (J : V → V → ℝ) (hdiag : ∀ x, J x x = 0) (hsym : ∀ x y, J x y = J y x)
    (b : Fin m → V → ℝ) (level : V → ℕ) (hl : layered g level J b) :
    let H := half S J
    let B := channels S b
    (∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ v ∈ W, H *ᵥ v ∈ W) →
      (∀ i, ∀ v ∈ W, B i *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    ∃ (e : ℝ) (P : Mat d), P.PosDef ∧ action H B P = (e : ℂ) • P ∧
      (∀ C : Mat d, e * (Cᴴ * C).trace.re ≤ (Cᴴ * action H B C).trace.re) ∧
      (∀ C : Mat d, (Cᴴ * action H B C).trace.re = e * (Cᴴ * C).trace.re ↔
        ∃ z : ℂ, C = z • P) ∧
      (∀ C : Mat d, action H B C = (e : ℂ) • C → ∃ z : ℂ, C = z • P) ∧
      (∀ X : Mat d, X ≠ 0 →
        0 < (P * X * P * Xᴴ).trace.re ∧ (P * X * P * Xᴴ).trace.im = 0) := by
  have : NeZero d := ⟨by rw [hd]; positivity⟩
  have hi := irreducible hd hp hdiag hsym (show g < 1 by linarith) hl
  have hh := hermitian_half hp J
  have hb := hermitian_channels hp b
  obtain ⟨e,P,hn,hp',he,hlow,hmin⟩ := positive_ground hh hb
  obtain ⟨hpd,hu,hr⟩ := ground_uniqueness_and_strict_bond_rp
    (half S J) hh (channels S b) hb hi e P hn hp' he
  refine ⟨hi, e, P, hpd, he, hlow, fun C => ⟨fun h => hu C (hmin C h), ?_⟩,hu,hr⟩
  rintro ⟨z, rfl⟩
  have hsm : action (half S J) (channels S b) (z • P) = (e : ℂ) • z • P := by
    change op _ _ (z • P) = _
    rw [map_smul, show op (half S J) (channels S b) P = _ from he, smul_comm]
  simp [hsm,trace_smul]

end PauliGround
