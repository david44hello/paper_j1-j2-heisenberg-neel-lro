-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import J1J2NeelLRO.Defs

/-!
# Matrix norms, trace-norm duality, and polar normalization (Part 2, Step 1)

This module supplies the matrix-analytic foundation for Part 2 of `checks/COMPUTER_CHECKS.md`:
- Frobenius norm `frobNorm`, L2 operator-norm bound `OpNormLE`, and dual trace-norm bound `DualTraceNormLE`.
- Exact polar normalization `T_i = (1 + R_i)^{-1/2}`, `B_i^s = T_i B̃_i^s`, and unitary seam gate
  `G = G̃ (G̃^* G̃)^{-1/2}`.
- Step 1 drift bound: `TraceNormLE (∑_s (B_i^s)^* σ_i B_i^s - σ_{i+1}) ((1 + β)(1 + 2β) w_i + t_i)`,
  plus the Frobenius and column-norm upper bounds on `TraceNormLE`.
-/

@[expose] public section

open Matrix Finset Complex
open scoped ComplexOrder MatrixOrder

namespace J1J2NeelLRO

namespace MatrixNorms

universe u

/-! ### Spectral decomposition helper -/

theorem hermitian_spectral_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix κ κ ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

theorem dotProduct_mulVec_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (x : n → ℂ) (y : m → ℂ) :
    star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Aᴴ *ᵥ y) := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-! ### Frobenius norm (definitions `frobNormSq`, `frobNorm` are in `Defs.lean`) -/

theorem frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

theorem frobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm A ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

theorem norm_sq_eq_re_star_mul (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

theorem frobNormSq_eq_trace_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : frobNormSq A = (Aᴴ * A).trace.re := by
  unfold frobNormSq
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [Complex.re_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact norm_sq_eq_re_star_mul (A i j)

theorem frobNormSq_eq_trace_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : frobNormSq A = (A * Aᴴ).trace.re := by
  rw [frobNormSq_eq_trace_conjTranspose_mul, Matrix.trace_mul_comm]

theorem frobNorm_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm Aᴴ = frobNorm A := by
  unfold frobNorm
  congr 1
  rw [frobNormSq_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← frobNormSq_eq_trace_mul_conjTranspose]

theorem frobNorm_unitary_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {U : Matrix m m ℂ} (hU : Uᴴ * U = 1) (A : Matrix m n ℂ) :
    frobNorm (U * A) = frobNorm A := by
  unfold frobNorm
  congr 1
  rw [frobNormSq_eq_trace_conjTranspose_mul, frobNormSq_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]

theorem frobNorm_mul_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (A : Matrix m n ℂ) :
    frobNorm (A * U) = frobNorm A := by
  rw [← frobNorm_conjTranspose, Matrix.conjTranspose_mul,
    frobNorm_unitary_mul (by simpa [Matrix.conjTranspose_conjTranspose] using hU),
    frobNorm_conjTranspose]

theorem frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hsq : frobNormSq (A + B) ≤ (frobNorm A + frobNorm B) ^ 2 := by
    have hcs : (∑ i : m, ∑ j : n, ‖A i j‖ * ‖B i j‖) ≤ frobNorm A * frobNorm B := by
      have h1 : (∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 ≤
          (∑ p : m × n, ‖A p.1 p.2‖ ^ 2) * (∑ p : m × n, ‖B p.1 p.2‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
          (fun p : m × n => ‖A p.1 p.2‖) (fun p : m × n => ‖B p.1 p.2‖)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
      have hsq' : (∑ i : m, ∑ j : n, ‖A i j‖ * ‖B i j‖) ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
        rw [mul_pow, frobNorm_sq, frobNorm_sq]
        exact h1
      have hnonneg : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
      nlinarith [sq_nonneg ((∑ i : m, ∑ j : n, ‖A i j‖ * ‖B i j‖) - frobNorm A * frobNorm B)]
    calc frobNormSq (A + B)
        = ∑ i, ∑ j, ‖A i j + B i j‖ ^ 2 := rfl
      _ ≤ ∑ i, ∑ j, (‖A i j‖ + ‖B i j‖) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = frobNormSq A + 2 * (∑ i, ∑ j, ‖A i j‖ * ‖B i j‖) + frobNormSq B := by
          unfold frobNormSq
          have hexp : ∀ i : m, ∑ j : n, (‖A i j‖ + ‖B i j‖) ^ 2 =
              (∑ j : n, ‖A i j‖ ^ 2) + 2 * (∑ j : n, ‖A i j‖ * ‖B i j‖) + (∑ j : n, ‖B i j‖ ^ 2) := by
            intro i
            simp_rw [add_sq, mul_assoc]
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
            try ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ frobNorm A ^ 2 + 2 * (frobNorm A * frobNorm B) + frobNorm B ^ 2 := by
          rw [frobNorm_sq, frobNorm_sq]; linarith
      _ = (frobNorm A + frobNorm B) ^ 2 := by ring
  calc frobNorm (A + B)
      = Real.sqrt (frobNormSq (A + B)) := rfl
    _ ≤ Real.sqrt ((frobNorm A + frobNorm B) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = frobNorm A + frobNorm B := Real.sqrt_sq (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))

theorem frobNorm_le_of_entry_le {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i j, ‖A i j‖ ≤ ε) :
    frobNorm A ≤ Real.sqrt (Fintype.card m * Fintype.card n) * ε := by
  have hsq : frobNormSq A ≤ (Fintype.card m * Fintype.card n : ℝ) * ε ^ 2 := by
    calc frobNormSq A
        ≤ ∑ _i : m, ∑ _j : n, ε ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
      _ = (Fintype.card m * Fintype.card n : ℝ) * ε ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  calc frobNorm A
      = Real.sqrt (frobNormSq A) := rfl
    _ ≤ Real.sqrt ((Fintype.card m * Fintype.card n : ℝ) * ε ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (Fintype.card m * Fintype.card n) * Real.sqrt (ε ^ 2) :=
        Real.sqrt_mul (by positivity) _
    _ = Real.sqrt (Fintype.card m * Fintype.card n) * ε := by rw [Real.sqrt_sq hε]

theorem frobNorm_le_of_entry_le_sq {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i j, ‖A i j‖ ≤ ε) :
    frobNorm A ≤ (Fintype.card n : ℝ) * ε := by
  have h1 := frobNorm_le_of_entry_le hε h
  have h2 : Real.sqrt ((Fintype.card n : ℝ) * (Fintype.card n : ℝ)) = (Fintype.card n : ℝ) :=
    Real.sqrt_mul_self (Nat.cast_nonneg _)
  simpa [h2] using h1

theorem norm_trace_mul_le_frob {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    ‖(A * B).trace‖ ≤ frobNorm A * frobNorm B := by
  have h1 : ‖(A * B).trace‖ ≤ ∑ i : m, ∑ j : n, ‖A i j‖ * ‖B j i‖ := by
    calc ‖(A * B).trace‖
        = ‖∑ i : m, ∑ j : n, A i j * B j i‖ := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      _ ≤ ∑ i : m, ‖∑ j : n, A i j * B j i‖ := norm_sum_le _ _
      _ ≤ ∑ i : m, ∑ j : n, ‖A i j * B j i‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ = ∑ i : m, ∑ j : n, ‖A i j‖ * ‖B j i‖ := by simp only [norm_mul]
  have hcs : (∑ i : m, ∑ j : n, ‖A i j‖ * ‖B j i‖) ≤ frobNorm A * frobNorm B := by
    have h2 : (∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.2 p.1‖) ^ 2 ≤
        (∑ p : m × n, ‖A p.1 p.2‖ ^ 2) * (∑ p : m × n, ‖B p.2 p.1‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
        (fun p : m × n => ‖A p.1 p.2‖) (fun p : m × n => ‖B p.2 p.1‖)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h2
    have hB : (∑ i : m, ∑ j : n, ‖B j i‖ ^ 2) = frobNormSq B := by
      rw [Finset.sum_comm]; rfl
    rw [hB] at h2
    have hsq : (∑ i : m, ∑ j : n, ‖A i j‖ * ‖B j i‖) ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
      rw [mul_pow, frobNorm_sq, frobNorm_sq]; exact h2
    have hnn : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
    nlinarith [sq_nonneg ((∑ i : m, ∑ j : n, ‖A i j‖ * ‖B j i‖) - frobNorm A * frobNorm B)]
  exact h1.trans hcs

/-! ### L2 Operator norm bound `OpNormLE` -/

/-- `OpNormLE A c` means `0 ≤ c` and the L2 operator norm of `A` is at most `c`. -/
def OpNormLE {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ x : n → ℂ, (∑ i : m, ‖(A *ᵥ x) i‖ ^ 2) ≤ c ^ 2 * (∑ j : n, ‖x j‖ ^ 2)

theorem opNormLE_mono {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℂ} {c₁ c₂ : ℝ}
    (h : OpNormLE A c₁) (hle : c₁ ≤ c₂) : OpNormLE A c₂ :=
  ⟨h.1.trans hle, fun x => (h.2 x).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h.1 hle 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

theorem opNormLE_zero {m n : Type*} [Fintype m] [Fintype n] : OpNormLE (0 : Matrix m n ℂ) 0 :=
  ⟨le_rfl, fun x => by simp⟩

theorem opNormLE_one {n : Type*} [Fintype n] [DecidableEq n] : OpNormLE (1 : Matrix n n ℂ) 1 :=
  ⟨zero_le_one, fun x => by simp⟩

theorem opNormLE_smul {m n : Type*} [Fintype m] [Fintype n] (z : ℂ) {A : Matrix m n ℂ} {c : ℝ}
    (h : OpNormLE A c) : OpNormLE (z • A) (‖z‖ * c) := by
  refine ⟨mul_nonneg (norm_nonneg z) h.1, fun x => ?_⟩
  have h1 : (∑ i : m, ‖((z • A) *ᵥ x) i‖ ^ 2) = ‖z‖ ^ 2 * (∑ i : m, ‖(A *ᵥ x) i‖ ^ 2) := by
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [h1, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 x) (sq_nonneg _)

theorem opNormLE_neg {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℂ} {c : ℝ}
    (h : OpNormLE A c) : OpNormLE (-A) c := by
  simpa using opNormLE_smul (-1 : ℂ) h

theorem opNormLE_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    {A : Matrix l m ℂ} {B : Matrix m n ℂ} {a b : ℝ}
    (hA : OpNormLE A a) (hB : OpNormLE B b) : OpNormLE (A * B) (a * b) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun x => ?_⟩
  rw [← Matrix.mulVec_mulVec]
  calc (∑ i : l, ‖(A *ᵥ (B *ᵥ x)) i‖ ^ 2)
      ≤ a ^ 2 * (∑ j : m, ‖(B *ᵥ x) j‖ ^ 2) := hA.2 (B *ᵥ x)
    _ ≤ a ^ 2 * (b ^ 2 * (∑ k : n, ‖x k‖ ^ 2)) := mul_le_mul_of_nonneg_left (hB.2 x) (sq_nonneg a)
    _ = (a * b) ^ 2 * (∑ k : n, ‖x k‖ ^ 2) := by ring

theorem opNormLE_add {m n : Type*} [Fintype m] [Fintype n]
    {A B : Matrix m n ℂ} {a b : ℝ} (hA : OpNormLE A a) (hB : OpNormLE B b) :
    OpNormLE (A + B) (a + b) := by
  refine ⟨add_nonneg hA.1 hB.1, fun x => ?_⟩
  let Nx := ∑ j : n, ‖x j‖ ^ 2
  have hNx : 0 ≤ Nx := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ i : m, ‖(A *ᵥ x) i‖ * ‖(B *ᵥ x) i‖) ≤ a * b * Nx := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : m => ‖(A *ᵥ x) i‖) (fun i => ‖(B *ᵥ x) i‖)
    have h2 : (∑ i : m, ‖(A *ᵥ x) i‖ ^ 2) * (∑ i : m, ‖(B *ᵥ x) i‖ ^ 2) ≤ (a ^ 2 * Nx) * (b ^ 2 * Nx) :=
      mul_le_mul (hA.2 x) (hB.2 x) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have h3 : (∑ i : m, ‖(A *ᵥ x) i‖ * ‖(B *ᵥ x) i‖) ^ 2 ≤ (a * b * Nx) ^ 2 := by
      calc (∑ i : m, ‖(A *ᵥ x) i‖ * ‖(B *ᵥ x) i‖) ^ 2
          ≤ (a ^ 2 * Nx) * (b ^ 2 * Nx) := h1.trans h2
        _ = (a * b * Nx) ^ 2 := by ring
    have hnn : 0 ≤ a * b * Nx := mul_nonneg (mul_nonneg hA.1 hB.1) hNx
    nlinarith [sq_nonneg ((∑ i : m, ‖(A *ᵥ x) i‖ * ‖(B *ᵥ x) i‖) - a * b * Nx)]
  calc (∑ i : m, ‖((A + B) *ᵥ x) i‖ ^ 2)
      = ∑ i : m, ‖(A *ᵥ x) i + (B *ᵥ x) i‖ ^ 2 := by simp [Matrix.add_mulVec]
    _ ≤ ∑ i : m, (‖(A *ᵥ x) i‖ + ‖(B *ᵥ x) i‖) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ = (∑ i : m, ‖(A *ᵥ x) i‖ ^ 2) + 2 * (∑ i : m, ‖(A *ᵥ x) i‖ * ‖(B *ᵥ x) i‖) +
          (∑ i : m, ‖(B *ᵥ x) i‖ ^ 2) := by
        simp_rw [add_sq, mul_assoc]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ a ^ 2 * Nx + 2 * (a * b * Nx) + b ^ 2 * Nx := by linarith [hA.2 x, hB.2 x, hcs]
    _ = (a + b) ^ 2 * Nx := by ring

theorem opNormLE_sub {m n : Type*} [Fintype m] [Fintype n]
    {A B : Matrix m n ℂ} {a b : ℝ} (hA : OpNormLE A a) (hB : OpNormLE B b) :
    OpNormLE (A - B) (a + b) := by
  simpa [sub_eq_add_neg] using opNormLE_add hA (opNormLE_neg hB)

theorem opNormLE_of_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} {c : ℝ} (h : frobNorm A ≤ c) : OpNormLE A c := by
  have hc : 0 ≤ c := (frobNorm_nonneg A).trans h
  refine ⟨hc, fun x => ?_⟩
  have hrow (i : m) : ‖(A *ᵥ x) i‖ ^ 2 ≤ (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖x j‖ ^ 2) := by
    have h1 : ‖(A *ᵥ x) i‖ ≤ ∑ j : n, ‖A i j‖ * ‖x j‖ := by
      calc ‖∑ j : n, A i j * x j‖
          ≤ ∑ j : n, ‖A i j * x j‖ := norm_sum_le _ _
        _ = ∑ j : n, ‖A i j‖ * ‖x j‖ := by simp only [norm_mul]
    calc ‖(A *ᵥ x) i‖ ^ 2
        ≤ (∑ j : n, ‖A i j‖ * ‖x j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖x j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖x j‖)
  calc (∑ i : m, ‖(A *ᵥ x) i‖ ^ 2)
      ≤ ∑ i : m, (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖x j‖ ^ 2) := Finset.sum_le_sum fun i _ => hrow i
    _ = frobNormSq A * (∑ j : n, ‖x j‖ ^ 2) := by rw [← Finset.sum_mul]; rfl
    _ = frobNorm A ^ 2 * (∑ j : n, ‖x j‖ ^ 2) := by rw [frobNorm_sq]
    _ ≤ c ^ 2 * (∑ j : n, ‖x j‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (frobNorm_nonneg A) h 2)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem opNormLE_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} {c : ℝ} (hA : OpNormLE A c) : OpNormLE Aᴴ c := by
  refine ⟨hA.1, fun y => ?_⟩
  let x : n → ℂ := Aᴴ *ᵥ y
  have hnorm_eq : (∑ j : n, ‖x j‖ ^ 2) = (star (A *ᵥ x) ⬝ᵥ y).re := by
    have hdot : star x ⬝ᵥ x = star (A *ᵥ x) ⬝ᵥ y := (dotProduct_mulVec_conjTranspose A x y).symm
    calc (∑ j : n, ‖x j‖ ^ 2)
        = (star x ⬝ᵥ x).re := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          exact Finset.sum_congr rfl fun j _ => norm_sq_eq_re_star_mul (x j)
      _ = (star (A *ᵥ x) ⬝ᵥ y).re := by rw [hdot]
  have hcs : (star (A *ᵥ x) ⬝ᵥ y).re ^ 2 ≤ (∑ i : m, ‖(A *ᵥ x) i‖ ^ 2) * (∑ i : m, ‖y i‖ ^ 2) := by
    have hre : (star (A *ᵥ x) ⬝ᵥ y).re ≤ ∑ i : m, ‖(A *ᵥ x) i‖ * ‖y i‖ := by
      calc (star (A *ᵥ x) ⬝ᵥ y).re
          ≤ ‖star (A *ᵥ x) ⬝ᵥ y‖ := Complex.re_le_norm _
        _ ≤ ∑ i : m, ‖star ((A *ᵥ x) i) * y i‖ := norm_sum_le _ _
        _ = ∑ i : m, ‖(A *ᵥ x) i‖ * ‖y i‖ := by simp only [norm_mul, norm_star]
    have hnn : 0 ≤ (star (A *ᵥ x) ⬝ᵥ y).re := by
      rw [← hnorm_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (star (A *ᵥ x) ⬝ᵥ y).re ^ 2
        ≤ (∑ i : m, ‖(A *ᵥ x) i‖ * ‖y i‖) ^ 2 := pow_le_pow_left₀ hnn hre 2
      _ ≤ (∑ i : m, ‖(A *ᵥ x) i‖ ^ 2) * (∑ i : m, ‖y i‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hAx := hA.2 x
  have hNx : 0 ≤ ∑ j : n, ‖x j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hNy : 0 ≤ ∑ i : m, ‖y i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← hnorm_eq] at hcs
  have hmul : (∑ j : n, ‖x j‖ ^ 2) ^ 2 ≤ (c ^ 2 * (∑ j : n, ‖x j‖ ^ 2)) * (∑ i : m, ‖y i‖ ^ 2) :=
    hcs.trans (mul_le_mul_of_nonneg_right hAx hNy)
  by_cases hx0 : (∑ j : n, ‖x j‖ ^ 2) = 0
  · rw [hx0]; exact mul_nonneg (sq_nonneg c) hNy
  · have hxpos : 0 < ∑ j : n, ‖x j‖ ^ 2 := lt_of_le_of_ne hNx (Ne.symm hx0)
    nlinarith

theorem frobNorm_mul_le_of_opNormLE {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    {A : Matrix l m ℂ} {a : ℝ} (hA : OpNormLE A a) (B : Matrix m n ℂ) :
    frobNorm (A * B) ≤ a * frobNorm B := by
  have hsq : frobNormSq (A * B) ≤ (a * frobNorm B) ^ 2 := by
    calc frobNormSq (A * B)
        = ∑ k : n, ∑ i : l, ‖(A *ᵥ (fun j => B j k)) i‖ ^ 2 := by
          unfold frobNormSq
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      _ ≤ ∑ k : n, a ^ 2 * (∑ j : m, ‖B j k‖ ^ 2) := Finset.sum_le_sum fun k _ => hA.2 _
      _ = a ^ 2 * frobNormSq B := by
          rw [← Finset.mul_sum]; congr 1; unfold frobNormSq; rw [Finset.sum_comm]
      _ = (a * frobNorm B) ^ 2 := by rw [mul_pow, frobNorm_sq]
  calc frobNorm (A * B)
      = Real.sqrt (frobNormSq (A * B)) := rfl
    _ ≤ Real.sqrt ((a * frobNorm B) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = a * frobNorm B := Real.sqrt_sq (mul_nonneg hA.1 (frobNorm_nonneg B))

theorem frobNorm_mul_le_of_opNormLE_right {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℂ) {B : Matrix m n ℂ} {b : ℝ} (hB : OpNormLE B b) :
    frobNorm (A * B) ≤ frobNorm A * b := by
  rw [← frobNorm_conjTranspose, Matrix.conjTranspose_mul]
  calc frobNorm (Bᴴ * Aᴴ)
      ≤ b * frobNorm Aᴴ := frobNorm_mul_le_of_opNormLE (opNormLE_conjTranspose hB) Aᴴ
    _ = frobNorm A * b := by rw [frobNorm_conjTranspose, mul_comm]

theorem opNormLE_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) : OpNormLE U 1 := by
  refine ⟨zero_le_one, fun x => ?_⟩
  have h1 : (∑ i : n, ‖(U *ᵥ x) i‖ ^ 2) = ∑ j : n, ‖x j‖ ^ 2 := by
    have hdot : star (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = star x ⬝ᵥ x := by
      calc star (U *ᵥ x) ⬝ᵥ (U *ᵥ x)
          = star x ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ x)) := dotProduct_mulVec_conjTranspose U x (U *ᵥ x)
        _ = star x ⬝ᵥ ((Uᴴ * U) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = star x ⬝ᵥ x := by rw [hU, Matrix.one_mulVec]
    calc (∑ i : n, ‖(U *ᵥ x) i‖ ^ 2)
        = (star (U *ᵥ x) ⬝ᵥ (U *ᵥ x)).re := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          exact Finset.sum_congr rfl fun i _ => norm_sq_eq_re_star_mul _
      _ = (star x ⬝ᵥ x).re := by rw [hdot]
      _ = ∑ j : n, ‖x j‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          exact Finset.sum_congr rfl fun j _ => (norm_sq_eq_re_star_mul _).symm
  rw [h1, one_pow, one_mul]

theorem opNormLE_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℂ) {c : ℝ} (hc : 0 ≤ c) (hd : ∀ i, ‖d i‖ ≤ c) : OpNormLE (Matrix.diagonal d) c := by
  refine ⟨hc, fun x => ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Matrix.mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)

theorem opNormLE_of_isHermitian_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (heig : ∀ i, |hA.eigenvalues i| ≤ c) : OpNormLE A c := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAeq := hermitian_spectral_eq hA
  rw [hAeq]
  have hU1 : OpNormLE U 1 := opNormLE_of_unitary hUU
  have hU2 : OpNormLE Uᴴ 1 := opNormLE_conjTranspose hU1
  have hD : OpNormLE (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) c :=
    opNormLE_diagonal _ hc fun i => by simpa [Complex.norm_real] using heig i
  simpa using opNormLE_mul (opNormLE_mul hU1 hD) hU2

private theorem sum_norm_conjTranspose_mulVec_of_normalized {α κ : Type*}
    [Fintype α] [Fintype κ] [DecidableEq κ]
    {B : α → Matrix κ κ ℂ} (hB : ∑ s, B s * (B s)ᴴ = 1) (v : κ → ℂ) :
    (∑ s : α, ∑ i : κ, ‖((B s)ᴴ *ᵥ v) i‖ ^ 2) = ∑ i : κ, ‖v i‖ ^ 2 := by
  have hdot : (∑ s : α, star ((B s)ᴴ *ᵥ v) ⬝ᵥ ((B s)ᴴ *ᵥ v)) = star v ⬝ᵥ v := by
    have hterm (s : α) : star ((B s)ᴴ *ᵥ v) ⬝ᵥ ((B s)ᴴ *ᵥ v) = star v ⬝ᵥ ((B s * (B s)ᴴ) *ᵥ v) := by
      rw [dotProduct_mulVec_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec]
    simp_rw [hterm]
    calc (∑ s : α, star v ⬝ᵥ ((B s * (B s)ᴴ) *ᵥ v))
        = star v ⬝ᵥ ((∑ s : α, B s * (B s)ᴴ) *ᵥ v) := by
          simp only [dotProduct, Matrix.sum_mulVec, Finset.sum_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = star v ⬝ᵥ v := by rw [hB, Matrix.one_mulVec]
  calc (∑ s : α, ∑ i : κ, ‖((B s)ᴴ *ᵥ v) i‖ ^ 2)
      = (∑ s : α, star ((B s)ᴴ *ᵥ v) ⬝ᵥ ((B s)ᴴ *ᵥ v)).re := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ => norm_sq_eq_re_star_mul _
    _ = (star v ⬝ᵥ v).re := by rw [hdot]
    _ = ∑ i : κ, ‖v i‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ => (norm_sq_eq_re_star_mul _).symm

theorem opNormLE_sum_rightStep {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    {B : α → Matrix κ κ ℂ} (hB : ∑ s, B s * (B s)ᴴ = 1)
    {Z : Matrix κ κ ℂ} {c : ℝ} (hZ : OpNormLE Z c) :
    OpNormLE (∑ s, B s * Z * (B s)ᴴ) c := by
  refine ⟨hZ.1, fun x => ?_⟩
  let M : Matrix κ κ ℂ := ∑ s, B s * Z * (B s)ᴴ
  let y : κ → ℂ := M *ᵥ x
  have hnorm_y : (∑ i : κ, ‖y i‖ ^ 2) = (∑ s : α, star ((B s)ᴴ *ᵥ y) ⬝ᵥ (Z *ᵥ ((B s)ᴴ *ᵥ x))).re := by
    have hdot : star y ⬝ᵥ y = ∑ s : α, star ((B s)ᴴ *ᵥ y) ⬝ᵥ (Z *ᵥ ((B s)ᴴ *ᵥ x)) := by
      have hMy : y = ∑ s : α, B s *ᵥ (Z *ᵥ ((B s)ᴴ *ᵥ x)) := by
        simp only [y, M, Matrix.sum_mulVec, ← Matrix.mulVec_mulVec]
      conv_lhs => rhs; rw [hMy]
      calc star y ⬝ᵥ (∑ s : α, B s *ᵥ (Z *ᵥ ((B s)ᴴ *ᵥ x)))
          = ∑ s : α, star y ⬝ᵥ (B s *ᵥ (Z *ᵥ ((B s)ᴴ *ᵥ x))) := by
            simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
        _ = ∑ s : α, star ((B s)ᴴ *ᵥ y) ⬝ᵥ (Z *ᵥ ((B s)ᴴ *ᵥ x)) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            simpa [Matrix.conjTranspose_conjTranspose] using
              (dotProduct_mulVec_conjTranspose (B s)ᴴ y (Z *ᵥ ((B s)ᴴ *ᵥ x))).symm
    calc (∑ i : κ, ‖y i‖ ^ 2)
        = (star y ⬝ᵥ y).re := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          exact Finset.sum_congr rfl fun i _ => norm_sq_eq_re_star_mul _
      _ = _ := by rw [hdot]
  have hbound : (∑ i : κ, ‖y i‖ ^ 2) ^ 2 ≤ c ^ 2 * (∑ i : κ, ‖y i‖ ^ 2) * (∑ j : κ, ‖x j‖ ^ 2) := by
    have h1 : (∑ i : κ, ‖y i‖ ^ 2) ≤ ∑ s : α, ∑ i : κ, ‖((B s)ᴴ *ᵥ y) i‖ * ‖(Z *ᵥ ((B s)ᴴ *ᵥ x)) i‖ := by
      rw [hnorm_y, Complex.re_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      calc (star ((B s)ᴴ *ᵥ y) ⬝ᵥ (Z *ᵥ ((B s)ᴴ *ᵥ x))).re
          ≤ ‖star ((B s)ᴴ *ᵥ y) ⬝ᵥ (Z *ᵥ ((B s)ᴴ *ᵥ x))‖ := Complex.re_le_norm _
        _ ≤ ∑ i : κ, ‖star (((B s)ᴴ *ᵥ y) i) * (Z *ᵥ ((B s)ᴴ *ᵥ x)) i‖ := norm_sum_le _ _
        _ = ∑ i : κ, ‖((B s)ᴴ *ᵥ y) i‖ * ‖(Z *ᵥ ((B s)ᴴ *ᵥ x)) i‖ := by simp only [norm_mul, norm_star]
    have hcs : (∑ s : α, ∑ i : κ, ‖((B s)ᴴ *ᵥ y) i‖ * ‖(Z *ᵥ ((B s)ᴴ *ᵥ x)) i‖) ^ 2 ≤
        (∑ s : α, ∑ i : κ, ‖((B s)ᴴ *ᵥ y) i‖ ^ 2) *
          (∑ s : α, ∑ i : κ, ‖(Z *ᵥ ((B s)ᴴ *ᵥ x)) i‖ ^ 2) := by
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (α × κ))
        (fun p : α × κ => ‖((B p.1)ᴴ *ᵥ y) p.2‖) (fun p : α × κ => ‖(Z *ᵥ ((B p.1)ᴴ *ᵥ x)) p.2‖)
      simpa only [Fintype.sum_prod_type] using h2
    have hZsum : (∑ s : α, ∑ i : κ, ‖(Z *ᵥ ((B s)ᴴ *ᵥ x)) i‖ ^ 2) ≤ c ^ 2 * (∑ j : κ, ‖x j‖ ^ 2) := by
      calc (∑ s : α, ∑ i : κ, ‖(Z *ᵥ ((B s)ᴴ *ᵥ x)) i‖ ^ 2)
          ≤ ∑ s : α, c ^ 2 * (∑ i : κ, ‖((B s)ᴴ *ᵥ x) i‖ ^ 2) := Finset.sum_le_sum fun s _ => hZ.2 _
        _ = c ^ 2 * (∑ s : α, ∑ i : κ, ‖((B s)ᴴ *ᵥ x) i‖ ^ 2) := by rw [← Finset.mul_sum]
        _ = c ^ 2 * (∑ j : κ, ‖x j‖ ^ 2) := by rw [sum_norm_conjTranspose_mulVec_of_normalized hB x]
    have hnn : 0 ≤ ∑ i : κ, ‖y i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ i : κ, ‖y i‖ ^ 2) ^ 2
        ≤ (∑ s : α, ∑ i : κ, ‖((B s)ᴴ *ᵥ y) i‖ * ‖(Z *ᵥ ((B s)ᴴ *ᵥ x)) i‖) ^ 2 :=
          pow_le_pow_left₀ hnn h1 2
      _ ≤ (∑ i : κ, ‖y i‖ ^ 2) * (∑ s : α, ∑ i : κ, ‖(Z *ᵥ ((B s)ᴴ *ᵥ x)) i‖ ^ 2) := by
          rw [← sum_norm_conjTranspose_mulVec_of_normalized hB y]; exact hcs
      _ ≤ (∑ i : κ, ‖y i‖ ^ 2) * (c ^ 2 * (∑ j : κ, ‖x j‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hZsum hnn
      _ = c ^ 2 * (∑ i : κ, ‖y i‖ ^ 2) * (∑ j : κ, ‖x j‖ ^ 2) := by ring
  by_cases hy0 : (∑ i : κ, ‖y i‖ ^ 2) = 0
  · change (∑ i : κ, ‖y i‖ ^ 2) ≤ _; rw [hy0]; exact mul_nonneg (sq_nonneg c) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hypos : 0 < ∑ i : κ, ‖y i‖ ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hy0)
    change (∑ i : κ, ‖y i‖ ^ 2) ≤ _
    nlinarith

theorem opNormLE_single_of_normalized {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    {B : α → Matrix κ κ ℂ} (hB : ∑ s, B s * (B s)ᴴ = 1) (a : α) :
    OpNormLE (B a) 1 := by
  have hH : OpNormLE (B a)ᴴ 1 := by
    refine ⟨zero_le_one, fun x => ?_⟩
    have hle : (∑ i : κ, ‖((B a)ᴴ *ᵥ x) i‖ ^ 2) ≤ ∑ s : α, ∑ i : κ, ‖((B s)ᴴ *ᵥ x) i‖ ^ 2 :=
      Finset.single_le_sum (f := fun s : α => ∑ i : κ, ‖((B s)ᴴ *ᵥ x) i‖ ^ 2)
        (fun s _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    rw [one_pow, one_mul, ← sum_norm_conjTranspose_mulVec_of_normalized hB x]
    exact hle
  simpa using opNormLE_conjTranspose hH

theorem opNormLE_open_rightStep {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    {B : α → Matrix κ κ ℂ} (hB : ∑ s, B s * (B s)ᴴ = 1) (a b : α)
    {Z : Matrix κ κ ℂ} {c : ℝ} (hZ : OpNormLE Z c) :
    OpNormLE (B a * Z * (B b)ᴴ) c := by
  have ha := opNormLE_single_of_normalized hB a
  have hb := opNormLE_conjTranspose (opNormLE_single_of_normalized hB b)
  simpa using opNormLE_mul (opNormLE_mul ha hZ) hb

/-! ### Dual trace norm bound `DualTraceNormLE` -/

/-- Dual trace norm bound: `‖X‖_1 ≤ c`, defined via `‖Tr(X Z)‖ ≤ c` for all `‖Z‖_op ≤ 1`. -/
def DualTraceNormLE {κ : Type*} [Fintype κ] (X : Matrix κ κ ℂ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ Z : Matrix κ κ ℂ, OpNormLE Z 1 → ‖(X * Z).trace‖ ≤ c

theorem dualTraceNormLE_mono {κ : Type*} [Fintype κ] {X : Matrix κ κ ℂ} {c₁ c₂ : ℝ}
    (h : DualTraceNormLE X c₁) (hle : c₁ ≤ c₂) : DualTraceNormLE X c₂ :=
  ⟨h.1.trans hle, fun Z hZ => (h.2 Z hZ).trans hle⟩

theorem dualTraceNormLE_zero {κ : Type*} [Fintype κ] : DualTraceNormLE (0 : Matrix κ κ ℂ) 0 :=
  ⟨le_rfl, fun _ _ => by simp⟩

theorem dualTraceNormLE_add {κ : Type*} [Fintype κ] {X Y : Matrix κ κ ℂ} {c₁ c₂ : ℝ}
    (hX : DualTraceNormLE X c₁) (hY : DualTraceNormLE Y c₂) :
    DualTraceNormLE (X + Y) (c₁ + c₂) := by
  refine ⟨add_nonneg hX.1 hY.1, fun Z hZ => ?_⟩
  rw [add_mul, Matrix.trace_add]
  exact (norm_add_le _ _).trans (add_le_add (hX.2 Z hZ) (hY.2 Z hZ))

theorem dualTraceNormLE_sub {κ : Type*} [Fintype κ] {X Y : Matrix κ κ ℂ} {c₁ c₂ : ℝ}
    (hX : DualTraceNormLE X c₁) (hY : DualTraceNormLE Y c₂) :
    DualTraceNormLE (X - Y) (c₁ + c₂) := by
  refine ⟨add_nonneg hX.1 hY.1, fun Z hZ => ?_⟩
  rw [sub_mul, Matrix.trace_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hX.2 Z hZ) (hY.2 Z hZ))

theorem norm_trace_mul_le_of_dual {κ : Type*} [Fintype κ] {X Z : Matrix κ κ ℂ} {a b : ℝ}
    (hX : DualTraceNormLE X a) (hZ : OpNormLE Z b) : ‖(X * Z).trace‖ ≤ a * b := by
  by_cases hb : b = 0
  · subst hb
    have hZ0 : Z = 0 := by
      ext i j
      classical
      let ej : κ → ℂ := fun k => if k = j then 1 else 0
      have hv := hZ.2 ej
      have hterm : ‖(Z *ᵥ ej) i‖ ^ 2 ≤ ∑ r : κ, ‖(Z *ᵥ ej) r‖ ^ 2 :=
        Finset.single_le_sum (fun r _ => sq_nonneg ‖(Z *ᵥ ej) r‖) (Finset.mem_univ i)
      have hcol : (Z *ᵥ ej) i = Z i j := by simp [Matrix.mulVec, dotProduct, ej]
      rw [hcol] at hterm
      have hle0 : ‖Z i j‖ ^ 2 ≤ 0 := hterm.trans (by simpa using hv)
      exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖Z i j‖, norm_nonneg (Z i j)])
    simp [hZ0]
  · have hbpos : 0 < b := lt_of_le_of_ne hZ.1 (Ne.symm hb)
    have hscaled : OpNormLE (((b⁻¹ : ℝ) : ℂ) • Z) 1 := by
      have h1 := opNormLE_smul ((b⁻¹ : ℝ) : ℂ) hZ
      have hnorm : ‖((b⁻¹ : ℝ) : ℂ)‖ * b = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hbpos), inv_mul_cancel₀ hbpos.ne']
      rwa [hnorm] at h1
    have htr := hX.2 _ hscaled
    rw [Matrix.mul_smul, Matrix.trace_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hbpos)] at htr
    have hmul := mul_le_mul_of_nonneg_left htr hbpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hbpos.ne', one_mul] at hmul
    linarith

theorem dualTraceNormLE_mul_left_right {κ : Type*} [Fintype κ]
    {A X B : Matrix κ κ ℂ} {a c b : ℝ}
    (hA : OpNormLE A a) (hX : DualTraceNormLE X c) (hB : OpNormLE B b) :
    DualTraceNormLE (A * X * B) (a * b * c) := by
  refine ⟨mul_nonneg (mul_nonneg hA.1 hB.1) hX.1, fun Z hZ => ?_⟩
  have htr : (A * X * B * Z).trace = (X * (B * Z * A)).trace := by
    rw [Matrix.mul_assoc A, Matrix.mul_assoc A, Matrix.trace_mul_comm A]
    simp only [Matrix.mul_assoc]
  rw [htr]
  have hBZA : OpNormLE (B * Z * A) (a * b) := by
    have h1 := opNormLE_mul (opNormLE_mul hB hZ) hA
    simpa [mul_one, mul_comm] using h1
  have := norm_trace_mul_le_of_dual hX hBZA
  linarith

theorem dualTraceNormLE_leftStep {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    {B : α → Matrix κ κ ℂ} (hB : ∑ s, B s * (B s)ᴴ = 1) (a b : α)
    {X : Matrix κ κ ℂ} {c : ℝ} (hX : DualTraceNormLE X c) :
    DualTraceNormLE ((B a)ᴴ * X * B b) c := by
  refine ⟨hX.1, fun Z hZ => ?_⟩
  have htr : ((B a)ᴴ * X * B b * Z).trace = (X * (B b * Z * (B a)ᴴ)).trace := by
    rw [Matrix.mul_assoc (B a)ᴴ, Matrix.mul_assoc (B a)ᴴ, Matrix.trace_mul_comm (B a)ᴴ]
    simp only [Matrix.mul_assoc]
  rw [htr]
  exact hX.2 _ (opNormLE_open_rightStep hB b a hZ)

theorem dualTraceNormLE_leftTraceStep {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    {B : α → Matrix κ κ ℂ} (hB : ∑ s, B s * (B s)ᴴ = 1)
    {X : Matrix κ κ ℂ} {c : ℝ} (hX : DualTraceNormLE X c) :
    DualTraceNormLE (∑ s, (B s)ᴴ * X * B s) c := by
  refine ⟨hX.1, fun Z hZ => ?_⟩
  have htr : ((∑ s, (B s)ᴴ * X * B s) * Z).trace = (X * (∑ s, B s * Z * (B s)ᴴ)).trace := by
    rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_assoc (B s)ᴴ, Matrix.mul_assoc (B s)ᴴ, Matrix.trace_mul_comm (B s)ᴴ]
    simp only [Matrix.mul_assoc]
  rw [htr]
  exact hX.2 _ (opNormLE_sum_rightStep hB hZ)

theorem dualTraceNormLE_of_frobNorm {κ : Type*} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℂ) :
    DualTraceNormLE X (Real.sqrt (Fintype.card κ) * frobNorm X) := by
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg X), fun Z hZ => ?_⟩
  have hZf : frobNorm Z ≤ Real.sqrt (Fintype.card κ) := by
    have hsq : frobNormSq Z ≤ (Fintype.card κ : ℝ) := by
      calc frobNormSq Z
          = ∑ j : κ, ∑ i : κ, ‖(Z *ᵥ (fun k => if k = j then (1 : ℂ) else 0)) i‖ ^ 2 := by
            unfold frobNormSq
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            simp [Matrix.mulVec, dotProduct]
        _ ≤ ∑ j : κ, 1 ^ 2 * (∑ k : κ, ‖if k = j then (1 : ℂ) else 0‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => hZ.2 _
        _ = (Fintype.card κ : ℝ) := by
            have h1 (j : κ) : (∑ k : κ, ‖if k = j then (1 : ℂ) else 0‖ ^ 2) = 1 := by
              rw [Finset.sum_eq_single j]
              · simp
              · intro k _ hk; simp [hk]
              · intro h; exact (h (Finset.mem_univ j)).elim
            simp [h1]
    exact Real.sqrt_le_sqrt hsq
  calc ‖(X * Z).trace‖
      ≤ frobNorm X * frobNorm Z := norm_trace_mul_le_frob X Z
    _ ≤ frobNorm X * Real.sqrt (Fintype.card κ) :=
        mul_le_mul_of_nonneg_left hZf (frobNorm_nonneg X)
    _ = Real.sqrt (Fintype.card κ) * frobNorm X := mul_comm _ _

theorem dualTraceNormLE_of_posSemidef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Matrix κ κ ℂ} (hP : P.PosSemidef) : DualTraceNormLE P P.trace.re := by
  have htr_nonneg : 0 ≤ P.trace.re := (Complex.le_def.mp hP.trace_nonneg).1
  refine ⟨htr_nonneg, fun Z hZ => ?_⟩
  let hH := hP.isHermitian
  let U : Matrix κ κ ℂ := hH.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hPeq : P = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := hermitian_spectral_eq hH
  let W : Matrix κ κ ℂ := Uᴴ * Z * U
  have hW : OpNormLE W 1 := by
    have hU := opNormLE_of_unitary hUU
    simpa using opNormLE_mul (opNormLE_mul (opNormLE_conjTranspose hU) hZ) hU
  have hdiag (i : κ) : ‖W i i‖ ≤ 1 := by
    let ei : κ → ℂ := fun k => if k = i then (1 : ℂ) else 0
    have h1 := hW.2 ei
    have hnorm_ei : (∑ k : κ, ‖ei k‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro k _ hk; simp [ei, hk]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hterm : ‖(W *ᵥ ei) i‖ ^ 2 ≤ ∑ r : κ, ‖(W *ᵥ ei) r‖ ^ 2 :=
      Finset.single_le_sum (fun r _ => sq_nonneg ‖(W *ᵥ ei) r‖) (Finset.mem_univ i)
    have hc : (W *ᵥ ei) i = W i i := by simp [Matrix.mulVec, dotProduct, ei]
    rw [hc] at hterm
    have hle1 : ‖W i i‖ ^ 2 ≤ 1 := hterm.trans (by rw [hnorm_ei, one_pow, mul_one] at h1; exact h1)
    nlinarith [norm_nonneg (W i i)]
  have heig_nonneg (i : κ) : 0 ≤ hH.eigenvalues i := hP.eigenvalues_nonneg i
  have htr_P : P.trace.re = ∑ i : κ, hH.eigenvalues i := by
    calc P.trace.re
        = (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ).trace.re := by rw [← hPeq]
      _ = (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U)).trace.re := by
          rw [Matrix.mul_assoc U, Matrix.trace_mul_comm U, Matrix.mul_assoc]
      _ = ∑ i : κ, hH.eigenvalues i := by
          rw [hUU, Matrix.mul_one, Matrix.trace_diagonal, Complex.re_sum]; simp
  have htr_PZ : (P * Z).trace = ∑ i : κ, (hH.eigenvalues i : ℂ) * W i i := by
    calc (P * Z).trace
        = (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ * Z).trace := by rw [← hPeq]
      _ = (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * Z * U)).trace := by
          rw [Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm U]
          simp only [Matrix.mul_assoc]
      _ = ∑ i : κ, (hH.eigenvalues i : ℂ) * W i i := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal, W]
  rw [htr_PZ, htr_P]
  calc ‖∑ i : κ, (hH.eigenvalues i : ℂ) * W i i‖
      ≤ ∑ i : κ, ‖(hH.eigenvalues i : ℂ) * W i i‖ := norm_sum_le _ _
    _ = ∑ i : κ, hH.eigenvalues i * ‖W i i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (heig_nonneg i)]
    _ ≤ ∑ i : κ, hH.eigenvalues i * 1 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdiag i) (heig_nonneg i)
    _ = ∑ i : κ, hH.eigenvalues i := by simp

theorem dualTraceNormLE_of_traceNormLE {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix κ κ ℂ} {c : ℝ} (h : TraceNormLE X c) : DualTraceNormLE X c := by
  rcases h with ⟨P, Q, hP, hQ, rfl, htr⟩
  exact dualTraceNormLE_mono
    (dualTraceNormLE_sub (dualTraceNormLE_of_posSemidef hP) (dualTraceNormLE_of_posSemidef hQ)) htr

theorem dualTraceNormLE_of_isState {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ρ : Matrix κ κ ℂ} (hρ : IsState ρ) : DualTraceNormLE ρ 1 := by
  have h := dualTraceNormLE_of_posSemidef hρ.1
  rwa [hρ.2, Complex.one_re] at h

/-! ### TraceNormLE helpers (quadratic identity, Frobenius bound, column-norm bound) -/

theorem traceNormLE_mono {κ : Type*} [Fintype κ] {X : Matrix κ κ ℂ} {c₁ c₂ : ℝ}
    (h : TraceNormLE X c₁) (hle : c₁ ≤ c₂) : TraceNormLE X c₂ := by
  rcases h with ⟨P, Q, hP, hQ, hPQ, htr⟩
  exact ⟨P, Q, hP, hQ, hPQ, htr.trans hle⟩

theorem traceNormLE_posSemidef {κ : Type*} [Fintype κ] {P : Matrix κ κ ℂ} (hP : P.PosSemidef) :
    TraceNormLE P P.trace.re :=
  ⟨P, 0, hP, Matrix.PosSemidef.zero, by simp, by simp⟩

/-- Cauchy-Schwarz in trace norm: `‖Aᴴ B + Bᴴ A‖_1 ≤ 2 ‖A‖_F ‖B‖_F`. -/
theorem traceNormLE_conjTranspose_mul_add {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) :
    TraceNormLE (Aᴴ * B + Bᴴ * A) (2 * frobNorm A * frobNorm B) := by
  by_cases hA : frobNorm A = 0
  · have hA0 : A = 0 := by
      have hsq : frobNormSq A = 0 := by rw [← frobNorm_sq, hA]; norm_num
      have hall : ∀ i ∈ (Finset.univ : Finset m), ∑ j : n, ‖A i j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖A i j‖).mp hsq
      ext i j
      have hj : ‖A i j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖A i j‖).mp
          (hall i (Finset.mem_univ i)) j (Finset.mem_univ j)
      exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖A i j‖, norm_nonneg (A i j)])
    subst hA0
    exact ⟨0, 0, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, by simp, by simp [hA]⟩
  · by_cases hB : frobNorm B = 0
    · have hB0 : B = 0 := by
        have hsq : frobNormSq B = 0 := by rw [← frobNorm_sq, hB]; norm_num
        have hall : ∀ i ∈ (Finset.univ : Finset m), ∑ j : n, ‖B i j‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖B i j‖).mp hsq
        ext i j
        have hj : ‖B i j‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖B i j‖).mp
            (hall i (Finset.mem_univ i)) j (Finset.mem_univ j)
        exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖B i j‖, norm_nonneg (B i j)])
      subst hB0
      exact ⟨0, 0, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, by simp, by simp [hB]⟩
    · have hApos : 0 < frobNorm A := lt_of_le_of_ne (frobNorm_nonneg A) (Ne.symm hA)
      have hBpos : 0 < frobNorm B := lt_of_le_of_ne (frobNorm_nonneg B) (Ne.symm hB)
      let t : ℝ := Real.sqrt (frobNorm B / frobNorm A)
      have htpos : 0 < t := Real.sqrt_pos.mpr (div_pos hBpos hApos)
      have ht2 : t ^ 2 = frobNorm B / frobNorm A := Real.sq_sqrt (div_nonneg hBpos.le hApos.le)
      let M₁ : Matrix m n ℂ := (t : ℂ) • A + (t⁻¹ : ℂ) • B
      let M₂ : Matrix m n ℂ := (t : ℂ) • A - (t⁻¹ : ℂ) • B
      let P : Matrix n n ℂ := (1 / 2 : ℂ) • (M₁ᴴ * M₁)
      let Q : Matrix n n ℂ := (1 / 2 : ℂ) • (M₂ᴴ * M₂)
      have hP : P.PosSemidef := by
        have h1 : (1 / 2 : ℝ) • (M₁ᴴ * M₁) = P := by
          ext i j; simp only [P, Matrix.smul_apply, Complex.real_smul]; push_cast; rfl
        rw [← h1]
        exact (Matrix.posSemidef_conjTranspose_mul_self M₁).smul (by norm_num)
      have hQ : Q.PosSemidef := by
        have h1 : (1 / 2 : ℝ) • (M₂ᴴ * M₂) = Q := by
          ext i j; simp only [Q, Matrix.smul_apply, Complex.real_smul]; push_cast; rfl
        rw [← h1]
        exact (Matrix.posSemidef_conjTranspose_mul_self M₂).smul (by norm_num)
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
      have hM1 : M₁ᴴ * M₁ = ((t : ℂ) * (t : ℂ)) • (Aᴴ * A) + (Aᴴ * B + Bᴴ * A) +
          ((t⁻¹ : ℂ) * (t⁻¹ : ℂ)) • (Bᴴ * B) := by
        have ht1 : (t : ℂ) * (t⁻¹ : ℂ) = 1 := mul_inv_cancel₀ ht_ne
        have ht2' : (t⁻¹ : ℂ) * (t : ℂ) = 1 := inv_mul_cancel₀ ht_ne
        simp only [M₁, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, map_inv₀, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
          Matrix.mul_smul, smul_add, smul_smul, ht1, ht2', one_smul]
        abel
      have hM2 : M₂ᴴ * M₂ = ((t : ℂ) * (t : ℂ)) • (Aᴴ * A) - (Aᴴ * B + Bᴴ * A) +
          ((t⁻¹ : ℂ) * (t⁻¹ : ℂ)) • (Bᴴ * B) := by
        have ht1 : (t : ℂ) * (t⁻¹ : ℂ) = 1 := mul_inv_cancel₀ ht_ne
        have ht2' : (t⁻¹ : ℂ) * (t : ℂ) = 1 := inv_mul_cancel₀ ht_ne
        simp only [M₂, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, map_inv₀, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
          Matrix.mul_smul, smul_sub, smul_smul, ht1, ht2', one_smul]
        abel
      have hdiff : Aᴴ * B + Bᴴ * A = P - Q := by
        simp only [P, Q, ← smul_sub, hM1, hM2]
        have hsub :
            (((t : ℂ) * (t : ℂ)) • (Aᴴ * A) + (Aᴴ * B + Bᴴ * A) + ((t⁻¹ : ℂ) * (t⁻¹ : ℂ)) • (Bᴴ * B)) -
            (((t : ℂ) * (t : ℂ)) • (Aᴴ * A) - (Aᴴ * B + Bᴴ * A) + ((t⁻¹ : ℂ) * (t⁻¹ : ℂ)) • (Bᴴ * B)) =
              (2 : ℂ) • (Aᴴ * B + Bᴴ * A) := by
          rw [two_smul]; abel
        rw [hsub, smul_smul]
        norm_num
      have htr : P.trace.re + Q.trace.re ≤ 2 * frobNorm A * frobNorm B := by
        have hadd : P + Q = ((t : ℂ) * (t : ℂ)) • (Aᴴ * A) + ((t⁻¹ : ℂ) * (t⁻¹ : ℂ)) • (Bᴴ * B) := by
          simp only [P, Q, ← smul_add, hM1, hM2]
          have hsum :
              (((t : ℂ) * (t : ℂ)) • (Aᴴ * A) + (Aᴴ * B + Bᴴ * A) + ((t⁻¹ : ℂ) * (t⁻¹ : ℂ)) • (Bᴴ * B)) +
              (((t : ℂ) * (t : ℂ)) • (Aᴴ * A) - (Aᴴ * B + Bᴴ * A) + ((t⁻¹ : ℂ) * (t⁻¹ : ℂ)) • (Bᴴ * B)) =
                (2 : ℂ) • (((t : ℂ) * (t : ℂ)) • (Aᴴ * A) + ((t⁻¹ : ℂ) * (t⁻¹ : ℂ)) • (Bᴴ * B)) := by
            rw [two_smul]; abel
          rw [hsum, smul_smul]; norm_num
        have htr_eq : P.trace.re + Q.trace.re = t ^ 2 * frobNorm A ^ 2 + (t ^ 2)⁻¹ * frobNorm B ^ 2 := by
          have h0 := congrArg (fun X : Matrix n n ℂ => X.trace.re) hadd
          simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re] at h0
          rw [h0]
          have hc1 : (((t : ℂ) * (t : ℂ)) * (Aᴴ * A).trace).re = t ^ 2 * (Aᴴ * A).trace.re := by
            rw [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
          have hc2 : (((t⁻¹ : ℂ) * (t⁻¹ : ℂ)) * (Bᴴ * B).trace).re = (t ^ 2)⁻¹ * (Bᴴ * B).trace.re := by
            have : ((t⁻¹ : ℂ) * (t⁻¹ : ℂ)) = (((t ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
            rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
          rw [hc1, hc2, ← frobNormSq_eq_trace_conjTranspose_mul, ← frobNormSq_eq_trace_conjTranspose_mul,
            frobNorm_sq, frobNorm_sq]
        rw [htr_eq, ht2]
        have hcalc : frobNorm B / frobNorm A * frobNorm A ^ 2 +
            (frobNorm B / frobNorm A)⁻¹ * frobNorm B ^ 2 = 2 * frobNorm A * frobNorm B := by
          field_simp [hApos.ne', hBpos.ne']
          ring
        linarith
      exact ⟨P, Q, hP, hQ, hdiff, htr⟩

theorem frobNormSq_hermitian_eq_sum_eigenvalues_sq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℂ} (hA : A.IsHermitian) :
    frobNormSq A = ∑ i : κ, |hA.eigenvalues i| ^ 2 := by
  let U : Matrix κ κ ℂ := hA.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAeq : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := hermitian_spectral_eq hA
  let D : Matrix κ κ ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have htr : (Aᴴ * A).trace = (D * D).trace := by
    calc (Aᴴ * A).trace
        = (A * A).trace := by rw [hA.eq]
      _ = ((U * D * Uᴴ) * (U * D * Uᴴ)).trace := by rw [← hAeq]
      _ = (U * (D * (Uᴴ * U) * D) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (U * (D * D) * Uᴴ).trace := by rw [hUU, Matrix.mul_one]
      _ = (D * D * (Uᴴ * U)).trace := by rw [Matrix.mul_assoc U, Matrix.trace_mul_comm U, Matrix.mul_assoc]
      _ = (D * D).trace := by rw [hUU, Matrix.mul_one]
  rw [frobNormSq_eq_trace_conjTranspose_mul, htr]
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re, sq_abs, sq]

theorem abs_eigenvalue_le_frobNorm {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℂ} (hA : A.IsHermitian) (i : κ) :
    |hA.eigenvalues i| ≤ frobNorm A := by
  have h1 : |hA.eigenvalues i| ^ 2 ≤ frobNormSq A := by
    rw [frobNormSq_hermitian_eq_sum_eigenvalues_sq hA]
    exact Finset.single_le_sum (f := fun k : κ => |hA.eigenvalues k| ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← frobNorm_sq] at h1
  nlinarith [abs_nonneg (hA.eigenvalues i), frobNorm_nonneg A]

/-- For any Hermitian matrix `X`, `‖X‖_1 ≤ √n ‖X‖_F`. -/
theorem traceNormLE_of_frobNorm {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix κ κ ℂ} (hX : X.IsHermitian) :
    TraceNormLE X (Real.sqrt (Fintype.card κ) * frobNorm X) := by
  let U : Matrix κ κ ℂ := hX.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hXeq : X = U * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ := hermitian_spectral_eq hX
  let P : Matrix κ κ ℂ := U * Matrix.diagonal (fun i => ((max (hX.eigenvalues i) (0 : ℝ) : ℝ) : ℂ)) * Uᴴ
  let Q : Matrix κ κ ℂ := U * Matrix.diagonal (fun i => ((max (-hX.eigenvalues i) (0 : ℝ) : ℝ) : ℂ)) * Uᴴ
  have hP : P.PosSemidef := by
    have hD : (Matrix.diagonal (fun i => ((max (hX.eigenvalues i) (0 : ℝ) : ℝ) : ℂ))).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i => by rw [Complex.le_def]; simp
    simpa [P, Matrix.conjTranspose_conjTranspose] using hD.mul_mul_conjTranspose_same U
  have hQ : Q.PosSemidef := by
    have hD : (Matrix.diagonal (fun i => ((max (-hX.eigenvalues i) (0 : ℝ) : ℝ) : ℂ))).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i => by rw [Complex.le_def]; simp
    simpa [Q, Matrix.conjTranspose_conjTranspose] using hD.mul_mul_conjTranspose_same U
  have hdiff : X = P - Q := by
    calc X = U * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ := hXeq
      _ = U * (Matrix.diagonal (fun i => ((max (hX.eigenvalues i) (0 : ℝ) : ℝ) : ℂ)) -
            Matrix.diagonal (fun i => ((max (-hX.eigenvalues i) (0 : ℝ) : ℝ) : ℂ))) * Uᴴ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, ← Complex.ofReal_sub]
            congr 1
            rcases le_total 0 (hX.eigenvalues i) with h | h
            · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
            · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
          · simp [Matrix.diagonal, hij]
      _ = P - Q := by simp only [P, Q, Matrix.mul_sub, Matrix.sub_mul]
  have htr : P.trace.re + Q.trace.re ≤ Real.sqrt (Fintype.card κ) * frobNorm X := by
    have htrP : P.trace.re = ∑ i : κ, max (hX.eigenvalues i) (0 : ℝ) := by
      calc P.trace.re
          = (Matrix.diagonal (fun i => ((max (hX.eigenvalues i) (0 : ℝ) : ℝ) : ℂ)) * (Uᴴ * U)).trace.re := by
            simp only [P]; rw [Matrix.mul_assoc U, Matrix.trace_mul_comm U, Matrix.mul_assoc]
        _ = ∑ i : κ, max (hX.eigenvalues i) (0 : ℝ) := by
            rw [hUU, Matrix.mul_one, Matrix.trace_diagonal, Complex.re_sum]; simp
    have htrQ : Q.trace.re = ∑ i : κ, max (-hX.eigenvalues i) (0 : ℝ) := by
      calc Q.trace.re
          = (Matrix.diagonal (fun i => ((max (-hX.eigenvalues i) (0 : ℝ) : ℝ) : ℂ)) * (Uᴴ * U)).trace.re := by
            simp only [Q]; rw [Matrix.mul_assoc U, Matrix.trace_mul_comm U, Matrix.mul_assoc]
        _ = ∑ i : κ, max (-hX.eigenvalues i) (0 : ℝ) := by
            rw [hUU, Matrix.mul_one, Matrix.trace_diagonal, Complex.re_sum]; simp
    have hsum_abs : P.trace.re + Q.trace.re = ∑ i : κ, |hX.eigenvalues i| := by
      rw [htrP, htrQ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases le_total 0 (hX.eigenvalues i) with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
      (fun _ => (1 : ℝ)) (fun i => |hX.eigenvalues i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    have hsq : (∑ i : κ, |hX.eigenvalues i|) ^ 2 ≤ (Real.sqrt (Fintype.card κ) * frobNorm X) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), frobNorm_sq,
        frobNormSq_hermitian_eq_sum_eigenvalues_sq hX]
      exact hcs
    have hnn : 0 ≤ Real.sqrt (Fintype.card κ) * frobNorm X :=
      mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg X)
    rw [hsum_abs]
    nlinarith [sq_nonneg ((∑ i : κ, |hX.eigenvalues i|) - Real.sqrt (Fintype.card κ) * frobNorm X)]
  exact ⟨P, Q, hP, hQ, hdiff, htr⟩

/-- Column-norm bound for `TraceNormLE` (used by `drift80.py` for `D = 3072`):
for any Hermitian `X`, `‖X‖_1 ≤ ∑_j ‖col_j(X)‖_2`. -/
theorem traceNormLE_of_sum_colNorm {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix κ κ ℂ} (hX : X.IsHermitian) :
    TraceNormLE X (∑ j : κ, Real.sqrt (∑ i : κ, ‖X i j‖ ^ 2)) := by
  let colA (j : κ) : Matrix Unit κ ℂ := Matrix.of fun _ i => star (X i j)
  let colB (j : κ) : Matrix Unit κ ℂ := Matrix.of fun _ i => if i = j then (1 : ℂ) else 0
  have hdecomp : X = ∑ j : κ, ((1 / 2 : ℝ) : ℂ) • ((colA j)ᴴ * colB j + (colB j)ᴴ * colA j) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, colA, colB, Matrix.of_apply, Fintype.sum_unique, smul_eq_mul,
      star_star, mul_add]
    have h1 : (∑ j : κ, ((1 / 2 : ℝ) : ℂ) * (X a j * (if b = j then 1 else 0))) =
        ((1 / 2 : ℝ) : ℂ) * X a b := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact (h (Finset.mem_univ b)).elim
    have h2 : (∑ j : κ, ((1 / 2 : ℝ) : ℂ) * (star (if a = j then (1 : ℂ) else 0) * star (X b j))) =
        ((1 / 2 : ℝ) : ℂ) * star (X b a) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact (h (Finset.mem_univ a)).elim
    rw [Finset.sum_add_distrib, h1, h2]
    have hab : star (X b a) = X a b := by
      have h := congrFun (congrFun hX.eq a) b
      simpa [Matrix.conjTranspose_apply] using h
    rw [hab]
    push_cast
    ring
  have hterm (j : κ) :
      TraceNormLE (((1 / 2 : ℝ) : ℂ) • ((colA j)ᴴ * colB j + (colB j)ᴴ * colA j))
        (Real.sqrt (∑ i : κ, ‖X i j‖ ^ 2)) := by
    rcases traceNormLE_conjTranspose_mul_add (colA j) (colB j) with ⟨P, Q, hP, hQ, hPQ, htr⟩
    have hfA : frobNorm (colA j) = Real.sqrt (∑ i : κ, ‖X i j‖ ^ 2) := by
      unfold frobNorm frobNormSq
      congr 1
      simp [colA]
    have hfB : frobNorm (colB j) = 1 := by
      unfold frobNorm frobNormSq
      have hsum : (∑ _u : Unit, ∑ i : κ, ‖colB j _u i‖ ^ 2) = 1 := by
        simp only [Fintype.sum_unique, colB, Matrix.of_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hsum, Real.sqrt_one]
    refine ⟨((1 / 2 : ℝ) : ℂ) • P, ((1 / 2 : ℝ) : ℂ) • Q, ?_, ?_, ?_, ?_⟩
    · have h1 : (1 / 2 : ℝ) • P = ((1 / 2 : ℝ) : ℂ) • P := by ext a b; simp
      rw [← h1]; exact hP.smul (by norm_num)
    · have h1 : (1 / 2 : ℝ) • Q = ((1 / 2 : ℝ) : ℂ) • Q := by ext a b; simp
      rw [← h1]; exact hQ.smul (by norm_num)
    · rw [hPQ, smul_sub]
    · simp only [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rw [hfA, hfB] at htr
      linarith
  have hsum_tr : ∀ s : Finset κ,
      TraceNormLE (∑ j ∈ s, ((1 / 2 : ℝ) : ℂ) • ((colA j)ᴴ * colB j + (colB j)ᴴ * colA j))
        (∑ j ∈ s, Real.sqrt (∑ i : κ, ‖X i j‖ ^ 2)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0, 0, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, by simp, by simp⟩
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      rcases hterm j with ⟨P₁, Q₁, hP₁, hQ₁, heq₁, htr₁⟩
      rcases ih with ⟨P₂, Q₂, hP₂, hQ₂, heq₂, htr₂⟩
      refine ⟨P₁ + P₂, Q₁ + Q₂, hP₁.add hP₂, hQ₁.add hQ₂, ?_, ?_⟩
      · rw [heq₁, heq₂]; abel
      · rw [Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re]; linarith
  exact hdecomp.symm ▸ hsum_tr Finset.univ

/-! ### Step 1: Polar normalization of rounded tensors and unitary seam gate -/

/-- Elementary scalar bound (Part 2, Step 1.1): `|(1 + r)^{-1/2} - 1| ≤ (1/2) |r| (1 + |r|)` for `|r| ≤ 1/10`. -/
theorem inv_sqrt_one_add_sub_one_le {r : ℝ} (hr : |r| ≤ 1 / 10) :
    |(1 + r) ^ (-(1 / 2 : ℝ)) - 1| ≤ (1 / 2) * |r| * (1 + |r|) := by
  have h1r : 9 / 10 ≤ 1 + r := by linarith [(abs_le.mp hr).1]
  have h1r_pos : 0 < 1 + r := by linarith
  let t : ℝ := (Real.sqrt (1 + r))⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr h1r_pos)
  have ht_eq : (1 + r) ^ (-(1 / 2 : ℝ)) = t := by
    rw [Real.rpow_neg h1r_pos.le, ← Real.sqrt_eq_rpow]
  rw [ht_eq]
  have ht2 : t ^ 2 = (1 + r)⁻¹ := by
    simp only [t, inv_pow, Real.sq_sqrt h1r_pos.le]
  have hdiff : t - 1 = -r / ((1 + r) * (t + 1)) := by
    have hne : (1 + r) * (t + 1) ≠ 0 := mul_ne_zero h1r_pos.ne' (by linarith)
    field_simp [hne]
    have hsq : t ^ 2 * (1 + r) = 1 := by rw [ht2, inv_mul_cancel₀ h1r_pos.ne']
    nlinarith
  rw [hdiff, abs_div, abs_neg, abs_of_pos (mul_pos h1r_pos (by linarith))]
  rw [div_le_iff₀ (mul_pos h1r_pos (by linarith))]
  have h2le : 2 ≤ (1 + |r|) * ((1 + r) * (t + 1)) := by
    rcases le_or_gt 0 r with hr0 | hr0
    · rw [abs_of_nonneg hr0]
      have hr_le : r ≤ 1 / 10 := (abs_le.mp hr).2
      have ht_ge : 1 - r / 2 ≤ t := by
        have hsq : (1 - r / 2) ^ 2 * (1 + r) ≤ 1 := by nlinarith [sq_nonneg r]
        have h1 : (1 - r / 2) ^ 2 ≤ t ^ 2 := by
          rw [ht2, ← one_div, le_div_iff₀ h1r_pos]
          exact hsq
        nlinarith [ht_pos]
      nlinarith [sq_nonneg r]
    · rw [abs_of_neg hr0]
      have hs_le : -r ≤ 1 / 10 := by linarith [(abs_le.mp hr).1]
      have ht_ge : 1 + (-r) / 2 ≤ t := by
        have hsq : (1 + (-r) / 2) ^ 2 * (1 + r) ≤ 1 := by
          have : 0 ≤ (-r) ^ 3 := pow_nonneg (by linarith) 3
          nlinarith [sq_nonneg r]
        have h1 : (1 + (-r) / 2) ^ 2 ≤ t ^ 2 := by
          rw [ht2, ← one_div, le_div_iff₀ h1r_pos]
          exact hsq
        nlinarith [ht_pos]
      have hprod : (1 + -r) * (1 + r) = 1 - r ^ 2 := by ring
      have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith [sq_nonneg r]
      have hstep : (1 - r ^ 2) * (2 + (-r) / 2) ≤ (1 + -r) * ((1 + r) * (t + 1)) := by
        rw [← mul_assoc, hprod]
        exact mul_le_mul_of_nonneg_left (by linarith) h1r2
      have hpoly : 2 ≤ (1 - r ^ 2) * (2 + (-r) / 2) := by
        have hr3 : 0 ≤ (-r) * r ^ 2 := mul_nonneg (by linarith) (sq_nonneg r)
        nlinarith [sq_nonneg r]
      linarith
  nlinarith [abs_nonneg r]

/-- Elementary scalar bound (Part 2, Step 2.2 & Step 3): `|√(1 + r) - 1| ≤ 0.51 |r|` for `|r| ≤ 1/50`. -/
theorem sqrt_one_add_sub_one_le {r : ℝ} (hr : |r| ≤ 1 / 50) :
    |Real.sqrt (1 + r) - 1| ≤ 0.51 * |r| := by
  have h1r : 49 / 50 ≤ 1 + r := by linarith [(abs_le.mp hr).1]
  have h1r_pos : 0 < 1 + r := by linarith
  have hsq_ge : 0.98 ≤ Real.sqrt (1 + r) := by
    have : (0.98 : ℝ) ^ 2 ≤ 1 + r := by linarith
    calc (0.98 : ℝ) = Real.sqrt ((0.98 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 + r) := Real.sqrt_le_sqrt this
  have hdiff : Real.sqrt (1 + r) - 1 = r / (Real.sqrt (1 + r) + 1) := by
    have hne : Real.sqrt (1 + r) + 1 ≠ 0 := by linarith
    field_simp [hne]
    nlinarith [Real.sq_sqrt h1r_pos.le]
  rw [hdiff, abs_div, abs_of_pos (by linarith : 0 < Real.sqrt (1 + r) + 1)]
  rw [div_le_iff₀ (by linarith : 0 < Real.sqrt (1 + r) + 1)]
  nlinarith [abs_nonneg r]

/-- Polar correction `T = (1 + R)^{-1/2}` and its inverse `Tinv = (1 + R)^{1/2}` for a Hermitian
matrix `R` with `‖R‖_F ≤ β ≤ 1/50`. -/
theorem exists_polar_sqrt {κ : Type u} [Fintype κ] [DecidableEq κ]
    {R : Matrix κ κ ℂ} (hR : R.IsHermitian) {β : ℝ} (hβ : frobNorm R ≤ β) (hβ50 : β ≤ 1 / 50) :
    ∃ (T Tinv : Matrix κ κ ℂ),
      T.IsHermitian ∧ Tinv.IsHermitian ∧
      T * (1 + R) * T = 1 ∧
      Tinv * T = 1 ∧ T * Tinv = 1 ∧
      OpNormLE (Tinv - 1) (0.51 * β) ∧
      (∀ (Y : Matrix κ κ ℂ),
        frobNorm ((T - 1) * Y) ≤ (1 / 2) * (1 + β) * frobNorm (R * Y)) := by
  let U : Matrix κ κ ℂ := hR.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hR.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hR.eigenvectorUnitary
  have hReq : R = U * Matrix.diagonal (fun i => (hR.eigenvalues i : ℂ)) * Uᴴ := hermitian_spectral_eq hR
  have hβ0 : 0 ≤ β := (frobNorm_nonneg R).trans hβ
  have heig_le (i : κ) : |hR.eigenvalues i| ≤ β :=
    (abs_eigenvalue_le_frobNorm hR i).trans hβ
  have hpos (i : κ) : 0 < 1 + hR.eigenvalues i := by linarith [(abs_le.mp (heig_le i)).1]
  let dT : κ → ℂ := fun i => (((1 + hR.eigenvalues i) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  let dTi : κ → ℂ := fun i => (Real.sqrt (1 + hR.eigenvalues i) : ℂ)
  let T : Matrix κ κ ℂ := U * Matrix.diagonal dT * Uᴴ
  let Tinv : Matrix κ κ ℂ := U * Matrix.diagonal dTi * Uᴴ
  have hd_mul (i : κ) : dTi i * dT i = 1 := by
    simp only [dTi, dT]
    rw [Real.rpow_neg (hpos i).le, ← Real.sqrt_eq_rpow, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos i)).ne', Complex.ofReal_one]
  have hd_sq (i : κ) : dT i * (1 + (hR.eigenvalues i : ℂ)) * dT i = 1 := by
    simp only [dT]
    rw [Real.rpow_neg (hpos i).le, ← Real.sqrt_eq_rpow]
    have h1 : (1 + (hR.eigenvalues i : ℂ)) = ((1 + hR.eigenvalues i : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hreal : (Real.sqrt (1 + hR.eigenvalues i))⁻¹ * (1 + hR.eigenvalues i) *
        (Real.sqrt (1 + hR.eigenvalues i))⁻¹ = 1 := by
      have hs : Real.sqrt (1 + hR.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
      field_simp [hs]
      exact (Real.sq_sqrt (hpos i).le).symm
    rw [hreal, Complex.ofReal_one]
  refine ⟨T, Tinv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    simp only [T, Matrix.mul_assoc]
    congr 2; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij, dT]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    simp only [Tinv, Matrix.mul_assoc]
    congr 2; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij, dTi]
  · have h1R : 1 + R = U * Matrix.diagonal (fun i => (1 : ℂ) + (hR.eigenvalues i : ℂ)) * Uᴴ := by
      calc 1 + R
          = U * 1 * Uᴴ + U * Matrix.diagonal (fun i => (hR.eigenvalues i : ℂ)) * Uᴴ := by
            rw [Matrix.mul_one, hUU', ← hReq]
        _ = U * (1 + Matrix.diagonal (fun i => (hR.eigenvalues i : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_add, Matrix.add_mul]
        _ = _ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    calc T * (1 + R) * T
        = U * (Matrix.diagonal dT * (Uᴴ * U) *
            Matrix.diagonal (fun i => (1 : ℂ) + (hR.eigenvalues i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal dT) * Uᴴ := by
          simp only [T, h1R, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dT * Matrix.diagonal (fun i => (1 : ℂ) + (hR.eigenvalues i : ℂ)) *
            Matrix.diagonal dT) * Uᴴ := by rw [hUU, Matrix.mul_one, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simpa [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using hd_sq i
          · simp [Matrix.diagonal, Matrix.one_apply_ne hij, hij]
      _ = 1 := by rw [Matrix.mul_one, hUU']
  · calc Tinv * T
        = U * (Matrix.diagonal dTi * (Uᴴ * U) * Matrix.diagonal dT) * Uᴴ := by
          simp only [Tinv, T, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dTi * Matrix.diagonal dT) * Uᴴ := by rw [hUU, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simpa [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using hd_mul i
          · simp [Matrix.diagonal, Matrix.one_apply_ne hij, hij]
      _ = 1 := by rw [Matrix.mul_one, hUU']
  · calc T * Tinv
        = U * (Matrix.diagonal dT * (Uᴴ * U) * Matrix.diagonal dTi) * Uᴴ := by
          simp only [Tinv, T, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dT * Matrix.diagonal dTi) * Uᴴ := by rw [hUU, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simpa [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_comm (dT i)] using hd_mul i
          · simp [Matrix.diagonal, Matrix.one_apply_ne hij, hij]
      _ = 1 := by rw [Matrix.mul_one, hUU']
  · have hdiff : Tinv - 1 = U * Matrix.diagonal (fun i => dTi i - 1) * Uᴴ := by
      calc Tinv - 1
          = U * Matrix.diagonal dTi * Uᴴ - U * 1 * Uᴴ := by rw [Matrix.mul_one, hUU']
        _ = U * (Matrix.diagonal dTi - 1) * Uᴴ := by simp only [Matrix.mul_sub, Matrix.sub_mul]
        _ = _ := by congr 2; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [hdiff]
    have hU1 := opNormLE_of_unitary hUU
    have hD : OpNormLE (Matrix.diagonal (fun i => dTi i - 1)) (0.51 * β) := by
      refine opNormLE_diagonal _ (by positivity) fun i => ?_
      have h1 : dTi i - 1 = ((Real.sqrt (1 + hR.eigenvalues i) - 1 : ℝ) : ℂ) := by simp [dTi]
      rw [h1, Complex.norm_real, Real.norm_eq_abs]
      exact (sqrt_one_add_sub_one_le ((heig_le i).trans hβ50)).trans
        (mul_le_mul_of_nonneg_left (heig_le i) (by norm_num))
    simpa using opNormLE_mul (opNormLE_mul hU1 hD) (opNormLE_conjTranspose hU1)
  · intro Y
    have hTm1 : T - 1 = U * Matrix.diagonal (fun i => dT i - 1) * Uᴴ := by
      calc T - 1 = U * Matrix.diagonal dT * Uᴴ - U * 1 * Uᴴ := by rw [Matrix.mul_one, hUU']
        _ = U * (Matrix.diagonal dT - 1) * Uᴴ := by simp only [Matrix.mul_sub, Matrix.sub_mul]
        _ = _ := by congr 2; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    let Z : Matrix κ κ ℂ := Uᴴ * Y
    have hLHS : frobNormSq ((T - 1) * Y) = ∑ i : κ, ∑ j : κ, ‖dT i - 1‖ ^ 2 * ‖Z i j‖ ^ 2 := by
      have hf : frobNorm ((T - 1) * Y) = frobNorm (Matrix.diagonal (fun i => dT i - 1) * Z) := by
        calc frobNorm ((T - 1) * Y)
            = frobNorm (U * (Matrix.diagonal (fun i => dT i - 1) * Z)) := by
              rw [hTm1]; simp only [Matrix.mul_assoc, Z]
          _ = frobNorm (Matrix.diagonal (fun i => dT i - 1) * Z) := frobNorm_unitary_mul hUU _
      rw [← frobNorm_sq, hf, frobNorm_sq]
      unfold frobNormSq
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.diagonal_mul, norm_mul, mul_pow]
    have hRHS : frobNormSq (R * Y) = ∑ i : κ, ∑ j : κ, |hR.eigenvalues i| ^ 2 * ‖Z i j‖ ^ 2 := by
      have hf : frobNorm (R * Y) = frobNorm (Matrix.diagonal (fun i => (hR.eigenvalues i : ℂ)) * Z) := by
        calc frobNorm (R * Y)
            = frobNorm (U * (Matrix.diagonal (fun i => (hR.eigenvalues i : ℂ)) * Z)) := by
              conv_lhs => rw [hReq]
              simp only [Matrix.mul_assoc, Z]
          _ = frobNorm (Matrix.diagonal (fun i => (hR.eigenvalues i : ℂ)) * Z) := frobNorm_unitary_mul hUU _
      rw [← frobNorm_sq, hf, frobNorm_sq]
      unfold frobNormSq
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.diagonal_mul, norm_mul, Complex.norm_real, mul_pow]
    have hsq : frobNormSq ((T - 1) * Y) ≤ ((1 / 2) * (1 + β) * frobNorm (R * Y)) ^ 2 := by
      rw [mul_pow, frobNorm_sq, hLHS, hRHS, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hsc : ‖dT i - 1‖ ≤ (1 / 2) * (1 + β) * |hR.eigenvalues i| := by
        have h1 : dT i - 1 = (((1 + hR.eigenvalues i) ^ (-(1 / 2 : ℝ)) - 1 : ℝ) : ℂ) := by
          simp [dT]
        rw [h1, Complex.norm_real, Real.norm_eq_abs]
        have h2 := inv_sqrt_one_add_sub_one_le ((heig_le i).trans (by linarith))
        have h3 : 1 + |hR.eigenvalues i| ≤ 1 + β := by linarith [heig_le i]
        nlinarith [abs_nonneg (hR.eigenvalues i)]
      have hsc2 : ‖dT i - 1‖ ^ 2 ≤ ((1 / 2) * (1 + β)) ^ 2 * |hR.eigenvalues i| ^ 2 := by
        calc ‖dT i - 1‖ ^ 2
            ≤ ((1 / 2) * (1 + β) * |hR.eigenvalues i|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsc 2
          _ = ((1 / 2) * (1 + β)) ^ 2 * |hR.eigenvalues i| ^ 2 := by ring
      have := mul_le_mul_of_nonneg_right hsc2 (sq_nonneg ‖Z i j‖)
      linarith
    calc frobNorm ((T - 1) * Y)
        = Real.sqrt (frobNormSq ((T - 1) * Y)) := rfl
      _ ≤ Real.sqrt (((1 / 2) * (1 + β) * frobNorm (R * Y)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (1 / 2) * (1 + β) * frobNorm (R * Y) :=
          Real.sqrt_sq (mul_nonneg (by linarith) (frobNorm_nonneg _))

/-- **Step 1 (Part 2 of `COMPUTER_CHECKS.md`)**: Polar normalization + drift bound. -/
theorem polar_tensor_step1 {α : Type*} {κ : Type u} [Fintype α] [Fintype κ] [DecidableEq κ]
    (Btilde : α → Matrix κ κ ℂ) (p p' : κ → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {β w t : ℝ} (hβ : frobNorm (∑ s, Btilde s * (Btilde s)ᴴ - 1) ≤ β) (hβ50 : β ≤ 1 / 50)
    (hw : frobNorm ((∑ s, Btilde s * (Btilde s)ᴴ - 1) * Matrix.diagonal (fun a => (Real.sqrt (p a) : ℂ))) ≤ w)
    (hwβ : w ≤ β)
    (ht : TraceNormLE (∑ s, (Btilde s)ᴴ * Matrix.diagonal (fun a => (p a : ℂ)) * Btilde s -
      Matrix.diagonal (fun a => (p' a : ℂ))) t) :
    ∃ (B : α → Matrix κ κ ℂ) (Tinv : Matrix κ κ ℂ),
      Tinv.IsHermitian ∧
      (∑ s, B s * (B s)ᴴ = 1) ∧
      (∀ s, Btilde s = Tinv * B s) ∧
      OpNormLE (Tinv - 1) (0.51 * β) ∧
      TraceNormLE (∑ s, (B s)ᴴ * Matrix.diagonal (fun a => (p a : ℂ)) * B s -
        Matrix.diagonal (fun a => (p' a : ℂ))) ((1 + β) * (1 + 2 * β) * w + t) := by
  let R : Matrix κ κ ℂ := ∑ s, Btilde s * (Btilde s)ᴴ - 1
  have hR_herm : R.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rcases exists_polar_sqrt hR_herm hβ hβ50 with ⟨T, Tinv, hTh, hTinvh, hTRT, hTinvT, _, hTinv_op, hKfrob⟩
  let B : α → Matrix κ κ ℂ := fun s => T * Btilde s
  have hBnorm : ∑ s, B s * (B s)ᴴ = 1 := by
    have h1 : ∑ s, B s * (B s)ᴴ = T * (1 + R) * T := by
      simp only [B, Matrix.conjTranspose_mul, hTh.eq, R]
      have : 1 + (∑ s, Btilde s * (Btilde s)ᴴ - 1) = ∑ s, Btilde s * (Btilde s)ᴴ := by abel
      rw [this, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by simp only [Matrix.mul_assoc]
    rw [h1, hTRT]
  have hBtilde : ∀ s, Btilde s = Tinv * B s := fun s => by
    simp only [B, ← Matrix.mul_assoc, hTinvT, Matrix.one_mul]
  let σ : Matrix κ κ ℂ := Matrix.diagonal (fun a => (p a : ℂ))
  let σh : Matrix κ κ ℂ := Matrix.diagonal (fun a => (Real.sqrt (p a) : ℂ))
  have hσh_herm : σh.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij, σh]
  have hσ_eq : σh * σh = σ := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, σ, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp0 i)]
    · simp [Matrix.diagonal, hij, σ]
  have hσh_frob : frobNorm σh = 1 := by
    unfold frobNorm frobNormSq
    have hsum : (∑ i : κ, ∑ j : κ, ‖σh i j‖ ^ 2) = 1 := by
      calc (∑ i : κ, ∑ j : κ, ‖σh i j‖ ^ 2)
          = ∑ i : κ, p i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · simp [σh, Matrix.diagonal, Complex.norm_real, Real.sq_sqrt (hp0 i)]
            · intro j _ hj; simp [σh, Matrix.diagonal, Ne.symm hj]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
        _ = 1 := hp1
    rw [hsum, Real.sqrt_one]
  let K : Matrix κ κ ℂ := T - 1
  have hKh : K.IsHermitian := hTh.sub Matrix.isHermitian_one
  have hβ0 : 0 ≤ β := (frobNorm_nonneg R).trans hβ
  have hw0 : 0 ≤ w := (frobNorm_nonneg _).trans hw
  have hKσh : frobNorm (K * σh) ≤ (1 / 2) * (1 + β) * w :=
    (hKfrob σh).trans (mul_le_mul_of_nonneg_left hw (by positivity))
  -- Step 1.2: `TraceNormLE (T * σ * T - σ) ((1 + 2 * β) * w)`
  have hstep12 : TraceNormLE (T * σ * T - σ) ((1 + 2 * β) * w) := by
    let A : Matrix κ κ ℂ := (K * σh)ᴴ
    have hsplit : T * σ * T - σ = (Aᴴ * σh + σhᴴ * A) + (K * σh) * (K * σh)ᴴ := by
      have hT : T = 1 + K := by simp [K]
      have hA1 : Aᴴ * σh = K * σ := by
        simp only [A, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hσ_eq]
      have hA2 : σhᴴ * A = σ * K := by
        simp only [A, Matrix.conjTranspose_mul, hKh.eq, hσh_herm.eq]
        rw [← Matrix.mul_assoc, hσ_eq]
      have hA3 : (K * σh) * (K * σh)ᴴ = K * σ * K := by
        simp only [Matrix.conjTranspose_mul, hKh.eq, hσh_herm.eq]
        calc K * σh * (σh * K) = K * (σh * σh) * K := by simp only [Matrix.mul_assoc]
          _ = K * σ * K := by rw [hσ_eq]
      rw [hT, hA1, hA2, hA3]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
      abel
    have hterm1 : TraceNormLE (Aᴴ * σh + σhᴴ * A) (2 * frobNorm (K * σh) * 1) := by
      have h := traceNormLE_conjTranspose_mul_add A σh
      rwa [show frobNorm A = frobNorm (K * σh) from frobNorm_conjTranspose (K * σh), hσh_frob] at h
    have hterm2 : TraceNormLE ((K * σh) * (K * σh)ᴴ) (frobNorm (K * σh) ^ 2) := by
      have h := traceNormLE_posSemidef (Matrix.posSemidef_self_mul_conjTranspose (K * σh))
      rwa [← frobNormSq_eq_trace_mul_conjTranspose, ← frobNorm_sq] at h
    rcases hterm1 with ⟨P₁, Q₁, hP₁, hQ₁, heq₁, htr₁⟩
    rcases hterm2 with ⟨P₂, Q₂, hP₂, hQ₂, heq₂, htr₂⟩
    refine ⟨P₁ + P₂, Q₁ + Q₂, hP₁.add hP₂, hQ₁.add hQ₂, ?_, ?_⟩
    · rw [hsplit, heq₁, heq₂]; abel
    · rw [Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re]
      have hsq : frobNorm (K * σh) ^ 2 ≤ ((1 / 2) * (1 + β) * w) ^ 2 :=
        pow_le_pow_left₀ (frobNorm_nonneg _) hKσh 2
      have hquad : 2 * ((1 / 2) * (1 + β) * w) + ((1 / 2) * (1 + β) * w) ^ 2 ≤ (1 + 2 * β) * w := by
        have hsmall : (1 / 4) * (1 + β) ^ 2 * w ≤ β := by
          have : (1 + β) ^ 2 ≤ 4 := by nlinarith
          nlinarith
        nlinarith
      linarith
  -- Step 1.3: `X ↦ ∑_s Btilde_sᴴ X Btilde_s` scales `TraceNormLE` by at most `1 + β`.
  have hstep13 : TraceNormLE (∑ s, (Btilde s)ᴴ * (T * σ * T - σ) * Btilde s)
      ((1 + β) * ((1 + 2 * β) * w)) := by
    rcases hstep12 with ⟨P, Q, hP, hQ, hPQ, htr⟩
    have hscale (M : Matrix κ κ ℂ) (hM : M.PosSemidef) :
        (∑ s, (Btilde s)ᴴ * M * Btilde s).trace.re ≤ (1 + β) * M.trace.re := by
      have htrM : (∑ s, (Btilde s)ᴴ * M * Btilde s).trace = (M * (1 + R)).trace := by
        rw [Matrix.trace_sum]
        have h1 (s : α) : ((Btilde s)ᴴ * M * Btilde s).trace = (M * (Btilde s * (Btilde s)ᴴ)).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
        simp_rw [h1, ← Matrix.trace_sum, ← Finset.mul_sum]
        congr 2; simp [R]
      rw [htrM]
      have hdiff_psd : (((1 + β : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (1 + R)).PosSemidef := by
        have heq : (((1 + β : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (1 + R)) = (β : ℂ) • 1 - R := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [heq]
        let U : Matrix κ κ ℂ := hR_herm.eigenvectorUnitary
        have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hR_herm.eigenvectorUnitary
        have hReq : R = U * Matrix.diagonal (fun i => (hR_herm.eigenvalues i : ℂ)) * Uᴴ :=
          hermitian_spectral_eq hR_herm
        have hmat : (β : ℂ) • (1 : Matrix κ κ ℂ) - R =
            U * Matrix.diagonal (fun i => ((β - hR_herm.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
          calc (β : ℂ) • 1 - R
              = U * ((β : ℂ) • 1) * Uᴴ - U * Matrix.diagonal (fun i => (hR_herm.eigenvalues i : ℂ)) * Uᴴ := by
                rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU', ← hReq]
            _ = U * ((β : ℂ) • 1 - Matrix.diagonal (fun i => (hR_herm.eigenvalues i : ℂ))) * Uᴴ := by
                simp only [Matrix.mul_sub, Matrix.sub_mul]
            _ = _ := by
                congr 2; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
        rw [hmat]
        have hD : (Matrix.diagonal (fun i => ((β - hR_herm.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
          refine Matrix.PosSemidef.diagonal fun i => ?_
          rw [Complex.le_def]; simp only [Pi.zero_apply, Complex.zero_re, Complex.zero_im,
            Complex.ofReal_re, Complex.ofReal_im]
          refine ⟨?_, trivial⟩
          have hle : |hR_herm.eigenvalues i| ≤ β := (abs_eigenvalue_le_frobNorm hR_herm i).trans hβ
          linarith [(abs_le.mp hle).2]
        simpa [Matrix.conjTranspose_conjTranspose] using hD.mul_mul_conjTranspose_same U
      have htr_nonneg : 0 ≤ (M * ((((1 + β : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)) - (1 + R))).trace.re := by
        obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
        rw [Matrix.star_eq_conjTranspose] at hC
        have hpsd : (C * ((((1 + β : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)) - (1 + R)) * Cᴴ).PosSemidef := by
          simpa [Matrix.conjTranspose_conjTranspose] using hdiff_psd.mul_mul_conjTranspose_same C
        have htr_eq : (M * ((((1 + β : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)) - (1 + R))).trace =
            (C * ((((1 + β : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)) - (1 + R)) * Cᴴ).trace := by
          rw [hC, Matrix.mul_assoc, Matrix.trace_mul_comm Cᴴ, Matrix.mul_assoc]
        rw [htr_eq]
        exact (Complex.le_def.mp hpsd.trace_nonneg).1
      have htr_re : (M * ((((1 + β : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)) - (1 + R))).trace.re =
          (1 + β) * M.trace.re - (M * (1 + R)).trace.re := by
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
          smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      linarith
    refine ⟨∑ s, (Btilde s)ᴴ * P * Btilde s, ∑ s, (Btilde s)ᴴ * Q * Btilde s,
      Matrix.posSemidef_sum _ fun s _ => hP.conjTranspose_mul_mul_same (Btilde s),
      Matrix.posSemidef_sum _ fun s _ => hQ.conjTranspose_mul_mul_same (Btilde s), ?_, ?_⟩
    · simp only [hPQ, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
    · have h1 := hscale P hP
      have h2 := hscale Q hQ
      nlinarith
  -- Step 1.4: combine `hstep13` and `ht`
  refine ⟨B, Tinv, hTinvh, hBnorm, hBtilde, hTinv_op, ?_⟩
  rcases hstep13 with ⟨P₁, Q₁, hP₁, hQ₁, heq₁, htr₁⟩
  rcases ht with ⟨P₂, Q₂, hP₂, hQ₂, heq₂, htr₂⟩
  refine ⟨P₁ + P₂, Q₁ + Q₂, hP₁.add hP₂, hQ₁.add hQ₂, ?_, ?_⟩
  · have hsplit : ∑ s, (B s)ᴴ * σ * B s - Matrix.diagonal (fun a => (p' a : ℂ)) =
        (∑ s, (Btilde s)ᴴ * (T * σ * T - σ) * Btilde s) +
          (∑ s, (Btilde s)ᴴ * σ * Btilde s - Matrix.diagonal (fun a => (p' a : ℂ))) := by
      have hB_tr : ∑ s, (B s)ᴴ * σ * B s = ∑ s, (Btilde s)ᴴ * (T * σ * T) * Btilde s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [B, Matrix.conjTranspose_mul, hTh.eq, Matrix.mul_assoc]
      rw [hB_tr]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
      abel
    rw [hsplit, heq₁, heq₂]
    abel
  · rw [Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re]
    linarith

/-- Polar unitarization of a rounded seam gate `Gtilde` with `‖Gtildeᴴ Gtilde - 1‖_F ≤ d ≤ 1/50`. -/
theorem polar_gate_unitary {κ : Type u} [Fintype κ] [DecidableEq κ]
    (Gtilde : Matrix κ κ ℂ) {d : ℝ} (hd : frobNorm (Gtildeᴴ * Gtilde - 1) ≤ d) (hd50 : d ≤ 1 / 50) :
    ∃ G : Matrix κ κ ℂ, Gᴴ * G = 1 ∧ OpNormLE (Gtilde - G) (0.51 * d) := by
  let R : Matrix κ κ ℂ := Gtildeᴴ * Gtilde - 1
  have hR_herm : R.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rcases exists_polar_sqrt hR_herm hd hd50 with ⟨S, Sinv, hSh, _, hSRS, _, hSSinv, hSinv_op, _⟩
  let G : Matrix κ κ ℂ := Gtilde * S
  have hGunit : Gᴴ * G = 1 := by
    calc Gᴴ * G = S * (Gtildeᴴ * Gtilde) * S := by
          simp only [G, Matrix.conjTranspose_mul, hSh.eq, Matrix.mul_assoc]
      _ = S * (1 + R) * S := by congr 2; simp [R]
      _ = 1 := hSRS
  have hdiff : Gtilde - G = G * (Sinv - 1) := by
    simp only [G, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, hSSinv]
  refine ⟨G, hGunit, ?_⟩
  rw [hdiff]
  simpa using opNormLE_mul (opNormLE_of_unitary hGunit) hSinv_op

/-- Weighted defect is bounded by the unweighted defect: `‖R σ^{1/2}‖_F ≤ ‖R‖_F` whenever `p` is a
probability vector (`0 ≤ p a`, `∑ p a = 1`). -/
theorem frobNorm_mul_sqrt_diag_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (R : Matrix κ κ ℂ) (p : κ → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    frobNorm (R * Matrix.diagonal (fun a => (Real.sqrt (p a) : ℂ))) ≤ frobNorm R := by
  have hD : OpNormLE (Matrix.diagonal (fun a => (Real.sqrt (p a) : ℂ))) 1 := by
    refine opNormLE_diagonal _ zero_le_one fun a => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hpa : p a ≤ 1 := by
      rw [← hp1]
      exact Finset.single_le_sum (fun b _ => hp0 b) (Finset.mem_univ a)
    calc Real.sqrt (p a) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hpa
      _ = 1 := Real.sqrt_one
  simpa using frobNorm_mul_le_of_opNormLE_right R hD

end MatrixNorms

end J1J2NeelLRO
