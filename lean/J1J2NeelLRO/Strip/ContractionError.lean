-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import J1J2NeelLRO.Strip.MatrixNorms
public import J1J2NeelLRO.Strip.Cell

/-!
# Part 2, Step 2 & Step 3 foundations: Contraction error propagation and Kronecker bounds

This module proves:
1. Exact vs. rounded left/right MPS contraction steps along a strip (`leftStep`, `rightStep`,
   `IsRoundedLeftStep`, `IsRoundedRightStep`), showing that one step costs at most
   `e₁ = 6 * β + 3 * D * (1 + Nat.sqrt D) * u` and `k_L + k_R ≤ 60` steps plus the final rounded
   pairing yield entrywise error at most `ε = 183 * e₁ + D^2 * u`.
2. Connection between exact left/right contractions and the reduced density matrix of a single
   matrix-product strip.
3. Entrywise-to-trace-norm conversion (`n^{3/2} ε`: `8ε, 64ε, 182ε, 4096ε` for 2, 4, 5, 8 sites)
   and two-strip Kronecker product trace-norm error bounds (`192ε, 546ε, 12288ε`).
4. Gate perturbation bound (`12 d`) for one or two seam gates acting on an operator of norm `≤ 3/4`.
-/

@[expose] public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

open MatrixNorms

/-! ### Exact and rounded contraction steps (Part 2, Step 2; `SiteAction` and rounded step predicates are in `Defs.lean`) -/

/-- Exact left contraction step at site `i`. -/
def leftStep {D : ℕ} (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) (i : Fin 24)
    (act : SiteAction) (X : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  match act with
  | some (a, b) => (B i a)ᴴ * X * B i b
  | none => ∑ s, (B i s)ᴴ * X * B i s

/-- Exact right contraction step at site `i` (adjoint to `leftStep`). -/
def rightStep {D : ℕ} (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) (i : Fin 24)
    (act : SiteAction) (Z : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  match act with
  | some (a, b) => B i b * Z * (B i a)ᴴ
  | none => ∑ s, B i s * Z * (B i s)ᴴ

theorem trace_leftStep_mul {D : ℕ} (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ)
    (i : Fin 24) (act : SiteAction) (X Z : Matrix (Fin D) (Fin D) ℂ) :
    (leftStep B i act X * Z).trace = (X * rightStep B i act Z).trace := by
  cases act with
  | none =>
    simp only [leftStep, rightStep, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_assoc (B i s)ᴴ, Matrix.mul_assoc (B i s)ᴴ, Matrix.trace_mul_comm (B i s)ᴴ]
    simp only [Matrix.mul_assoc]
  | some ab =>
    rcases ab with ⟨a, b⟩
    simp only [leftStep, rightStep]
    rw [Matrix.mul_assoc (B i a)ᴴ, Matrix.mul_assoc (B i a)ᴴ, Matrix.trace_mul_comm (B i a)ᴴ]
    simp only [Matrix.mul_assoc]

theorem leftStep_add {D : ℕ} (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ)
    (i : Fin 24) (act : SiteAction) (X Y : Matrix (Fin D) (Fin D) ℂ) :
    leftStep B i act (X + Y) = leftStep B i act X + leftStep B i act Y := by
  cases act with
  | none => simp only [leftStep, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  | some ab => simp only [leftStep, Matrix.mul_add, Matrix.add_mul]

theorem leftStep_sub {D : ℕ} (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ)
    (i : Fin 24) (act : SiteAction) (X Y : Matrix (Fin D) (Fin D) ℂ) :
    leftStep B i act (X - Y) = leftStep B i act X - leftStep B i act Y := by
  cases act with
  | none => simp only [leftStep, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
  | some ab => simp only [leftStep, Matrix.mul_sub, Matrix.sub_mul]

theorem rightStep_sub {D : ℕ} (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ)
    (i : Fin 24) (act : SiteAction) (Z W : Matrix (Fin D) (Fin D) ℂ) :
    rightStep B i act (Z - W) = rightStep B i act Z - rightStep B i act W := by
  cases act with
  | none => simp only [rightStep, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
  | some ab => simp only [rightStep, Matrix.mul_sub, Matrix.sub_mul]

/-- Step 2.1 (left): exact left step does not increase trace norm. -/
theorem dualTraceNormLE_leftStep_exact {D : ℕ} {B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1) (i : Fin 24) (act : SiteAction)
    {X : Matrix (Fin D) (Fin D) ℂ} {c : ℝ} (hX : DualTraceNormLE X c) :
    DualTraceNormLE (leftStep B i act X) c := by
  cases act with
  | none => exact dualTraceNormLE_leftTraceStep (hB i) hX
  | some ab => exact dualTraceNormLE_leftStep (hB i) ab.1 ab.2 hX

/-- Step 2.1 (right): exact right step does not increase operator norm. -/
theorem opNormLE_rightStep_exact {D : ℕ} {B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1) (i : Fin 24) (act : SiteAction)
    {Z : Matrix (Fin D) (Fin D) ℂ} {c : ℝ} (hZ : OpNormLE Z c) :
    OpNormLE (rightStep B i act Z) c := by
  cases act with
  | none => exact opNormLE_sum_rightStep (hB i) hZ
  | some ab => exact opNormLE_open_rightStep (hB i) ab.2 ab.1 hZ

theorem isRoundedProd_conjTranspose {D : ℕ} {u : ℝ} {A B C : Matrix (Fin D) (Fin D) ℂ}
    (h : IsRoundedProd u A B C) : IsRoundedProd u Bᴴ Aᴴ Cᴴ := by
  intro i j
  have hct : Cᴴ i j - (Bᴴ * Aᴴ) i j = starRingEnd ℂ (C j i - (A * B) j i) := by
    rw [← Matrix.conjTranspose_mul, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      map_sub]
    rfl
  rw [hct, Complex.norm_conj]
  exact h j i

theorem isRoundedProd_transpose {D : ℕ} {u : ℝ} {A B C : Matrix (Fin D) (Fin D) ℂ}
    (h : IsRoundedProd u A B C) : IsRoundedProd u Bᵀ Aᵀ Cᵀ := by
  intro i j
  have htr : Cᵀ i j - (Bᵀ * Aᵀ) i j = C j i - (A * B) j i := by
    rw [← Matrix.transpose_mul, Matrix.transpose_apply, Matrix.transpose_apply]
  rw [htr]
  exact h j i

theorem isRoundedTripleProd_conjTranspose {D : ℕ} {u : ℝ} {A X B C : Matrix (Fin D) (Fin D) ℂ}
    (h : IsRoundedTripleProd u A X B C) : IsRoundedTripleProd u Bᴴ Xᴴ Aᴴ Cᴴ := by
  rcases h with ⟨Y, h1, h2⟩ | ⟨Y, h1, h2⟩
  · exact Or.inr ⟨Yᴴ, isRoundedProd_conjTranspose h1, isRoundedProd_conjTranspose h2⟩
  · exact Or.inl ⟨Yᴴ, isRoundedProd_conjTranspose h1, isRoundedProd_conjTranspose h2⟩

theorem isRoundedTripleProd_transpose {D : ℕ} {u : ℝ} {A X B C : Matrix (Fin D) (Fin D) ℂ}
    (h : IsRoundedTripleProd u A X B C) : IsRoundedTripleProd u Bᵀ Xᵀ Aᵀ Cᵀ := by
  rcases h with ⟨Y, h1, h2⟩ | ⟨Y, h1, h2⟩
  · exact Or.inr ⟨Yᵀ, isRoundedProd_transpose h1, isRoundedProd_transpose h2⟩
  · exact Or.inl ⟨Yᵀ, isRoundedProd_transpose h1, isRoundedProd_transpose h2⟩

theorem isRoundedLeftStep_conjTranspose {D : ℕ}
    {Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ} {u : ℝ}
    (i : Fin 24) (act : SiteAction) {X X' : Matrix (Fin D) (Fin D) ℂ}
    (h : IsRoundedLeftStep Btilde u i act X X') :
    IsRoundedLeftStep Btilde u i (act.map Prod.swap) Xᴴ X'ᴴ := by
  cases act with
  | some ab =>
    simpa [IsRoundedLeftStep, Matrix.conjTranspose_conjTranspose] using
      isRoundedTripleProd_conjTranspose h
  | none =>
    rcases h with ⟨Z, hZ, rfl⟩
    refine ⟨fun s => (Z s)ᴴ, fun s => ?_, ?_⟩
    · simpa [Matrix.conjTranspose_conjTranspose] using isRoundedTripleProd_conjTranspose (hZ s)
    · rw [Fintype.sum_bool, Fintype.sum_bool, Matrix.conjTranspose_add]

theorem isRoundedRightStep_conjTranspose {D : ℕ}
    {Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ} {u : ℝ}
    (i : Fin 24) (act : SiteAction) {Z Z' : Matrix (Fin D) (Fin D) ℂ}
    (h : IsRoundedRightStep Btilde u i act Z Z') :
    IsRoundedRightStep Btilde u i (act.map Prod.swap) Zᴴ Z'ᴴ := by
  cases act with
  | some ab =>
    simpa [IsRoundedRightStep, Matrix.conjTranspose_conjTranspose] using
      isRoundedTripleProd_conjTranspose h
  | none =>
    rcases h with ⟨W, hW, rfl⟩
    refine ⟨fun s => (W s)ᴴ, fun s => ?_, ?_⟩
    · simpa [Matrix.conjTranspose_conjTranspose] using isRoundedTripleProd_conjTranspose (hW s)
    · rw [Fintype.sum_bool, Fintype.sum_bool, Matrix.conjTranspose_add]

theorem isRoundedLeftStep_transpose {D : ℕ}
    {Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ} {u : ℝ}
    (hreal : ∀ i s, (Btilde i s)ᴴ = (Btilde i s)ᵀ)
    (i : Fin 24) (act : SiteAction) {X X' : Matrix (Fin D) (Fin D) ℂ}
    (h : IsRoundedLeftStep Btilde u i act X X') :
    IsRoundedLeftStep Btilde u i (act.map Prod.swap) Xᵀ X'ᵀ := by
  cases act with
  | some ab =>
    have h1 := isRoundedTripleProd_transpose h
    simpa [IsRoundedLeftStep, hreal, Matrix.transpose_transpose] using h1
  | none =>
    rcases h with ⟨Z, hZ, rfl⟩
    refine ⟨fun s => (Z s)ᵀ, fun s => ?_, ?_⟩
    · have h1 := isRoundedTripleProd_transpose (hZ s)
      simpa [hreal, Matrix.transpose_transpose] using h1
    · rw [Fintype.sum_bool, Fintype.sum_bool, Matrix.transpose_add]

theorem isRoundedRightStep_transpose {D : ℕ}
    {Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ} {u : ℝ}
    (hreal : ∀ i s, (Btilde i s)ᴴ = (Btilde i s)ᵀ)
    (i : Fin 24) (act : SiteAction) {Z Z' : Matrix (Fin D) (Fin D) ℂ}
    (h : IsRoundedRightStep Btilde u i act Z Z') :
    IsRoundedRightStep Btilde u i (act.map Prod.swap) Zᵀ Z'ᵀ := by
  cases act with
  | some ab =>
    have h1 := isRoundedTripleProd_transpose h
    simpa [IsRoundedRightStep, hreal, Matrix.transpose_transpose] using h1
  | none =>
    rcases h with ⟨W, hW, rfl⟩
    refine ⟨fun s => (W s)ᵀ, fun s => ?_, ?_⟩
    · have h1 := isRoundedTripleProd_transpose (hW s)
      simpa [hreal, Matrix.transpose_transpose] using h1
    · rw [Fintype.sum_bool, Fintype.sum_bool, Matrix.transpose_add]

/-- Step 2.2 (left): replacing `B` by `Btilde = Tinv * B` in one left step costs at most `1.03 β ‖X‖_1`. -/
theorem dualTraceNormLE_leftStep_tilde_sub {D : ℕ}
    {B Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}
    {Tinv : Fin 24 → Matrix (Fin D) (Fin D) ℂ} {β : ℝ}
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1)
    (hTinv_herm : ∀ i, (Tinv i).IsHermitian)
    (hBtilde : ∀ i s, Btilde i s = Tinv i * B i s)
    (hTinv_op : ∀ i, OpNormLE (Tinv i - 1) (0.51 * β))
    (hβ0 : 0 ≤ β) (hβ50 : β ≤ 1 / 50)
    (i : Fin 24) (act : SiteAction) {X : Matrix (Fin D) (Fin D) ℂ} {M : ℝ}
    (hX : DualTraceNormLE X M) :
    DualTraceNormLE (leftStep Btilde i act X - leftStep B i act X) (1.03 * β * M) := by
  let Δ := Tinv i - 1
  have hΔ : OpNormLE Δ (0.51 * β) := hTinv_op i
  have hTinv_eq : Tinv i = 1 + Δ := by simp [Δ]
  have hfac : leftStep Btilde i act X - leftStep B i act X =
      leftStep B i act (Δ * X + X * Δ + Δ * X * Δ) := by
    have hpair (a b : Bool) : (Btilde i a)ᴴ * X * Btilde i b - (B i a)ᴴ * X * B i b =
        (B i a)ᴴ * (Δ * X + X * Δ + Δ * X * Δ) * B i b := by
      rw [hBtilde i a, hBtilde i b, Matrix.conjTranspose_mul, (hTinv_herm i).eq, hTinv_eq]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    cases act with
    | some ab => exact hpair ab.1 ab.2
    | none =>
      simp only [leftStep, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => hpair s s
  rw [hfac]
  apply dualTraceNormLE_leftStep_exact hB i act
  have h1 : DualTraceNormLE (Δ * X) (0.51 * β * M) := by
    simpa using dualTraceNormLE_mul_left_right hΔ hX opNormLE_one
  have h2 : DualTraceNormLE (X * Δ) (0.51 * β * M) := by
    simpa [mul_comm] using dualTraceNormLE_mul_left_right opNormLE_one hX hΔ
  have h3 : DualTraceNormLE (Δ * X * Δ) ((0.51 * β) * (0.51 * β) * M) :=
    dualTraceNormLE_mul_left_right hΔ hX hΔ
  have hsum := dualTraceNormLE_add (dualTraceNormLE_add h1 h2) h3
  refine dualTraceNormLE_mono hsum ?_
  have hM0 : 0 ≤ M := hX.1
  nlinarith [mul_nonneg hβ0 hM0, mul_le_mul_of_nonneg_right hβ50 (mul_nonneg hβ0 hM0)]

/-- Step 2.2 (right): replacing `B` by `Btilde = Tinv * B` in one right step costs at most `1.03 β ‖Z‖_op`. -/
theorem opNormLE_rightStep_tilde_sub {D : ℕ}
    {B Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}
    {Tinv : Fin 24 → Matrix (Fin D) (Fin D) ℂ} {β : ℝ}
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1)
    (hTinv_herm : ∀ i, (Tinv i).IsHermitian)
    (hBtilde : ∀ i s, Btilde i s = Tinv i * B i s)
    (hTinv_op : ∀ i, OpNormLE (Tinv i - 1) (0.51 * β))
    (hβ0 : 0 ≤ β) (hβ50 : β ≤ 1 / 50)
    (i : Fin 24) (act : SiteAction) {Z : Matrix (Fin D) (Fin D) ℂ} {M : ℝ}
    (hZ : OpNormLE Z M) :
    OpNormLE (rightStep Btilde i act Z - rightStep B i act Z) (1.03 * β * M) := by
  let Δ := Tinv i - 1
  have hΔ : OpNormLE Δ (0.51 * β) := hTinv_op i
  have hTinv_eq : Tinv i = 1 + Δ := by simp [Δ]
  let W := rightStep B i act Z
  have hW : OpNormLE W M := opNormLE_rightStep_exact hB i act hZ
  have hfac : rightStep Btilde i act Z - W = Δ * W + W * Δ + Δ * W * Δ := by
    have hstep : rightStep Btilde i act Z = Tinv i * W * Tinv i := by
      cases act with
      | some ab =>
        simp only [rightStep, W, hBtilde, Matrix.conjTranspose_mul, (hTinv_herm i).eq, Matrix.mul_assoc]
      | none =>
        simp only [rightStep, W, hBtilde, Matrix.conjTranspose_mul, (hTinv_herm i).eq,
          Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
    rw [hstep, hTinv_eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [hfac]
  have h1 := opNormLE_mul hΔ hW
  have h2 : OpNormLE (W * Δ) (0.51 * β * M) := by
    simpa [mul_comm] using opNormLE_mul hW hΔ
  have h3 := opNormLE_mul (opNormLE_mul hΔ hW) hΔ
  refine opNormLE_mono (opNormLE_add (opNormLE_add h1 h2) h3) ?_
  have hM0 : 0 ≤ M := hZ.1
  nlinarith [mul_nonneg hβ0 hM0, mul_le_mul_of_nonneg_right hβ50 (mul_nonneg hβ0 hM0)]

/-- Frobenius error of a single rounded triple product `A * X * B` (in either parenthesization):
if `‖A‖_op ≤ c` and `‖B‖_op ≤ c` with `1 ≤ c`, then `‖C - A X B‖_F ≤ D c u`. -/
theorem frobNorm_roundedTripleProd_sub {D : ℕ} {u c : ℝ}
    {A X B C : Matrix (Fin D) (Fin D) ℂ}
    (hA : OpNormLE A c) (hB : OpNormLE B c) (hc1 : 1 ≤ c) (hu0 : 0 ≤ u)
    (hstep : IsRoundedTripleProd u A X B C) :
    frobNorm (C - A * X * B) ≤ (D : ℝ) * c * u := by
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  rcases hstep with ⟨Y, hY, hC⟩ | ⟨Y, hY, hC⟩
  · have hsplit : C - A * X * B = (C - Y * B) + (Y - A * X) * B := by
      rw [Matrix.sub_mul]; abel
    rw [hsplit]
    have hf1 : frobNorm (C - Y * B) ≤ (D : ℝ) * (u / 2) := by
      simpa [Fintype.card_fin] using
        frobNorm_le_of_entry_le_sq (A := C - Y * B) (by linarith : 0 ≤ u / 2)
          (fun p q => by simpa [Matrix.sub_apply] using hC p q)
    have hf2 : frobNorm (Y - A * X) ≤ (D : ℝ) * (u / 2) := by
      simpa [Fintype.card_fin] using
        frobNorm_le_of_entry_le_sq (A := Y - A * X) (by linarith : 0 ≤ u / 2)
          (fun p q => by simpa [Matrix.sub_apply] using hY p q)
    have hf3 : frobNorm ((Y - A * X) * B) ≤ (D : ℝ) * (u / 2) * c :=
      (frobNorm_mul_le_of_opNormLE_right _ hB).trans
        (mul_le_mul_of_nonneg_right hf2 (by linarith))
    have hadd := frobNorm_add_le (C - Y * B) ((Y - A * X) * B)
    nlinarith [mul_nonneg hD0 hu0]
  · have hsplit : C - A * X * B = (C - A * Y) + A * (Y - X * B) := by
      rw [Matrix.mul_sub, Matrix.mul_assoc]; abel
    rw [hsplit]
    have hf1 : frobNorm (C - A * Y) ≤ (D : ℝ) * (u / 2) := by
      simpa [Fintype.card_fin] using
        frobNorm_le_of_entry_le_sq (A := C - A * Y) (by linarith : 0 ≤ u / 2)
          (fun p q => by simpa [Matrix.sub_apply] using hC p q)
    have hf2 : frobNorm (Y - X * B) ≤ (D : ℝ) * (u / 2) := by
      simpa [Fintype.card_fin] using
        frobNorm_le_of_entry_le_sq (A := Y - X * B) (by linarith : 0 ≤ u / 2)
          (fun p q => by simpa [Matrix.sub_apply] using hY p q)
    have hf3 : frobNorm (A * (Y - X * B)) ≤ c * ((D : ℝ) * (u / 2)) :=
      (frobNorm_mul_le_of_opNormLE hA _).trans
        (mul_le_mul_of_nonneg_left hf2 (by linarith))
    have hadd := frobNorm_add_le (C - A * Y) (A * (Y - X * B))
    nlinarith [mul_nonneg hD0 hu0]

/-- Step 2.3 (left): rounding error of one left step (in either parenthesization) has Frobenius
norm `≤ 2 D (1 + β) u` and trace norm `≤ 2 D^{3/2} (1 + β) u`. -/
theorem frobNorm_roundedLeftStep_sub {D : ℕ}
    {B Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}
    {Tinv : Fin 24 → Matrix (Fin D) (Fin D) ℂ} {β u : ℝ}
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1)
    (hBtilde : ∀ i s, Btilde i s = Tinv i * B i s)
    (hTinv_op : ∀ i, OpNormLE (Tinv i - 1) (0.51 * β))
    (hβ0 : 0 ≤ β) (hu0 : 0 ≤ u)
    (i : Fin 24) (act : SiteAction) {X X' : Matrix (Fin D) (Fin D) ℂ}
    (hstep : IsRoundedLeftStep Btilde u i act X X') :
    frobNorm (X' - leftStep Btilde i act X) ≤ 2 * (D : ℝ) * (1 + β) * u := by
  have hBtilde_op (s : Bool) : OpNormLE (Btilde i s) (1 + β) := by
    rw [hBtilde i s]
    have hT : OpNormLE (Tinv i) (1 + β) := by
      have h1 : Tinv i = 1 + (Tinv i - 1) := by abel
      rw [h1]
      exact opNormLE_mono (opNormLE_add opNormLE_one (hTinv_op i)) (by linarith)
    simpa using opNormLE_mul hT (opNormLE_single_of_normalized (hB i) s)
  have hpair (a b : Bool) (Z : Matrix (Fin D) (Fin D) ℂ)
      (hZ : IsRoundedTripleProd u (Btilde i a)ᴴ X (Btilde i b) Z) :
      frobNorm (Z - (Btilde i a)ᴴ * X * Btilde i b) ≤ (D : ℝ) * (1 + β) * u :=
    frobNorm_roundedTripleProd_sub (opNormLE_conjTranspose (hBtilde_op a)) (hBtilde_op b)
      (by linarith) hu0 hZ
  cases act with
  | some ab =>
    have h1 := hpair ab.1 ab.2 X' hstep
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have hDu0 : 0 ≤ (D : ℝ) * u := mul_nonneg hD0 hu0
    simp only [leftStep]
    nlinarith [mul_nonneg hDu0 (by linarith : (0 : ℝ) ≤ 1 + β)]
  | none =>
    rcases hstep with ⟨Z, hZ, rfl⟩
    have hsplit : (∑ s : Bool, Z s) - leftStep Btilde i none X =
        (Z false - (Btilde i false)ᴴ * X * Btilde i false) +
        (Z true - (Btilde i true)ᴴ * X * Btilde i true) := by
      simp only [leftStep, Fintype.sum_bool]
      abel
    rw [hsplit]
    have hf := hpair false false (Z false) (hZ false)
    have ht := hpair true true (Z true) (hZ true)
    have hadd := frobNorm_add_le (Z false - (Btilde i false)ᴴ * X * Btilde i false)
      (Z true - (Btilde i true)ᴴ * X * Btilde i true)
    linarith

/-- Step 2.3 (right): rounding error of one right step (in either parenthesization) has Frobenius
norm `≤ 2 D (1 + β) u`. -/
theorem frobNorm_roundedRightStep_sub {D : ℕ}
    {B Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}
    {Tinv : Fin 24 → Matrix (Fin D) (Fin D) ℂ} {β u : ℝ}
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1)
    (hBtilde : ∀ i s, Btilde i s = Tinv i * B i s)
    (hTinv_op : ∀ i, OpNormLE (Tinv i - 1) (0.51 * β))
    (hβ0 : 0 ≤ β) (hu0 : 0 ≤ u)
    (i : Fin 24) (act : SiteAction) {Z Z' : Matrix (Fin D) (Fin D) ℂ}
    (hstep : IsRoundedRightStep Btilde u i act Z Z') :
    frobNorm (Z' - rightStep Btilde i act Z) ≤ 2 * (D : ℝ) * (1 + β) * u := by
  have hBtilde_op (s : Bool) : OpNormLE (Btilde i s) (1 + β) := by
    rw [hBtilde i s]
    have hT : OpNormLE (Tinv i) (1 + β) := by
      have h1 : Tinv i = 1 + (Tinv i - 1) := by abel
      rw [h1]
      exact opNormLE_mono (opNormLE_add opNormLE_one (hTinv_op i)) (by linarith)
    simpa using opNormLE_mul hT (opNormLE_single_of_normalized (hB i) s)
  have hpair (a b : Bool) (W : Matrix (Fin D) (Fin D) ℂ)
      (hW : IsRoundedTripleProd u (Btilde i b) Z (Btilde i a)ᴴ W) :
      frobNorm (W - Btilde i b * Z * (Btilde i a)ᴴ) ≤ (D : ℝ) * (1 + β) * u :=
    frobNorm_roundedTripleProd_sub (hBtilde_op b) (opNormLE_conjTranspose (hBtilde_op a))
      (by linarith) hu0 hW
  cases act with
  | some ab =>
    have h1 := hpair ab.1 ab.2 Z' hstep
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have hDu0 : 0 ≤ (D : ℝ) * u := mul_nonneg hD0 hu0
    simp only [rightStep]
    nlinarith [mul_nonneg hDu0 (by linarith : (0 : ℝ) ≤ 1 + β)]
  | none =>
    rcases hstep with ⟨W, hW, rfl⟩
    have hsplit : (∑ s : Bool, W s) - rightStep Btilde i none Z =
        (W false - Btilde i false * Z * (Btilde i false)ᴴ) +
        (W true - Btilde i true * Z * (Btilde i true)ᴴ) := by
      simp only [rightStep, Fintype.sum_bool]
      abel
    rw [hsplit]
    have hf := hpair false false (W false) (hW false)
    have ht := hpair true true (W true) (hW true)
    have hadd := frobNorm_add_le (W false - Btilde i false * Z * (Btilde i false)ᴴ)
      (W true - Btilde i true * Z * (Btilde i true)ᴴ)
    linarith

/-- Exact multi-step left contraction along a list of `(site, action)` steps. -/
def leftChain {D : ℕ} (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) :
    List (Fin 24 × SiteAction) → Matrix (Fin D) (Fin D) ℂ → Matrix (Fin D) (Fin D) ℂ
  | [], X => X
  | (i, act) :: rest, X => leftChain B rest (leftStep B i act X)

/-- Exact multi-step right contraction along a list of `(site, action)` steps (applied from right to left). -/
def rightChain {D : ℕ} (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) :
    List (Fin 24 × SiteAction) → Matrix (Fin D) (Fin D) ℂ → Matrix (Fin D) (Fin D) ℂ
  | [], Z => Z
  | (i, act) :: rest, Z => rightStep B i act (rightChain B rest Z)

theorem trace_leftChain_mul_rightChain {D : ℕ} (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ)
    (L R : List (Fin 24 × SiteAction)) (X Z : Matrix (Fin D) (Fin D) ℂ) :
    (leftChain B L X * rightChain B R Z).trace = (leftChain B (L ++ R) X * Z).trace := by
  induction R generalizing L X with
  | nil => simp [leftChain, rightChain]
  | cons p rest ih =>
    rcases p with ⟨i, act⟩
    simp only [rightChain]
    rw [← trace_leftStep_mul B i act (leftChain B L X) (rightChain B rest Z)]
    have h1 : leftStep B i act (leftChain B L X) = leftChain B (L ++ [(i, act)]) X := by
      clear ih
      induction L generalizing X with
      | nil => simp [leftChain]
      | cons q l ihL => simp [leftChain, ihL]
    rw [h1, ih (L ++ [(i, act)]) X, List.append_assoc, List.singleton_append]

theorem isRoundedLeftChain_conjTranspose {D : ℕ}
    {Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ} {u : ℝ}
    (L : List (Fin 24 × SiteAction)) {X X' : Matrix (Fin D) (Fin D) ℂ}
    (h : IsRoundedLeftChain Btilde u L X X') :
    IsRoundedLeftChain Btilde u (L.map fun p => (p.1, p.2.map Prod.swap)) Xᴴ X'ᴴ := by
  induction L generalizing X with
  | nil => simpa [IsRoundedLeftChain] using congrArg Matrix.conjTranspose h
  | cons p rest ih =>
    rcases p with ⟨i, act⟩
    rcases h with ⟨X₁, hstep, hrest⟩
    exact ⟨X₁ᴴ, isRoundedLeftStep_conjTranspose i act hstep, ih hrest⟩

theorem isRoundedRightChain_conjTranspose {D : ℕ}
    {Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ} {u : ℝ}
    (R : List (Fin 24 × SiteAction)) {Z Z' : Matrix (Fin D) (Fin D) ℂ}
    (h : IsRoundedRightChain Btilde u R Z Z') :
    IsRoundedRightChain Btilde u (R.map fun p => (p.1, p.2.map Prod.swap)) Zᴴ Z'ᴴ := by
  induction R generalizing Z' with
  | nil => simpa [IsRoundedRightChain] using congrArg Matrix.conjTranspose h
  | cons p rest ih =>
    rcases p with ⟨i, act⟩
    rcases h with ⟨Z₁, hrest, hstep⟩
    exact ⟨Z₁ᴴ, ih hrest, isRoundedRightStep_conjTranspose i act hstep⟩

theorem isRoundedLeftChain_transpose {D : ℕ}
    {Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ} {u : ℝ}
    (hreal : ∀ i s, (Btilde i s)ᴴ = (Btilde i s)ᵀ)
    (L : List (Fin 24 × SiteAction)) {X X' : Matrix (Fin D) (Fin D) ℂ}
    (h : IsRoundedLeftChain Btilde u L X X') :
    IsRoundedLeftChain Btilde u (L.map fun p => (p.1, p.2.map Prod.swap)) Xᵀ X'ᵀ := by
  induction L generalizing X with
  | nil => simpa [IsRoundedLeftChain] using congrArg Matrix.transpose h
  | cons p rest ih =>
    rcases p with ⟨i, act⟩
    rcases h with ⟨X₁, hstep, hrest⟩
    exact ⟨X₁ᵀ, isRoundedLeftStep_transpose hreal i act hstep, ih hrest⟩

theorem isRoundedRightChain_transpose {D : ℕ}
    {Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ} {u : ℝ}
    (hreal : ∀ i s, (Btilde i s)ᴴ = (Btilde i s)ᵀ)
    (R : List (Fin 24 × SiteAction)) {Z Z' : Matrix (Fin D) (Fin D) ℂ}
    (h : IsRoundedRightChain Btilde u R Z Z') :
    IsRoundedRightChain Btilde u (R.map fun p => (p.1, p.2.map Prod.swap)) Zᵀ Z'ᵀ := by
  induction R generalizing Z' with
  | nil => simpa [IsRoundedRightChain] using congrArg Matrix.transpose h
  | cons p rest ih =>
    rcases p with ⟨i, act⟩
    rcases h with ⟨Z₁, hrest, hstep⟩
    exact ⟨Z₁ᵀ, ih hrest, isRoundedRightStep_transpose hreal i act hstep⟩

theorem trace_transpose_mul_transpose {D : ℕ} (X Z : Matrix (Fin D) (Fin D) ℂ) :
    (Xᵀ * Zᵀ).trace = (X * Z).trace := by
  rw [← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]

/-- A single triangular prefix step preserves chain admissibility: starting from `X₀` symmetric
(`X₀ᵀ = X₀`), a sequence of matrices where each step is either a left-associated rounded step from
the previous matrix or the transpose of a left-associated rounded step from the previous matrix
(or from its transpose when all prior actions were diagonal) forms a valid `IsRoundedLeftChain`
under `IsRoundedTripleProd`. -/
theorem isRoundedLeftChain_of_triangular_step {D : ℕ}
    {Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ} {u : ℝ}
    (hreal : ∀ i s, (Btilde i s)ᴴ = (Btilde i s)ᵀ)
    {L : List (Fin 24 × SiteAction)} {X₀ X : Matrix (Fin D) (Fin D) ℂ}
    (hX₀ : X₀ᵀ = X₀)
    (hdiag : ∀ p ∈ L, p.2.map Prod.swap = p.2)
    (hchain : IsRoundedLeftChain Btilde u L X₀ X)
    (i : Fin 24) (act : SiteAction) (X' : Matrix (Fin D) (Fin D) ℂ)
    (hstep : IsRoundedLeftStep Btilde u i (act.map Prod.swap) X X'ᵀ) :
    IsRoundedLeftChain Btilde u (L ++ [(i, act)]) X₀ X' := by
  have hLswap : L.map (fun p => (p.1, p.2.map Prod.swap)) = L := by
    clear hchain
    induction L with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨Prod.ext rfl (hdiag p (List.mem_cons_self ..)),
        ih (fun q hq => hdiag q (List.mem_cons_of_mem _ hq))⟩
  have htr : IsRoundedLeftChain Btilde u L X₀ Xᵀ := by
    have h1 := isRoundedLeftChain_transpose hreal L hchain
    rwa [hLswap, hX₀] at h1
  have hstep' : IsRoundedLeftStep Btilde u i act Xᵀ X' := by
    have h1 := isRoundedLeftStep_transpose hreal i (act.map Prod.swap) hstep
    have hact : (act.map Prod.swap).map Prod.swap = act := by
      cases act with
      | none => rfl
      | some ab => rfl
    rwa [hact, Matrix.transpose_transpose] at h1
  clear hchain hLswap hdiag hX₀
  induction L generalizing X₀ with
  | nil =>
    simp only [IsRoundedLeftChain] at htr
    subst htr
    exact ⟨X', hstep', rfl⟩
  | cons p rest ih =>
    rcases p with ⟨j, actj⟩
    rcases htr with ⟨X₁, hj, hrest⟩
    exact ⟨X₁, hj, ih hrest⟩

private theorem sqrt_nat_le_one_add_sqrt (D : ℕ) : Real.sqrt (D : ℝ) ≤ 1 + (Nat.sqrt D : ℝ) := by
  have hlt : D < (Nat.sqrt D + 1) * (Nat.sqrt D + 1) := Nat.lt_succ_sqrt D
  have hle : (D : ℝ) ≤ (1 + (Nat.sqrt D : ℝ)) ^ 2 := by
    have : (D : ℝ) < ((Nat.sqrt D + 1 : ℕ) : ℝ) * ((Nat.sqrt D + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at this
    nlinarith
  calc Real.sqrt (D : ℝ)
      ≤ Real.sqrt ((1 + (Nat.sqrt D : ℝ)) ^ 2) := Real.sqrt_le_sqrt hle
    _ = 1 + (Nat.sqrt D : ℝ) := Real.sqrt_sq (by positivity)

/-- Step 2.4 (left chain propagation): `k` rounded left steps accumulate at most `k * e₁` in trace norm. -/
theorem dualTraceNormLE_roundedLeftChain {D : ℕ}
    {B Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}
    {Tinv : Fin 24 → Matrix (Fin D) (Fin D) ℂ} {β u : ℝ}
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1)
    (hTinv_herm : ∀ i, (Tinv i).IsHermitian)
    (hBtilde : ∀ i s, Btilde i s = Tinv i * B i s)
    (hTinv_op : ∀ i, OpNormLE (Tinv i - 1) (0.51 * β))
    (hβ0 : 0 ≤ β) (hβ50 : β ≤ 1 / 50) (hu0 : 0 ≤ u)
    (L : List (Fin 24 × SiteAction))
    {X₀ Xtilde₀ Xtilde : Matrix (Fin D) (Fin D) ℂ} {a₀ : ℝ}
    (hX₀ : DualTraceNormLE X₀ 1)
    (ha₀ : DualTraceNormLE (Xtilde₀ - X₀) a₀)
    (hsmall : a₀ + (L.length : ℝ) * stepBudget D β u ≤ 1)
    (hchain : IsRoundedLeftChain Btilde u L Xtilde₀ Xtilde) :
    DualTraceNormLE (Xtilde - leftChain B L X₀) (a₀ + (L.length : ℝ) * stepBudget D β u) := by
  induction L generalizing X₀ Xtilde₀ a₀ with
  | nil =>
    simp only [IsRoundedLeftChain] at hchain
    simpa [leftChain, hchain] using ha₀
  | cons p rest ih =>
    rcases p with ⟨i, act⟩
    rcases hchain with ⟨X₁, hstep, hrest⟩
    have he1_nn : 0 ≤ stepBudget D β u := by unfold stepBudget; positivity
    have hX₁_exact : DualTraceNormLE (leftStep B i act X₀) 1 :=
      dualTraceNormLE_leftStep_exact hB i act hX₀
    have hXtilde₀_norm : DualTraceNormLE Xtilde₀ (1 + a₀) := by
      have heq : Xtilde₀ = X₀ + (Xtilde₀ - X₀) := by abel
      rw [heq]
      exact dualTraceNormLE_add hX₀ ha₀
    have hdiff_split : X₁ - leftStep B i act X₀ =
        (X₁ - leftStep Btilde i act Xtilde₀) +
        (leftStep Btilde i act Xtilde₀ - leftStep B i act Xtilde₀) +
        leftStep B i act (Xtilde₀ - X₀) := by
      rw [leftStep_sub]; abel
    have hround : DualTraceNormLE (X₁ - leftStep Btilde i act Xtilde₀)
        (Real.sqrt (D : ℝ) * (2 * (D : ℝ) * (1 + β) * u)) := by
      have h1 := dualTraceNormLE_of_frobNorm (X₁ - leftStep Btilde i act Xtilde₀)
      rw [Fintype.card_fin] at h1
      have h2 := frobNorm_roundedLeftStep_sub hB hBtilde hTinv_op hβ0 hu0 i act hstep
      exact dualTraceNormLE_mono h1 (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
    have htilde : DualTraceNormLE (leftStep Btilde i act Xtilde₀ - leftStep B i act Xtilde₀)
        (1.03 * β * (1 + a₀)) :=
      dualTraceNormLE_leftStep_tilde_sub hB hTinv_herm hBtilde hTinv_op hβ0 hβ50 i act hXtilde₀_norm
    have hprop : DualTraceNormLE (leftStep B i act (Xtilde₀ - X₀)) a₀ :=
      dualTraceNormLE_leftStep_exact hB i act ha₀
    have ha1 : DualTraceNormLE (X₁ - leftStep B i act X₀) (a₀ + stepBudget D β u) := by
      rw [hdiff_split]
      refine dualTraceNormLE_mono (dualTraceNormLE_add (dualTraceNormLE_add hround htilde) hprop) ?_
      have hlen : 1 + (rest.length : ℝ) = (( (i, act) :: rest).length : ℝ) := by simp [add_comm]
      have ha₀_le1 : a₀ ≤ 1 := by
        have : 0 ≤ (( (i, act) :: rest).length : ℝ) * stepBudget D β u := by positivity
        linarith
      have hsqrt := sqrt_nat_le_one_add_sqrt D
      have hround_le : Real.sqrt (D : ℝ) * (2 * (D : ℝ) * (1 + β) * u) ≤
          3 * (D : ℝ) * (1 + (Nat.sqrt D : ℝ)) * u := by
        have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
        have h1 : 2 * (1 + β) ≤ 3 := by linarith
        have h2 : Real.sqrt (D : ℝ) * (2 * (1 + β)) ≤ (1 + (Nat.sqrt D : ℝ)) * 3 := by
          nlinarith [Real.sqrt_nonneg (D : ℝ)]
        have h3 : (D : ℝ) * u ≥ 0 := mul_nonneg hD0 hu0
        nlinarith
      unfold stepBudget
      nlinarith
    have hsmall' : (a₀ + stepBudget D β u) + (rest.length : ℝ) * stepBudget D β u ≤ 1 := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hsmall
      linarith
    have hres := ih hX₁_exact ha1 hsmall' hrest
    rw [leftChain, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact dualTraceNormLE_mono hres (by linarith)

/-- Step 2.4 (right chain propagation): `r` rounded right steps accumulate at most `r * e₁` in operator norm. -/
theorem opNormLE_roundedRightChain {D : ℕ}
    {B Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}
    {Tinv : Fin 24 → Matrix (Fin D) (Fin D) ℂ} {β u : ℝ}
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1)
    (hTinv_herm : ∀ i, (Tinv i).IsHermitian)
    (hBtilde : ∀ i s, Btilde i s = Tinv i * B i s)
    (hTinv_op : ∀ i, OpNormLE (Tinv i - 1) (0.51 * β))
    (hβ0 : 0 ≤ β) (hβ50 : β ≤ 1 / 50) (hu0 : 0 ≤ u)
    (R : List (Fin 24 × SiteAction))
    {Z₀ Ztilde : Matrix (Fin D) (Fin D) ℂ}
    (hZ₀ : OpNormLE Z₀ 1)
    (hsmall : (R.length : ℝ) * stepBudget D β u ≤ 1)
    (hchain : IsRoundedRightChain Btilde u R Z₀ Ztilde) :
    OpNormLE (Ztilde - rightChain B R Z₀) ((R.length : ℝ) * stepBudget D β u) := by
  induction R generalizing Ztilde with
  | nil =>
    simp only [IsRoundedRightChain] at hchain
    subst hchain
    simpa [rightChain] using opNormLE_zero
  | cons p rest ih =>
    rcases p with ⟨i, act⟩
    rcases hchain with ⟨Z₁, hrest, hstep⟩
    have he1_nn : 0 ≤ stepBudget D β u := by unfold stepBudget; positivity
    have hsmall_rest : (rest.length : ℝ) * stepBudget D β u ≤ 1 := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hsmall
      linarith
    have hih := ih hsmall_rest hrest
    have hZ_exact : OpNormLE (rightChain B rest Z₀) 1 := by
      clear ih hsmall hsmall_rest hrest hstep hih
      induction rest with
      | nil => exact hZ₀
      | cons q l ihl => exact opNormLE_rightStep_exact hB q.1 q.2 ihl
    have hZ₁_norm : OpNormLE Z₁ (1 + (rest.length : ℝ) * stepBudget D β u) := by
      have heq : Z₁ = rightChain B rest Z₀ + (Z₁ - rightChain B rest Z₀) := by abel
      rw [heq]
      exact opNormLE_add hZ_exact hih
    have hdiff_split : Ztilde - rightStep B i act (rightChain B rest Z₀) =
        (Ztilde - rightStep Btilde i act Z₁) +
        (rightStep Btilde i act Z₁ - rightStep B i act Z₁) +
        rightStep B i act (Z₁ - rightChain B rest Z₀) := by
      rw [rightStep_sub]; abel
    have hround : OpNormLE (Ztilde - rightStep Btilde i act Z₁) (2 * (D : ℝ) * (1 + β) * u) :=
      opNormLE_of_frobNorm (frobNorm_roundedRightStep_sub hB hBtilde hTinv_op hβ0 hu0 i act hstep)
    have htilde : OpNormLE (rightStep Btilde i act Z₁ - rightStep B i act Z₁)
        (1.03 * β * (1 + (rest.length : ℝ) * stepBudget D β u)) :=
      opNormLE_rightStep_tilde_sub hB hTinv_herm hBtilde hTinv_op hβ0 hβ50 i act hZ₁_norm
    have hprop : OpNormLE (rightStep B i act (Z₁ - rightChain B rest Z₀))
        ((rest.length : ℝ) * stepBudget D β u) :=
      opNormLE_rightStep_exact hB i act hih
    rw [rightChain, hdiff_split]
    refine opNormLE_mono (opNormLE_add (opNormLE_add hround htilde) hprop) ?_
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have hsqrt0 : (0 : ℝ) ≤ (Nat.sqrt D : ℝ) := Nat.cast_nonneg _
    have hround_le : 2 * (D : ℝ) * (1 + β) * u ≤ 3 * (D : ℝ) * (1 + (Nat.sqrt D : ℝ)) * u := by
      have h1 : 2 * (1 + β) ≤ 3 * (1 + (Nat.sqrt D : ℝ)) := by nlinarith
      have h2 : 0 ≤ (D : ℝ) * u := mul_nonneg hD0 hu0
      nlinarith
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    unfold stepBudget at hsmall_rest ⊢
    nlinarith

/-- **Step 2.5 (entrywise error bound `ε = 183 e₁ + D^2 u`)**: pairing a rounded left chain and a
rounded right chain of total length `≤ 60` with final pairing error `≤ D^2 u` approximates the
exact trace `(leftChain B (L ++ R) X₀ * Z₀).trace` within `entryBudget D β u`. -/
theorem norm_roundedContraction_sub_exact {D : ℕ}
    {B Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}
    {Tinv : Fin 24 → Matrix (Fin D) (Fin D) ℂ} {β u : ℝ}
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1)
    (hTinv_herm : ∀ i, (Tinv i).IsHermitian)
    (hBtilde : ∀ i s, Btilde i s = Tinv i * B i s)
    (hTinv_op : ∀ i, OpNormLE (Tinv i - 1) (0.51 * β))
    (hβ0 : 0 ≤ β) (hβ50 : β ≤ 1 / 50) (hu0 : 0 ≤ u)
    (hsmall : 60 * stepBudget D β u ≤ 1)
    (L R : List (Fin 24 × SiteAction)) (hlen : L.length + R.length ≤ 60)
    {X₀ Z₀ Xtilde Ztilde : Matrix (Fin D) (Fin D) ℂ} {val : ℂ}
    (hX₀ : DualTraceNormLE X₀ 1) (hZ₀ : OpNormLE Z₀ 1)
    (hL : IsRoundedLeftChain Btilde u L X₀ Xtilde)
    (hR : IsRoundedRightChain Btilde u R Z₀ Ztilde)
    (hpair : ‖val - (Xtilde * Ztilde).trace‖ ≤ (D : ℝ) ^ 2 * u) :
    ‖val - (leftChain B (L ++ R) X₀ * Z₀).trace‖ ≤ entryBudget D β u := by
  have he1_nn : 0 ≤ stepBudget D β u := by unfold stepBudget; positivity
  have hL_small : 0 + (L.length : ℝ) * stepBudget D β u ≤ 1 := by
    have hle : (L.length : ℝ) ≤ 60 := by exact_mod_cast (show L.length ≤ 60 by omega)
    nlinarith
  have hR_small : (R.length : ℝ) * stepBudget D β u ≤ 1 := by
    have hle : (R.length : ℝ) ≤ 60 := by exact_mod_cast (show R.length ≤ 60 by omega)
    nlinarith
  have hL_err := dualTraceNormLE_roundedLeftChain hB hTinv_herm hBtilde hTinv_op hβ0 hβ50 hu0 L
    hX₀ (by simpa using dualTraceNormLE_zero) hL_small hL
  rw [zero_add] at hL_err
  have hR_err := opNormLE_roundedRightChain hB hTinv_herm hBtilde hTinv_op hβ0 hβ50 hu0 R
    hZ₀ hR_small hR
  have hXL_exact : DualTraceNormLE (leftChain B L X₀) 1 := by
    clear hL hL_err hL_small hlen
    induction L generalizing X₀ with
    | nil => exact hX₀
    | cons p rest ih => exact ih (dualTraceNormLE_leftStep_exact hB p.1 p.2 hX₀)
  have hZR_exact : OpNormLE (rightChain B R Z₀) 1 := by
    clear hR hR_err hR_small hlen
    induction R with
    | nil => exact hZ₀
    | cons p rest ih => exact opNormLE_rightStep_exact hB p.1 p.2 ih
  have hXtilde_norm : DualTraceNormLE Xtilde (1 + (L.length : ℝ) * stepBudget D β u) := by
    have heq : Xtilde = leftChain B L X₀ + (Xtilde - leftChain B L X₀) := by abel
    rw [heq]
    exact dualTraceNormLE_add hXL_exact hL_err
  have htr_split : (Xtilde * Ztilde).trace - (leftChain B L X₀ * rightChain B R Z₀).trace =
      ((Xtilde - leftChain B L X₀) * rightChain B R Z₀).trace +
      (Xtilde * (Ztilde - rightChain B R Z₀)).trace := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]; ring
  have htr_err : ‖(Xtilde * Ztilde).trace - (leftChain B L X₀ * rightChain B R Z₀).trace‖ ≤
      ((L.length : ℝ) + 2 * (R.length : ℝ)) * stepBudget D β u := by
    rw [htr_split]
    have h1 := norm_trace_mul_le_of_dual hL_err hZR_exact
    have h2 := norm_trace_mul_le_of_dual hXtilde_norm hR_err
    have hL1 : (L.length : ℝ) * stepBudget D β u ≤ 1 := by linarith
    have h3 : (1 + (L.length : ℝ) * stepBudget D β u) * ((R.length : ℝ) * stepBudget D β u) ≤
        2 * (R.length : ℝ) * stepBudget D β u := by
      have : 0 ≤ (R.length : ℝ) * stepBudget D β u := by positivity
      nlinarith
    calc ‖((Xtilde - leftChain B L X₀) * rightChain B R Z₀).trace +
          (Xtilde * (Ztilde - rightChain B R Z₀)).trace‖
        ≤ ‖((Xtilde - leftChain B L X₀) * rightChain B R Z₀).trace‖ +
          ‖(Xtilde * (Ztilde - rightChain B R Z₀)).trace‖ := norm_add_le _ _
      _ ≤ (L.length : ℝ) * stepBudget D β u * 1 +
          (1 + (L.length : ℝ) * stepBudget D β u) * ((R.length : ℝ) * stepBudget D β u) := add_le_add h1 h2
      _ ≤ ((L.length : ℝ) + 2 * (R.length : ℝ)) * stepBudget D β u := by linarith
  rw [← trace_leftChain_mul_rightChain]
  have htri : ‖val - (leftChain B L X₀ * rightChain B R Z₀).trace‖ ≤
      ‖val - (Xtilde * Ztilde).trace‖ +
      ‖(Xtilde * Ztilde).trace - (leftChain B L X₀ * rightChain B R Z₀).trace‖ := by
    have : val - (leftChain B L X₀ * rightChain B R Z₀).trace =
        (val - (Xtilde * Ztilde).trace) +
        ((Xtilde * Ztilde).trace - (leftChain B L X₀ * rightChain B R Z₀).trace) := by ring
    rw [this]; exact norm_add_le _ _
  have h183 : ((L.length : ℝ) + 2 * (R.length : ℝ)) * stepBudget D β u ≤ 183 * stepBudget D β u := by
    have hle : (L.length : ℝ) + 2 * (R.length : ℝ) ≤ 183 := by
      have : (L.length : ℝ) + (R.length : ℝ) ≤ 60 := by exact_mod_cast hlen
      have : (0 : ℝ) ≤ R.length := Nat.cast_nonneg _
      linarith
    exact mul_le_mul_of_nonneg_right hle he1_nn
  unfold entryBudget
  linarith

/-! ### Step 3 foundations: Entrywise-to-trace-norm, Kronecker products, and seam-gate errors -/

/-- Entrywise error `ε` on an `n × n` matrix implies `DualTraceNormLE M (n * √n * ε)`. -/
theorem dualTraceNormLE_of_entry_le {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i j, ‖M i j‖ ≤ ε) :
    DualTraceNormLE M (Real.sqrt (Fintype.card α) * (Fintype.card α : ℝ) * ε) := by
  have h1 := dualTraceNormLE_of_frobNorm M
  have h2 := frobNorm_le_of_entry_le_sq hε h
  refine dualTraceNormLE_mono h1 ?_
  calc Real.sqrt (Fintype.card α) * frobNorm M
      ≤ Real.sqrt (Fintype.card α) * ((Fintype.card α : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = Real.sqrt (Fintype.card α) * (Fintype.card α : ℝ) * ε := by ring

/-- Exact trace-norm factors for 2, 4, 5, and 8 sites (`n^{3/2} ≤ 8, 64, 182, 4096`). -/
theorem site_traceNorm_factor (k : ℕ) :
    (k = 2 → Real.sqrt (2 ^ k : ℝ) * (2 ^ k : ℝ) ≤ 8) ∧
    (k = 4 → Real.sqrt (2 ^ k : ℝ) * (2 ^ k : ℝ) ≤ 64) ∧
    (k = 5 → Real.sqrt (2 ^ k : ℝ) * (2 ^ k : ℝ) ≤ 182) ∧
    (k = 8 → Real.sqrt (2 ^ k : ℝ) * (2 ^ k : ℝ) ≤ 4096) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    have h4 : Real.sqrt (4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [h4]
  · rintro rfl
    have h16 : Real.sqrt (16 : ℝ) = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [h16]
  · rintro rfl
    have h32 : Real.sqrt (32 : ℝ) * 32 ≤ 182 := by
      have hsq : (Real.sqrt 32 * 32) ^ 2 ≤ 182 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hnn : 0 ≤ Real.sqrt 32 * 32 := by positivity
      nlinarith
    have h25 : (2 : ℝ) ^ 5 = 32 := by norm_num
    rw [h25]; exact h32
  · rintro rfl
    have h256 : Real.sqrt (256 : ℝ) = 16 := by rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [h256]

/-- Tensor product of two matrices on product index type `α × β`. -/
def kronMat {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  fun x y => A x.1 y.1 * B x.2 y.2

theorem frobNorm_kronMat {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    frobNorm (kronMat A B) = frobNorm A * frobNorm B := by
  unfold frobNorm
  rw [← Real.sqrt_mul (frobNormSq_nonneg A)]
  congr 1
  unfold frobNormSq kronMat
  simp only [Fintype.sum_prod_type, norm_mul, mul_pow]
  calc (∑ i : α, ∑ j : β, ∑ k : α, ∑ l : β, ‖A i k‖ ^ 2 * ‖B j l‖ ^ 2)
      = ∑ i : α, ∑ k : α, ∑ j : β, ∑ l : β, ‖A i k‖ ^ 2 * ‖B j l‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = (∑ i : α, ∑ k : α, ‖A i k‖ ^ 2) * (∑ j : β, ∑ l : β, ‖B j l‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]

/-- Tensoring a matrix of trace norm `≤ a` with a density matrix `ρ` (state) keeps trace norm `≤ a`. -/
theorem dualTraceNormLE_kronMat_right_state {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {A : Matrix α α ℂ} {a : ℝ} (hA : DualTraceNormLE A a)
    {ρ : Matrix β β ℂ} (hρ : IsState ρ) :
    DualTraceNormLE (kronMat A ρ) a := by
  refine ⟨hA.1, fun Z hZ => ?_⟩
  have hspec : ∃ (U : Matrix β β ℂ) (d : β → ℝ),
      Uᴴ * U = 1 ∧ ρ = U * Matrix.diagonal (fun k => (d k : ℂ)) * Uᴴ ∧ ∀ k, 0 ≤ d k := by
    have hH := hρ.1.isHermitian
    exact ⟨hH.eigenvectorUnitary, hH.eigenvalues, Unitary.coe_star_mul_self hH.eigenvectorUnitary,
      hH.spectral_theorem, fun k => hρ.1.eigenvalues_nonneg k⟩
  rcases hspec with ⟨U, d, hUU, hρeq, heig_nn⟩
  have heig_sum : (∑ k : β, d k) = 1 := by
    have htr : ρ.trace.re = ∑ k : β, d k := by
      rw [hρeq, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one,
        Matrix.trace_diagonal, Complex.re_sum]
      simp
    rw [← htr, hρ.2, Complex.one_re]
  -- Compression `Z_k` on `α` for eigenvector `u_k = col_k(U)`.
  let Zc (k : β) : Matrix α α ℂ := fun i j =>
    ∑ r : β, ∑ s : β, star (U r k) * Z (i, r) (j, s) * U s k
  have hZc_op (k : β) : OpNormLE (Zc k) 1 := by
    have hu_norm : (∑ r : β, ‖U r k‖ ^ 2) = 1 := by
      have hdiag := congrFun (congrFun hUU k) k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
      have hre := congrArg Complex.re hdiag
      rw [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      exact Finset.sum_congr rfl fun r _ => norm_sq_eq_re_star_mul (U r k)
    refine ⟨zero_le_one, fun x => ?_⟩
    let vx : α × β → ℂ := fun p => x p.1 * U p.2 k
    have hvx_norm : (∑ p : α × β, ‖vx p‖ ^ 2) = ∑ i : α, ‖x i‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [vx, norm_mul, mul_pow, ← Finset.mul_sum, hu_norm, mul_one]
    have hZc_vec (i : α) : ‖(Zc k *ᵥ x) i‖ ^ 2 ≤ ∑ r : β, ‖(Z *ᵥ vx) (i, r)‖ ^ 2 := by
      have heq : (Zc k *ᵥ x) i = ∑ r : β, star (U r k) * (Z *ᵥ vx) (i, r) := by
        simp only [Matrix.mulVec, dotProduct, Zc, vx, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [heq]
      have h1 : ‖∑ r : β, star (U r k) * (Z *ᵥ vx) (i, r)‖ ≤ ∑ r : β, ‖U r k‖ * ‖(Z *ᵥ vx) (i, r)‖ := by
        calc ‖∑ r : β, star (U r k) * (Z *ᵥ vx) (i, r)‖
            ≤ ∑ r : β, ‖star (U r k) * (Z *ᵥ vx) (i, r)‖ := norm_sum_le _ _
          _ = ∑ r : β, ‖U r k‖ * ‖(Z *ᵥ vx) (i, r)‖ := by simp only [norm_mul, norm_star]
      calc ‖∑ r : β, star (U r k) * (Z *ᵥ vx) (i, r)‖ ^ 2
          ≤ (∑ r : β, ‖U r k‖ * ‖(Z *ᵥ vx) (i, r)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (∑ r : β, ‖U r k‖ ^ 2) * (∑ r : β, ‖(Z *ᵥ vx) (i, r)‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = ∑ r : β, ‖(Z *ᵥ vx) (i, r)‖ ^ 2 := by rw [hu_norm, one_mul]
    calc (∑ i : α, ‖(Zc k *ᵥ x) i‖ ^ 2)
        ≤ ∑ i : α, ∑ r : β, ‖(Z *ᵥ vx) (i, r)‖ ^ 2 := Finset.sum_le_sum fun i _ => hZc_vec i
      _ = ∑ p : α × β, ‖(Z *ᵥ vx) p‖ ^ 2 :=
          (Fintype.sum_prod_type (fun p : α × β => ‖(Z *ᵥ vx) p‖ ^ 2)).symm
      _ ≤ 1 ^ 2 * (∑ p : α × β, ‖vx p‖ ^ 2) := hZ.2 vx
      _ = 1 ^ 2 * (∑ i : α, ‖x i‖ ^ 2) := by rw [hvx_norm]
  have htr : (kronMat A ρ * Z).trace = ∑ k : β, (d k : ℂ) * (A * Zc k).trace := by
    have hρ_entry (s r : β) : ρ s r = ∑ k : β, (d k : ℂ) * U s k * star (U r k) := by
      rw [hρeq, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => by
        simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
        ring
    let f : α → β → α → β → β → ℂ := fun a₁ b₁ a₂ b₂ k =>
      (d k : ℂ) * A a₁ a₂ * (star (U b₂ k) * Z (a₂, b₂) (a₁, b₁) * U b₁ k)
    have hL : (kronMat A ρ * Z).trace = ∑ a₁ : α, ∑ b₁ : β, ∑ a₂ : α, ∑ b₂ : β, ∑ k : β, f a₁ b₁ a₂ b₂ k := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronMat, hρ_entry]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by dsimp only [f]; ring
    have hR : (∑ k : β, (d k : ℂ) * (A * Zc k).trace) =
        ∑ k : β, ∑ a₁ : α, ∑ a₂ : α, ∑ b₂ : β, ∑ b₁ : β, f a₁ b₁ a₂ b₂ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      simp only [Zc]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b₁ _ => by dsimp only [f]; ring
    rw [hL, hR]
    have h1 : ∀ a₁ : α, (∑ b₁ : β, ∑ a₂ : α, ∑ b₂ : β, ∑ k : β, f a₁ b₁ a₂ b₂ k) =
        ∑ k : β, ∑ a₂ : α, ∑ b₂ : β, ∑ b₁ : β, f a₁ b₁ a₂ b₂ k := fun a₁ => by
      calc (∑ b₁ : β, ∑ a₂ : α, ∑ b₂ : β, ∑ k : β, f a₁ b₁ a₂ b₂ k)
          = ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β, ∑ k : β, f a₁ b₁ a₂ b₂ k := Finset.sum_comm
        _ = ∑ a₂ : α, ∑ b₂ : β, ∑ b₁ : β, ∑ k : β, f a₁ b₁ a₂ b₂ k :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a₂ : α, ∑ b₂ : β, ∑ k : β, ∑ b₁ : β, f a₁ b₁ a₂ b₂ k :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a₂ : α, ∑ k : β, ∑ b₂ : β, ∑ b₁ : β, f a₁ b₁ a₂ b₂ k :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : β, ∑ a₂ : α, ∑ b₂ : β, ∑ b₁ : β, f a₁ b₁ a₂ b₂ k := Finset.sum_comm
    simp_rw [h1]
    exact Finset.sum_comm
  rw [htr]
  calc ‖∑ k : β, (d k : ℂ) * (A * Zc k).trace‖
      ≤ ∑ k : β, ‖(d k : ℂ) * (A * Zc k).trace‖ := norm_sum_le _ _
    _ = ∑ k : β, d k * ‖(A * Zc k).trace‖ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (heig_nn k)]
    _ ≤ ∑ k : β, d k * a :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hA.2 (Zc k) (hZc_op k)) (heig_nn k)
    _ = a := by rw [← Finset.sum_mul, heig_sum, one_mul]

/-- Symmetric version: tensoring a state `ρ` on the left with `B` of trace norm `≤ b` keeps trace norm `≤ b`. -/
theorem dualTraceNormLE_kronMat_left_state {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {ρ : Matrix α α ℂ} (hρ : IsState ρ)
    {B : Matrix β β ℂ} {b : ℝ} (hB : DualTraceNormLE B b) :
    DualTraceNormLE (kronMat ρ B) b := by
  refine ⟨hB.1, fun Z hZ => ?_⟩
  let Zswap : Matrix (β × α) (β × α) ℂ := fun x y => Z (x.2, x.1) (y.2, y.1)
  have hZswap : OpNormLE Zswap 1 := by
    refine ⟨zero_le_one, fun x => ?_⟩
    let e : α × β ≃ β × α := Equiv.prodComm α β
    have h1 := hZ.2 (x ∘ e)
    have hL : (∑ p : β × α, ‖(Zswap *ᵥ x) p‖ ^ 2) = ∑ q : α × β, ‖(Z *ᵥ (x ∘ e)) q‖ ^ 2 := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 2
      simp only [Matrix.mulVec, dotProduct, Zswap, e, Equiv.prodComm_apply, Prod.swap, Function.comp_apply]
      rw [← e.sum_comp]
      rfl
    have hR : (∑ p : β × α, ‖x p‖ ^ 2) = ∑ q : α × β, ‖(x ∘ e) q‖ ^ 2 := (e.sum_comp _).symm
    rw [hL, hR]
    exact h1
  have htr : (kronMat ρ B * Z).trace = (kronMat B ρ * Zswap).trace := by
    let e : α × β ≃ β × α := Equiv.prodComm α β
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [kronMat, Zswap, e, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    ring
  rw [htr]
  exact (dualTraceNormLE_kronMat_right_state hB hρ).2 Zswap hZswap

/-- **Step 3 Kronecker product error bound**: if `ρ₀, ρ₁` are states and `ρtilde₀, ρtilde₁` match them
entrywise within `ε` with `m₀ ε ≤ 1` and `m₁ ε ≤ 1` (where `mᵢ = nᵢ √nᵢ`), then
`‖ρtilde₀ ⊗ ρtilde₁ - ρ₀ ⊗ ρ₁‖_1 ≤ (m₀ + m₁ + m₀ m₁ ε) ε ≤ 3 * max m₀ m₁ * ε`. -/
theorem dualTraceNormLE_kronMat_entry_err {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {ρ₀ ρtilde₀ : Matrix α α ℂ} {ρ₁ ρtilde₁ : Matrix β β ℂ} {m₀ m₁ ε : ℝ}
    (hρ₀ : IsState ρ₀) (hρ₁ : IsState ρ₁) (hε : 0 ≤ ε)
    (hm₀ : Real.sqrt (Fintype.card α) * (Fintype.card α : ℝ) ≤ m₀)
    (hm₁ : Real.sqrt (Fintype.card β) * (Fintype.card β : ℝ) ≤ m₁)
    (h0 : ∀ i j, ‖ρtilde₀ i j - ρ₀ i j‖ ≤ ε) (h1 : ∀ i j, ‖ρtilde₁ i j - ρ₁ i j‖ ≤ ε)
    (hsmall : max m₀ m₁ * ε ≤ 1) :
    DualTraceNormLE (kronMat ρtilde₀ ρtilde₁ - kronMat ρ₀ ρ₁) (3 * max m₀ m₁ * ε) := by
  let Δ₀ := ρtilde₀ - ρ₀
  let Δ₁ := ρtilde₁ - ρ₁
  have hsplit : kronMat ρtilde₀ ρtilde₁ - kronMat ρ₀ ρ₁ =
      kronMat Δ₀ ρ₁ + kronMat ρ₀ Δ₁ + kronMat Δ₀ Δ₁ := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, kronMat, Δ₀, Δ₁]
    ring
  have hΔ₀ : DualTraceNormLE Δ₀ (m₀ * ε) :=
    dualTraceNormLE_mono (dualTraceNormLE_of_entry_le hε (fun i j => by simpa [Δ₀, Matrix.sub_apply] using h0 i j))
      (mul_le_mul_of_nonneg_right hm₀ hε)
  have hΔ₁ : DualTraceNormLE Δ₁ (m₁ * ε) :=
    dualTraceNormLE_mono (dualTraceNormLE_of_entry_le hε (fun i j => by simpa [Δ₁, Matrix.sub_apply] using h1 i j))
      (mul_le_mul_of_nonneg_right hm₁ hε)
  have ht1 : DualTraceNormLE (kronMat Δ₀ ρ₁) (m₀ * ε) :=
    dualTraceNormLE_kronMat_right_state hΔ₀ hρ₁
  have ht2 : DualTraceNormLE (kronMat ρ₀ Δ₁) (m₁ * ε) :=
    dualTraceNormLE_kronMat_left_state hρ₀ hΔ₁
  have ht3 : DualTraceNormLE (kronMat Δ₀ Δ₁) ((m₀ * ε) * (m₁ * ε)) := by
    have hf := dualTraceNormLE_of_frobNorm (kronMat Δ₀ Δ₁)
    rw [Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), frobNorm_kronMat] at hf
    have hf0 : frobNorm Δ₀ ≤ (Fintype.card α : ℝ) * ε :=
      frobNorm_le_of_entry_le_sq hε (fun i j => by simpa [Δ₀, Matrix.sub_apply] using h0 i j)
    have hf1 : frobNorm Δ₁ ≤ (Fintype.card β : ℝ) * ε :=
      frobNorm_le_of_entry_le_sq hε (fun i j => by simpa [Δ₁, Matrix.sub_apply] using h1 i j)
    refine dualTraceNormLE_mono hf ?_
    have hA : Real.sqrt (Fintype.card α) * frobNorm Δ₀ ≤ m₀ * ε := by
      calc Real.sqrt (Fintype.card α) * frobNorm Δ₀
          ≤ Real.sqrt (Fintype.card α) * ((Fintype.card α : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left hf0 (Real.sqrt_nonneg _)
        _ = (Real.sqrt (Fintype.card α) * (Fintype.card α : ℝ)) * ε := by ring
        _ ≤ m₀ * ε := mul_le_mul_of_nonneg_right hm₀ hε
    have hB : Real.sqrt (Fintype.card β) * frobNorm Δ₁ ≤ m₁ * ε := by
      calc Real.sqrt (Fintype.card β) * frobNorm Δ₁
          ≤ Real.sqrt (Fintype.card β) * ((Fintype.card β : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left hf1 (Real.sqrt_nonneg _)
        _ = (Real.sqrt (Fintype.card β) * (Fintype.card β : ℝ)) * ε := by ring
        _ ≤ m₁ * ε := mul_le_mul_of_nonneg_right hm₁ hε
    have hmul := mul_le_mul hA hB (mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg _))
      (mul_nonneg ((mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)).trans hm₀) hε)
    linarith
  rw [hsplit]
  refine dualTraceNormLE_mono (dualTraceNormLE_add (dualTraceNormLE_add ht1 ht2) ht3) ?_
  have hm₀_nn : 0 ≤ m₀ := (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)).trans hm₀
  have hm₁_nn : 0 ≤ m₁ := (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)).trans hm₁
  have hmax0 : m₀ ≤ max m₀ m₁ := le_max_left _ _
  have hmax1 : m₁ ≤ max m₀ m₁ := le_max_right _ _
  have hprod : (m₀ * ε) * (m₁ * ε) ≤ max m₀ m₁ * ε := by
    calc (m₀ * ε) * (m₁ * ε)
        ≤ (max m₀ m₁ * ε) * (max m₀ m₁ * ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hmax0 hε) (mul_le_mul_of_nonneg_right hmax1 hε)
            (mul_nonneg hm₁_nn hε) (mul_nonneg (hm₀_nn.trans hmax0) hε)
      _ ≤ 1 * (max m₀ m₁ * ε) := mul_le_mul_of_nonneg_right hsmall (mul_nonneg (hm₀_nn.trans hmax0) hε)
      _ = max m₀ m₁ * ε := one_mul _
  nlinarith

/-- **Step 3 gate error bound**: replacing one or two unitary gates `G` by `Gtilde` with
`‖Gtilde - G‖_op ≤ 0.51 d` (`d ≤ 1/50`) changes `Uᴴ E U` in operator norm by at most `12 d ‖E‖_op`. -/
theorem opNormLE_gate_conj_sub_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U Utilde E : Matrix κ κ ℂ} {d cE : ℝ}
    (hU : Uᴴ * U = 1) (hd0 : 0 ≤ d) (hd50 : d ≤ 1 / 50)
    (hdiff : OpNormLE (Utilde - U) (0.51 * d)) (hE : OpNormLE E cE) :
    OpNormLE (Utildeᴴ * E * Utilde - Uᴴ * E * U) (6 * d * cE) := by
  let Δ := Utilde - U
  have hsplit : Utildeᴴ * E * Utilde - Uᴴ * E * U =
      Δᴴ * E * U + Uᴴ * E * Δ + Δᴴ * E * Δ := by
    have hUt : Utilde = U + Δ := by simp [Δ]
    rw [hUt, Matrix.conjTranspose_add]
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  rw [hsplit]
  have hU1 := opNormLE_of_unitary hU
  have h1 := opNormLE_mul (opNormLE_mul (opNormLE_conjTranspose hdiff) hE) hU1
  have h2 := opNormLE_mul (opNormLE_mul (opNormLE_conjTranspose hU1) hE) hdiff
  have h3 := opNormLE_mul (opNormLE_mul (opNormLE_conjTranspose hdiff) hE) hdiff
  refine opNormLE_mono (opNormLE_add (opNormLE_add h1 h2) h3) ?_
  have hcE0 : 0 ≤ cE := hE.1
  nlinarith [mul_nonneg hd0 hcE0, mul_le_mul_of_nonneg_right hd50 (mul_nonneg hd0 hcE0)]

theorem opNormLE_gate_conj_sub_two {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U₁ U₂ Utilde₁ Utilde₂ E : Matrix κ κ ℂ} {d cE : ℝ}
    (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) (hd0 : 0 ≤ d) (hd50 : d ≤ 1 / 50)
    (hdiff₁ : OpNormLE (Utilde₁ - U₁) (0.51 * d))
    (hdiff₂ : OpNormLE (Utilde₂ - U₂) (0.51 * d))
    (hE : OpNormLE E cE) :
    OpNormLE ((Utilde₁ * Utilde₂)ᴴ * E * (Utilde₁ * Utilde₂) - (U₁ * U₂)ᴴ * E * (U₁ * U₂))
      (6 * d * cE) := by
  let U := U₁ * U₂
  let Utilde := Utilde₁ * Utilde₂
  have hU : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U₁ᴴ, hU₁, Matrix.one_mul, hU₂]
  have hUdiff : OpNormLE (Utilde - U) (1.03 * d) := by
    have hsplit : Utilde - U = (Utilde₁ - U₁) * U₂ + U₁ * (Utilde₂ - U₂) + (Utilde₁ - U₁) * (Utilde₂ - U₂) := by
      simp only [Utilde, U, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hsplit]
    have h1 := opNormLE_mul hdiff₁ (opNormLE_of_unitary hU₂)
    have h2 := opNormLE_mul (opNormLE_of_unitary hU₁) hdiff₂
    have h3 := opNormLE_mul hdiff₁ hdiff₂
    refine opNormLE_mono (opNormLE_add (opNormLE_add h1 h2) h3) ?_
    nlinarith
  let Δ := Utilde - U
  have hsplit : Utildeᴴ * E * Utilde - Uᴴ * E * U =
      Δᴴ * E * U + Uᴴ * E * Δ + Δᴴ * E * Δ := by
    have hUt : Utilde = U + Δ := by simp [Δ]
    rw [hUt, Matrix.conjTranspose_add]
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  rw [hsplit]
  have hU1 := opNormLE_of_unitary hU
  have h1 := opNormLE_mul (opNormLE_mul (opNormLE_conjTranspose hUdiff) hE) hU1
  have h2 := opNormLE_mul (opNormLE_mul (opNormLE_conjTranspose hU1) hE) hUdiff
  have h3 := opNormLE_mul (opNormLE_mul (opNormLE_conjTranspose hUdiff) hE) hUdiff
  refine opNormLE_mono (opNormLE_add (opNormLE_add h1 h2) h3) ?_
  have hcE0 : 0 ≤ cE := hE.1
  nlinarith [mul_nonneg hd0 hcE0, mul_le_mul_of_nonneg_right hd50 (mul_nonneg hd0 hcE0)]

end J1J2NeelLRO
