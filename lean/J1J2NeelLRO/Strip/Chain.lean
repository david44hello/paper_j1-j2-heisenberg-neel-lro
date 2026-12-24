-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Strip.Exchange

/-!
# Matrix product states of a chain
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder MatrixOrder

namespace J1J2NeelLRO

/-! `A s` is a matrix for each letter `s` of a finite alphabet. The state of a chain of `n` letters starts with the density matrix
`τ` on the left bond, and its right bond is traced out. -/

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

/-- The product `A_(w_1) ⋯ A_(w_n)`. -/
def chainProd (A : α → Matrix κ κ ℂ) {n : ℕ} (w : Fin n → α) : Matrix κ κ ℂ := (List.ofFn fun i => A (w i)).prod

/-- The state of the chain, a matrix on the words of length `n`. -/
def chainState (A : α → Matrix κ κ ℂ) (τ : Matrix κ κ ℂ) (n : ℕ) : Matrix (Fin n → α) (Fin n → α) ℂ := fun w v =>
  (τ * chainProd A w * (chainProd A v)ᴴ).trace

/-- The transfer map `τ ↦ ∑_s A_s^* τ A_s`. -/
def transfer (A : α → Matrix κ κ ℂ) (τ : Matrix κ κ ℂ) : Matrix κ κ ℂ := ∑ s, (A s)ᴴ * τ * A s

/-- `Z ↦ ∑_(s,t) X(t,s) A_s Z A_t^*`. -/
def dress (A : α → Matrix κ κ ℂ) (X : Matrix α α ℂ) (Z : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  ∑ s, ∑ t, X t s • (A s * Z * (A t)ᴴ)

/-- The matrix `X` acting on the letter number `j` of the words. -/
def atPlace {n : ℕ} (j : Fin n) (X : Matrix α α ℂ) : Matrix (Fin n → α) (Fin n → α) ℂ := fun w v =>
  if ∀ i, i ≠ j → w i = v i then X (w j) (v j) else 0

variable {A : α → Matrix κ κ ℂ}

/-- A sum over the words of length `n + 1` is a sum over the first letter and the rest. -/
private theorem sum_words_succ {β : Type*} [AddCommMonoid β] {n : ℕ} (f : (Fin (n + 1) → α) → β) :
    ∑ w, f w = ∑ s, ∑ w : Fin n → α, f (Fin.cons s w) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).sum_comp, Fintype.sum_prod_type]
  rfl

private theorem chainProd_zero (A : α → Matrix κ κ ℂ) (w : Fin 0 → α) : chainProd A w = 1 := by
  simp [chainProd]

private theorem chainProd_cons (A : α → Matrix κ κ ℂ) {n : ℕ} (s : α) (w : Fin n → α) :
    chainProd A (Fin.cons s w : Fin (n + 1) → α) = A s * chainProd A w := by
  simp [chainProd, List.ofFn_succ]

/-- `∑_(w,v) M(v,w) A_w A_v^*`. -/
private def dressWords (A : α → Matrix κ κ ℂ) {n : ℕ} (M : Matrix (Fin n → α) (Fin n → α) ℂ) : Matrix κ κ ℂ :=
  ∑ w, ∑ v, M v w • (chainProd A w * (chainProd A v)ᴴ)

/-- `X` on the first letter and `M` on the others. -/
private def consOp {n : ℕ} (X : Matrix α α ℂ) (M : Matrix (Fin n → α) (Fin n → α) ℂ) :
    Matrix (Fin (n + 1) → α) (Fin (n + 1) → α) ℂ := fun w v => X (w 0) (v 0) * M (fun i => w i.succ) fun i => v i.succ

private theorem trace_chainState_mul (A : α → Matrix κ κ ℂ) (τ : Matrix κ κ ℂ) {n : ℕ} (M : Matrix (Fin n → α) (Fin n → α) ℂ) :
    (chainState A τ n * M).trace = (τ * dressWords A M).trace := by
  simp only [dressWords, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := chainState A τ n), chainState]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  rw [smul_eq_mul, mul_comm, Matrix.mul_assoc]

private theorem dressWords_consOp (A : α → Matrix κ κ ℂ) {n : ℕ} (X : Matrix α α ℂ) (M : Matrix (Fin n → α) (Fin n → α) ℂ) :
    dressWords A (consOp X M) = dress A X (dressWords A M) := by
  unfold dressWords dress
  rw [sum_words_succ]
  simp only [sum_words_succ (n := n) (β := Matrix κ κ ℂ)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [consOp, Fin.cons_zero, Fin.cons_succ, chainProd_cons, Matrix.conjTranspose_mul, Finset.mul_sum, Finset.sum_mul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

private theorem atPlace_zero {n : ℕ} (X : Matrix α α ℂ) : atPlace (0 : Fin (n + 1)) X = consOp X 1 := by
  ext w v
  simp only [atPlace, consOp, Matrix.one_apply]
  by_cases h : ∀ i, i ≠ 0 → w i = v i
  · rw [if_pos h, if_pos (funext fun i => h i.succ (Fin.succ_ne_zero i)), mul_one]
  · rw [if_neg h, if_neg, mul_zero]
    intro h'
    apply h
    intro i hi
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    exact congrFun h' k

private theorem atPlace_succ {n : ℕ} (j : Fin n) (X : Matrix α α ℂ) : atPlace j.succ X = consOp 1 (atPlace j X) := by
  ext w v
  simp only [atPlace, consOp, Matrix.one_apply]
  by_cases h : ∀ i, i ≠ j.succ → w i = v i
  · rw [if_pos h, if_pos (h 0 (Fin.succ_ne_zero j).symm), one_mul, if_pos]
    exact fun i hi => h i.succ fun hc => hi (Fin.succ_injective _ hc)
  · rw [if_neg h]
    by_cases h0 : w 0 = v 0
    · rw [if_pos h0, one_mul, if_neg]
      intro h'
      apply h
      intro i hi
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · exact h0
      · exact h' k fun hc => hi (by rw [hc])
    · rw [if_neg h0, zero_mul]

private theorem consOp_mul {n : ℕ} (X Y : Matrix α α ℂ) (M N : Matrix (Fin n → α) (Fin n → α) ℂ) :
    consOp X M * consOp Y N = consOp (X * Y) (M * N) := by
  ext w v
  rw [Matrix.mul_apply, sum_words_succ]
  simp only [consOp, Fin.cons_zero, Fin.cons_succ, Matrix.mul_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun z _ => by ring

private theorem dressWords_one {A : α → Matrix κ κ ℂ} (hA : ∑ s, A s * (A s)ᴴ = 1) (n : ℕ) :
    dressWords A (1 : Matrix (Fin n → α) (Fin n → α) ℂ) = 1 := by
  have h : ∀ n, ∑ w : Fin n → α, chainProd A w * (chainProd A w)ᴴ = 1 := by
    intro n
    induction n with
    | zero => simp [chainProd_zero]
    | succ n ih =>
      rw [sum_words_succ]
      simp only [chainProd_cons, Matrix.conjTranspose_mul]
      calc ∑ s, ∑ w : Fin n → α, A s * chainProd A w * ((chainProd A w)ᴴ * (A s)ᴴ) =
            ∑ s, A s * (∑ w : Fin n → α, chainProd A w * (chainProd A w)ᴴ) * (A s)ᴴ := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun w _ => by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [ih]; simpa using hA
  rw [← h n]
  unfold dressWords
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single w]
  · rw [Matrix.one_apply_eq, one_smul]
  · intro v _ hv
    rw [Matrix.one_apply_ne hv, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem trace_dress_one (A : α → Matrix κ κ ℂ) (τ Z : Matrix κ κ ℂ) : (τ * dress A 1 Z).trace = (transfer A τ * Z).trace := by
  have h : dress A 1 Z = ∑ s, A s * Z * (A s)ᴴ := by
    unfold dress
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single s]
    · rw [Matrix.one_apply_eq, one_smul]
    · intro v _ hv
      rw [Matrix.one_apply_ne hv, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h, transfer, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_assoc (A s)ᴴ, Matrix.mul_assoc (A s)ᴴ, Matrix.trace_mul_comm (A s)ᴴ]
  simp only [Matrix.mul_assoc]

theorem transfer_posSemidef {τ : Matrix κ κ ℂ} (hτ : τ.PosSemidef) : (transfer A τ).PosSemidef := by
  exact Matrix.posSemidef_sum _ fun s _ => hτ.conjTranspose_mul_mul_same (A s)

theorem trace_transfer (hA : ∑ s, A s * (A s)ᴴ = 1) (τ : Matrix κ κ ℂ) : (transfer A τ).trace = τ.trace := by
  have h : ∀ s, ((A s)ᴴ * τ * A s).trace = (τ * (A s * (A s)ᴴ)).trace := fun s => by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [transfer, Matrix.trace_sum]
  simp only [h]
  rw [← Matrix.trace_sum, ← Finset.mul_sum, hA, Matrix.mul_one]

theorem transfer_sub (τ τ' : Matrix κ κ ℂ) : transfer A (τ - τ') = transfer A τ - transfer A τ' := by
  simp only [transfer, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

theorem chainState_posSemidef {τ : Matrix κ κ ℂ} (hτ : τ.PosSemidef) (n : ℕ) : (chainState A τ n).PosSemidef := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hτ.nonneg
  rw [Matrix.star_eq_conjTranspose] at hC
  have h : chainState A τ n = (Matrix.of fun (w : Fin n → α) (q : κ × κ) => (C * chainProd A w) q.1 q.2) *
      (Matrix.of fun (w : Fin n → α) (q : κ × κ) => (C * chainProd A w) q.1 q.2)ᴴ := by
    ext w v
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply, Matrix.conjTranspose_apply]
    have h1 : chainState A τ n w v = ((C * chainProd A w) * (C * chainProd A v)ᴴ).trace := by
      rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ Cᴴ]
      simp only [chainState, hC, Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := C * chainProd A w), Matrix.conjTranspose_apply]
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem trace_chainState (hA : ∑ s, A s * (A s)ᴴ = 1) (τ : Matrix κ κ ℂ) (n : ℕ) : (chainState A τ n).trace = τ.trace := by
  have h := trace_chainState_mul A τ (1 : Matrix (Fin n → α) (Fin n → α) ℂ)
  rwa [Matrix.mul_one, dressWords_one hA, Matrix.mul_one] at h

/-- The expectation of a product of operators on two neighboring letters. -/
theorem trace_chainState_two (hA : ∑ s, A s * (A s)ᴴ = 1) (τ : Matrix κ κ ℂ) {n : ℕ} (j : ℕ) (hj : j + 1 < n)
    (X Y : Matrix α α ℂ) :
    (chainState A τ n * (atPlace ⟨j, by omega⟩ X * atPlace ⟨j + 1, hj⟩ Y)).trace =
      ((transfer A)^[j] τ * dress A X (dress A Y 1)).trace := by
  rw [trace_chainState_mul]
  induction n generalizing τ j with
  | zero => exact absurd hj (by omega)
  | succ n ih =>
    cases j with
    | zero =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h1 : (⟨0 + 1, hj⟩ : Fin (m + 1 + 1)) = Fin.succ 0 := rfl
      have h0 : (⟨0, by omega⟩ : Fin (m + 1 + 1)) = 0 := rfl
      rw [h0, h1, atPlace_zero, atPlace_succ, atPlace_zero, consOp_mul, Matrix.mul_one, Matrix.one_mul, dressWords_consOp,
        dressWords_consOp, dressWords_one hA]
      rfl
    | succ j =>
      have h1 : (⟨j + 1 + 1, hj⟩ : Fin (n + 1)) = Fin.succ ⟨j + 1, by omega⟩ := rfl
      have h0 : (⟨j + 1, by omega⟩ : Fin (n + 1)) = Fin.succ ⟨j, by omega⟩ := rfl
      rw [h0, h1, atPlace_succ, atPlace_succ, consOp_mul, Matrix.mul_one, dressWords_consOp, trace_dress_one,
        ih _ j (by omega), Function.iterate_succ_apply]

/-- **Drift.** If one step moves `σ` by a difference of two positive semidefinite matrices with traces at most `η`, then `j` steps move
it by such a difference with traces at most `j η`. -/
theorem drift (hA : ∑ s, A s * (A s)ᴴ = 1) {σ P Q : Matrix κ κ ℂ} {η : ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (h : transfer A σ - σ = P - Q) (hPη : P.trace.re ≤ η) (hQη : Q.trace.re ≤ η) (j : ℕ) :
    ∃ P' Q' : Matrix κ κ ℂ, P'.PosSemidef ∧ Q'.PosSemidef ∧ (transfer A)^[j] σ - σ = P' - Q' ∧
      P'.trace.re ≤ j * η ∧ Q'.trace.re ≤ j * η := by
  induction j with
  | zero => exact ⟨0, 0, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, by simp, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨P', Q', hP', hQ', h1, h2, h3⟩ := ih
    refine ⟨transfer A P' + P, transfer A Q' + Q, (transfer_posSemidef hP').add hP, (transfer_posSemidef hQ').add hQ, ?_, ?_, ?_⟩
    · have h4 : transfer A ((transfer A)^[j] σ) - transfer A σ = transfer A P' - transfer A Q' := by
        rw [← transfer_sub, h1, transfer_sub]
      rw [Function.iterate_succ_apply']
      calc transfer A ((transfer A)^[j] σ) - σ = (transfer A ((transfer A)^[j] σ) - transfer A σ) + (transfer A σ - σ) := by abel
        _ = _ := by rw [h4, h]; abel
    · rw [Matrix.trace_add, trace_transfer hA, Complex.add_re]
      push_cast
      linarith
    · rw [Matrix.trace_add, trace_transfer hA, Complex.add_re]
      push_cast
      linarith

end J1J2NeelLRO
