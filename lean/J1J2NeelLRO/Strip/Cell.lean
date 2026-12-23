-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Strip.Chain
import all J1J2NeelLRO.Strip.Chain
public import J1J2NeelLRO.Defs

/-!
# From the tensors of the sites to the tensors of a cell
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

/-- Splits a word of length `n + 1` into its first letter and its tail. -/
private def cellFinSuccEquiv (n : ℕ) : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun s := (s 0, Fin.tail s)
  left_inv p := by
    rcases p with ⟨a, t⟩
    exact Prod.ext (by simp [Fin.cons_zero]) (funext fun j => by simp [Fin.tail, Fin.cons_succ])
  right_inv s := by
    funext i
    exact Fin.cases (by simp [Fin.cons_zero]) (fun j => by simp [Fin.tail, Fin.cons_succ]) i

private theorem cellFinSuccEquiv_apply (n : ℕ) (p : Bool × (Fin n → Bool)) :
    cellFinSuccEquiv n p = Fin.cons p.1 p.2 := rfl

private theorem cell_list_ofFn_prod_cons {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (B : Fin (n + 1) → Bool → Matrix κ κ ℂ) (p : Bool × (Fin n → Bool)) :
    (List.ofFn fun i => B i (cellFinSuccEquiv n p i)).prod =
      B 0 p.1 * (List.ofFn fun i => B i.succ (p.2 i)).prod := by
  rw [List.ofFn_succ, List.prod_cons]
  simp only [cellFinSuccEquiv_apply, Function.comp_def, Fin.cons_zero, Fin.cons_succ]

/-- The product of `n` normalized tensors is normalized, by induction on `n`. -/
theorem sum_prod_mul_conjTranspose {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ} (B : Fin n → Bool → Matrix κ κ ℂ)
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1) :
    ∑ s : Fin n → Bool, (List.ofFn fun i => B i (s i)).prod * ((List.ofFn fun i => B i (s i)).prod)ᴴ = 1 := by
  induction n with
  | zero =>
    simp [List.ofFn_zero, Fintype.card_fun]
  | succ n ih =>
    rw [← Fintype.sum_equiv (cellFinSuccEquiv n)
      (fun p => (B 0 p.1 * (List.ofFn fun i => B i.succ (p.2 i)).prod) *
        (B 0 p.1 * (List.ofFn fun i => B i.succ (p.2 i)).prod)ᴴ)
      (fun s => (List.ofFn fun i => B i (s i)).prod * ((List.ofFn fun i => B i (s i)).prod)ᴴ)
      (fun p => by simp only [cell_list_ofFn_prod_cons])]
    rw [Fintype.sum_prod_type]
    have hinner (a : Bool) :
        ∑ t : Fin n → Bool,
            (B 0 a * (List.ofFn fun i => B i.succ (t i)).prod) *
              (B 0 a * (List.ofFn fun i => B i.succ (t i)).prod)ᴴ =
          B 0 a * (B 0 a)ᴴ := by
      calc
        ∑ t : Fin n → Bool,
            (B 0 a * (List.ofFn fun i => B i.succ (t i)).prod) *
              (B 0 a * (List.ofFn fun i => B i.succ (t i)).prod)ᴴ
          = ∑ t : Fin n → Bool,
              B 0 a * ((List.ofFn fun i => B i.succ (t i)).prod *
                ((List.ofFn fun i => B i.succ (t i)).prod)ᴴ) * (B 0 a)ᴴ := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = B 0 a * (∑ t : Fin n → Bool,
              (List.ofFn fun i => B i.succ (t i)).prod *
                ((List.ofFn fun i => B i.succ (t i)).prod)ᴴ) * (B 0 a)ᴴ := by
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = B 0 a * 1 * (B 0 a)ᴴ := by
            rw [ih (fun i => B i.succ) (fun i => hB i.succ)]
        _ = B 0 a * (B 0 a)ᴴ := by
            rw [Matrix.mul_one]
    simp_rw [hinner]
    exact hB 0

private theorem cell_transfer_prod_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Fin 0 → Bool → Matrix κ κ ℂ) (τ : Matrix κ κ ℂ) :
    transfer (fun s : Fin 0 → Bool => (List.ofFn fun i => B i (s i)).prod) τ = τ := by
  simp [transfer, List.ofFn_zero, Fintype.card_fun]

private theorem cell_transfer_prod_succ {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (B : Fin (n + 1) → Bool → Matrix κ κ ℂ) (τ : Matrix κ κ ℂ) :
    transfer (fun s : Fin (n + 1) → Bool => (List.ofFn fun i => B i (s i)).prod) τ =
      transfer (fun t : Fin n → Bool => (List.ofFn fun i => B i.succ (t i)).prod)
        (transfer (B 0) τ) := by
  unfold transfer
  rw [← Fintype.sum_equiv (cellFinSuccEquiv n)
    (fun p => (B 0 p.1 * (List.ofFn fun i => B i.succ (p.2 i)).prod)ᴴ * τ *
      (B 0 p.1 * (List.ofFn fun i => B i.succ (p.2 i)).prod))
    (fun s => ((List.ofFn fun i => B i (s i)).prod)ᴴ * τ *
      (List.ofFn fun i => B i (s i)).prod)
    (fun p => by simp only [cell_list_ofFn_prod_cons])]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  calc
    ∑ a : Bool, (B 0 a * (List.ofFn fun i => B i.succ (t i)).prod)ᴴ * τ *
        (B 0 a * (List.ofFn fun i => B i.succ (t i)).prod)
      = ∑ a : Bool, ((List.ofFn fun i => B i.succ (t i)).prod)ᴴ *
          ((B 0 a)ᴴ * τ * B 0 a) * (List.ofFn fun i => B i.succ (t i)).prod := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = ((List.ofFn fun i => B i.succ (t i)).prod)ᴴ *
          (∑ a : Bool, (B 0 a)ᴴ * τ * B 0 a) * (List.ofFn fun i => B i.succ (t i)).prod := by
        rw [Finset.mul_sum, Finset.sum_mul]

private theorem cell_traceNormLE_zero {κ : Type*} [Fintype κ] [DecidableEq κ] :
    TraceNormLE (0 : Matrix κ κ ℂ) 0 :=
  ⟨0, 0, PosSemidef.zero, PosSemidef.zero, by simp, by simp⟩

private theorem cell_traceNormLE_add {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X Y : Matrix κ κ ℂ} {ε₁ ε₂ : ℝ} (hX : TraceNormLE X ε₁) (hY : TraceNormLE Y ε₂) :
    TraceNormLE (X + Y) (ε₁ + ε₂) := by
  rcases hX with ⟨P₁, Q₁, hP₁, hQ₁, hXY₁, htr₁⟩
  rcases hY with ⟨P₂, Q₂, hP₂, hQ₂, hXY₂, htr₂⟩
  refine ⟨P₁ + P₂, Q₁ + Q₂, hP₁.add hP₂, hQ₁.add hQ₂, ?_, ?_⟩
  · rw [hXY₁, hXY₂]
    abel
  · rw [Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re]
    linarith

private theorem cell_traceNormLE_transfer {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
    {A : α → Matrix κ κ ℂ} (hA : ∑ s, A s * (A s)ᴴ = 1) {X : Matrix κ κ ℂ} {ε : ℝ}
    (hX : TraceNormLE X ε) : TraceNormLE (transfer A X) ε := by
  rcases hX with ⟨P, Q, hP, hQ, hPQ, htr⟩
  refine ⟨transfer A P, transfer A Q, transfer_posSemidef hP, transfer_posSemidef hQ, ?_, ?_⟩
  · rw [hPQ, transfer_sub]
  · rw [trace_transfer hA P, trace_transfer hA Q]
    exact htr

/-- The drift of `n` sites: if each site carries `σ_i` to `σ_(i+1)` up to an error of trace norm `ε_i`, then the product carries `σ_0` to
`σ_n` up to an error of trace norm `∑ ε_i`, because each site is positive and keeps the trace. -/
theorem traceNormLE_transfer_prod {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ} (B : Fin n → Bool → Matrix κ κ ℂ)
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1) (σ : ℕ → Matrix κ κ ℂ) (ε : Fin n → ℝ)
    (h : ∀ i : Fin n, TraceNormLE (∑ s, (B i s)ᴴ * σ i * B i s - σ (i + 1)) (ε i)) :
    TraceNormLE (transfer (fun s : Fin n → Bool => (List.ofFn fun i => B i (s i)).prod) (σ 0) - σ n) (∑ i, ε i) := by
  induction n generalizing σ with
  | zero =>
    rw [cell_transfer_prod_zero, sub_self, Fin.sum_univ_zero]
    exact cell_traceNormLE_zero
  | succ n ih =>
    let prod' : (Fin n → Bool) → Matrix κ κ ℂ := fun t => (List.ofFn fun i => B i.succ (t i)).prod
    have hprod' : ∑ t, prod' t * (prod' t)ᴴ = 1 :=
      sum_prod_mul_conjTranspose (fun i => B i.succ) (fun i => hB i.succ)
    have h0 : TraceNormLE (transfer (B 0) (σ 0) - σ 1) (ε 0) := by
      simpa [transfer] using h 0
    have hstep : TraceNormLE (transfer prod' (transfer (B 0) (σ 0) - σ 1)) (ε 0) :=
      cell_traceNormLE_transfer hprod' h0
    have htail : TraceNormLE (transfer prod' (σ 1) - σ (n + 1)) (∑ i : Fin n, ε i.succ) :=
      ih (fun i => B i.succ) (fun i => hB i.succ) (fun k => σ (k + 1))
        (fun i => ε i.succ) (fun i => h i.succ)
    have hsum := cell_traceNormLE_add hstep htail
    rw [Fin.sum_univ_succ]
    have heq :
        transfer (fun s : Fin (n + 1) → Bool => (List.ofFn fun i => B i (s i)).prod) (σ 0) - σ (n + 1) =
          transfer prod' (transfer (B 0) (σ 0) - σ 1) + (transfer prod' (σ 1) - σ (n + 1)) := by
      rw [cell_transfer_prod_succ, transfer_sub]
      dsimp only [prod']
      abel
    rw [heq]
    exact hsum

variable {D : ℕ} {B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}

theorem sum_cellTensor (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1) : ∑ s, cellTensor B s * (cellTensor B s)ᴴ = 1 :=
  sum_prod_mul_conjTranspose B hB

/-- One cell moves the density matrix on its left bond by at most `δ` in trace norm. Both parts of the difference have the same trace. -/
theorem cell_drift (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1) {p : Fin 24 → Fin D → ℝ} (hp : ∀ i, ∑ a, p i a = 1) {ε : Fin 24 → ℝ} {δ : ℝ}
    (h : ∀ i, TraceNormLE (∑ s, (B i s)ᴴ * diagonal (fun a => (p i a : ℂ)) * B i s - diagonal (fun a => (p (i + 1) a : ℂ))) (ε i))
    (hε : ∑ i, ε i ≤ δ) :
    ∃ P Q : Matrix (Fin D) (Fin D) ℂ, P.PosSemidef ∧ Q.PosSemidef ∧
      transfer (cellTensor B) (diagonal (fun a => (p 0 a : ℂ))) - diagonal (fun a => (p 0 a : ℂ)) = P - Q ∧
      P.trace.re ≤ δ / 2 ∧ Q.trace.re ≤ δ / 2 := by
  let σ : ℕ → Matrix (Fin D) (Fin D) ℂ := fun k => diagonal (fun a => (p (Fin.ofNat 24 k) a : ℂ))
  have hmod (i : Fin 24) : Fin.ofNat 24 (i : ℕ) = i := by
    ext
    exact Nat.mod_eq_of_lt i.isLt
  have hmod_succ (i : Fin 24) : Fin.ofNat 24 ((i : ℕ) + 1) = i + 1 := by
    ext
    rw [Fin.val_add]
    rfl
  have h24 : Fin.ofNat 24 24 = 0 := by decide
  have h0 : Fin.ofNat 24 0 = 0 := by decide
  have hcell : cellTensor B = fun s : Fin 24 → Bool => (List.ofFn fun i => B i (s i)).prod := rfl
  have htr : TraceNormLE (transfer (cellTensor B) (diagonal (fun a => (p 0 a : ℂ))) -
      diagonal (fun a => (p 0 a : ℂ))) (∑ i, ε i) := by
    have h' := traceNormLE_transfer_prod B hB σ ε (fun i => by
      simpa only [σ, hmod i, hmod_succ i] using h i)
    simpa only [σ, h0, h24, hcell] using h'
  rcases htr with ⟨P, Q, hP, hQ, hdiff, hsum⟩
  have htrace_eq : P.trace = Q.trace := by
    have hsub : (P - Q).trace = 0 := by
      rw [← hdiff, Matrix.trace_sub, trace_transfer (sum_cellTensor hB), sub_self]
    rw [Matrix.trace_sub] at hsub
    exact sub_eq_zero.mp hsub
  have hre_eq : P.trace.re = Q.trace.re := congrArg Complex.re htrace_eq
  refine ⟨P, Q, hP, hQ, hdiff, ?_, ?_⟩ <;> linarith

end J1J2NeelLRO
