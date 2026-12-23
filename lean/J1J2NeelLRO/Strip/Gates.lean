-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Spin.Embed

/-!
# Conjugation with a product of commuting gates
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

/-- Gates that commute with the observable drop out. Let `W i` be unitary matrices that commute with each other. If `X` commutes with `W i` for
all `i` outside of `s`, then only the gates of `s` act on `X`. -/
theorem conj_noncommProd {n ι : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι] (I s : Finset ι) (hs : s ⊆ I)
    (W : ι → Matrix n n ℂ) (hW : ∀ i ∈ I, (W i)ᴴ * W i = 1) (hc : ∀ i j, Commute (W i) (W j)) {X : Matrix n n ℂ}
    (hX : ∀ i ∈ I, i ∉ s → W i * X = X * W i) :
    (I.noncommProd W fun i _ j _ _ => hc i j)ᴴ * X * (I.noncommProd W fun i _ j _ _ => hc i j) =
      (s.noncommProd W fun i _ j _ _ => hc i j)ᴴ * X * (s.noncommProd W fun i _ j _ _ => hc i j) := by
  have h1 : (I.noncommProd W fun i _ j _ _ => hc i j) =
      ((I \ s).noncommProd W fun i _ j _ _ => hc i j) * s.noncommProd W fun i _ j _ _ => hc i j := by
    rw [← Finset.noncommProd_union_of_disjoint Finset.sdiff_disjoint W fun i _ j _ _ => hc i j]
    exact Finset.noncommProd_congr (Finset.sdiff_union_of_subset hs).symm (fun _ _ => rfl) _
  have h2 : Commute X ((I \ s).noncommProd W fun i _ j _ _ => hc i j) :=
    Finset.noncommProd_commute _ _ _ _ fun i hi => (hX i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2).symm
  have h3 : ((I \ s).noncommProd W fun i _ j _ _ => hc i j)ᴴ * ((I \ s).noncommProd W fun i _ j _ _ => hc i j) = 1 := by
    refine Finset.noncommProd_induction _ _ _ (fun M : Matrix n n ℂ => Mᴴ * M = 1) ?_ (by simp) fun i hi => hW i (Finset.mem_sdiff.mp hi).1
    intro A B hA hB
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul, hB]
  have key : ∀ P Q : Matrix n n ℂ, Commute X P → Pᴴ * P = 1 → (P * Q)ᴴ * X * (P * Q) = Qᴴ * X * Q := by
    intro P Q h2 h3
    rw [Matrix.conjTranspose_mul]
    calc Qᴴ * Pᴴ * X * (P * Q) = Qᴴ * (Pᴴ * (X * P)) * Q := by simp only [Matrix.mul_assoc]
      _ = Qᴴ * (Pᴴ * P * X) * Q := by rw [h2.eq, Matrix.mul_assoc Pᴴ]
      _ = Qᴴ * X * Q := by rw [h3, Matrix.one_mul]
  rw [h1]
  exact key _ _ h2 h3

theorem noncommProd_unitary {n ι : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι] (I : Finset ι)
    (W : ι → Matrix n n ℂ) (hW : ∀ i ∈ I, (W i)ᴴ * W i = 1) (hc : ∀ i j, Commute (W i) (W j)) :
    (I.noncommProd W fun i _ j _ _ => hc i j)ᴴ * (I.noncommProd W fun i _ j _ _ => hc i j) = 1 := by
  refine Finset.noncommProd_induction _ _ _ (fun M : Matrix n n ℂ => Mᴴ * M = 1) ?_ (by simp) hW
  intro A B hA hB
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul, hB]

end J1J2NeelLRO
