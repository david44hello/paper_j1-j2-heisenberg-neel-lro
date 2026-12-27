-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Strip.Chain
public import J1J2NeelLRO.Spin.Embed
import all J1J2NeelLRO.Strip.Chain

/-!
# Several independent strips
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace J1J2NeelLRO

/-! `S` is the set of the sites of a cell. A slab has `K` strips of `n` cells each, and the site `(k, j, i)` is the site `i` of the cell `j` of
the strip `k`. The strip `k` starts with the density matrix `τ k` on its left bond. -/

variable {S κ : Type*} [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ]

/-- The state of independent strips. -/
def slabState (A : Conf S → Matrix κ κ ℂ) {K : ℕ} (n : ℕ) (τ : Fin K → Matrix κ κ ℂ) : Op (Fin K × Fin n × S) := fun s t =>
  ∏ k, (τ k * chainProd A (fun j i => s (k, j, i)) * (chainProd A (fun j i => t (k, j, i)))ᴴ).trace

variable {A : Conf S → Matrix κ κ ℂ}

section Product

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The words of the strips of a configuration of the slab. -/
private def strips (K n : ℕ) (S : Type*) : Conf (Fin K × Fin n × S) ≃ (Fin K → Fin n → Conf S) where
  toFun s k j i := s (k, j, i)
  invFun f x := f x.1 x.2.1 x.2.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- A product operator over the strips. -/
private def stripProd {K n : ℕ} (M : Fin K → Matrix (Fin n → Conf S) (Fin n → Conf S) ℂ) : Op (Fin K × Fin n × S) := fun s t =>
  ∏ k, M k (strips K n S s k) (strips K n S t k)

private theorem sum_strips {K n : ℕ} (f : Fin K → (Fin n → Conf S) → ℂ) :
    ∑ s : Conf (Fin K × Fin n × S), ∏ k, f k (strips K n S s k) = ∏ k, ∑ w, f k w := by
  classical
  rw [(strips K n S).sum_comp (fun g => ∏ k, f k (g k)), Finset.prod_univ_sum, Fintype.piFinset_univ]

private theorem stripProd_mul {K n : ℕ} (M N : Fin K → Matrix (Fin n → Conf S) (Fin n → Conf S) ℂ) :
    stripProd M * stripProd N = stripProd (S := S) fun k => M k * N k := by
  ext s t
  simp only [Matrix.mul_apply, stripProd]
  rw [← sum_strips fun k w => M k (strips K n S s k) w * N k w (strips K n S t k)]
  exact Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib.symm

private theorem trace_stripProd {K n : ℕ} (M : Fin K → Matrix (Fin n → Conf S) (Fin n → Conf S) ℂ) :
    (stripProd (S := S) M).trace = ∏ k, (M k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, stripProd]
  exact sum_strips fun k w => M k w w

private theorem stripProd_conjTranspose {K n : ℕ} (M : Fin K → Matrix (Fin n → Conf S) (Fin n → Conf S) ℂ) :
    (stripProd (S := S) M)ᴴ = stripProd fun k => (M k)ᴴ := by
  ext s t
  simp only [Matrix.conjTranspose_apply, stripProd, star_prod]

private theorem stripProd_posSemidef {K n : ℕ} {M : Fin K → Matrix (Fin n → Conf S) (Fin n → Conf S) ℂ}
    (hM : ∀ k, (M k).PosSemidef) : (stripProd (S := S) M).PosSemidef := by
  have hex : ∀ k, ∃ C : Matrix (Fin n → Conf S) (Fin n → Conf S) ℂ, M k = Cᴴ * C := fun k => by
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hM k).nonneg
    exact ⟨C, by rw [hC, Matrix.star_eq_conjTranspose]⟩
  choose C hC using hex
  have h : stripProd (S := S) M = (stripProd C)ᴴ * stripProd C := by
    rw [stripProd_conjTranspose, stripProd_mul]
    exact congrArg _ (funext hC)
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem slabState_eq_stripProd (A : Conf S → Matrix κ κ ℂ) {K n : ℕ} (τ : Fin K → Matrix κ κ ℂ) :
    slabState A n τ = stripProd fun k => chainState A (τ k) n := rfl

end Product

theorem slabState_isState (hA : ∑ s, A s * (A s)ᴴ = 1) {K n : ℕ} {τ : Fin K → Matrix κ κ ℂ} (hτ : ∀ k, IsState (τ k)) :
    IsState (slabState A n τ) := by
  refine ⟨?_, ?_⟩
  · rw [slabState_eq_stripProd]
    exact stripProd_posSemidef fun k => chainState_posSemidef (hτ k).1 n
  · rw [slabState_eq_stripProd, trace_stripProd]
    exact Finset.prod_eq_one fun k _ => by rw [trace_chainState hA, (hτ k).2]

/-- The two strips `k, k + 1`, and in them the cells `j, j + 1`. -/
def slabWindow {K n : ℕ} (k j : ℕ) (hk : k + 1 < K) (hj : j + 1 < n) (v : Fin 2 × Fin 2 × S) : Fin K × Fin n × S :=
  (⟨k + v.1, by omega⟩, ⟨j + v.2.1, by omega⟩, v.2.2)

theorem slabWindow_injective {K n : ℕ} (k j : ℕ) (hk : k + 1 < K) (hj : j + 1 < n) :
    Function.Injective (slabWindow (S := S) k j hk hj) := by
  rintro ⟨a, b, i⟩ ⟨a', b', i'⟩ h
  simp only [slabWindow, Prod.mk.injEq, Fin.mk.injEq, Nat.add_left_cancel_iff] at h
  exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) h.2.2)

section Units

/-- An operator on two different letters. -/
private theorem atPlace_mul_apply {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} {j j' : Fin n} (hj : j ≠ j')
    (X Y : Matrix α α ℂ) (w v : Fin n → α) :
    (atPlace j X * atPlace j' Y) w v =
      if ∀ i, i ≠ j → i ≠ j' → w i = v i then X (w j) (v j) * Y (w j') (v j') else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update w j (v j))]
  · have h1 : ∀ i, i ≠ j → w i = Function.update w j (v j) i := fun i hi => by rw [Function.update_of_ne hi]
    simp only [atPlace]
    rw [if_pos h1, Function.update_self, Function.update_of_ne hj.symm]
    by_cases h : ∀ i, i ≠ j → i ≠ j' → w i = v i
    · rw [if_pos h, if_pos]
      intro i hi
      by_cases hij : i = j
      · subst hij; rw [Function.update_self]
      · rw [Function.update_of_ne hij]; exact h i hij hi
    · rw [if_neg h, if_neg, mul_zero]
      intro h'
      apply h
      intro i hi hi'
      have := h' i hi'
      rwa [Function.update_of_ne hi] at this
  · intro z _ hz
    simp only [atPlace]
    by_cases h1 : ∀ i, i ≠ j → w i = z i
    · by_cases h2 : ∀ i, i ≠ j' → z i = v i
      · exfalso
        apply hz
        funext i
        by_cases hij : i = j
        · subst hij; rw [Function.update_self]; exact h2 i hj
        · rw [Function.update_of_ne hij]; exact (h1 i hij).symm
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The operator on the strip `k'` that belongs to a matrix unit of the window. -/
private def unitStrip {K n : ℕ} (k j : ℕ) (hj : j + 1 < n) (q p : Conf (Fin 2 × Fin 2 × S)) (k' : Fin K) :
    Matrix (Fin n → Conf S) (Fin n → Conf S) ℂ :=
  if (k' : ℕ) = k then
    atPlace ⟨j, by omega⟩ (Matrix.single (fun i => q (0, 0, i)) (fun i => p (0, 0, i)) 1) *
      atPlace ⟨j + 1, hj⟩ (Matrix.single (fun i => q (0, 1, i)) (fun i => p (0, 1, i)) 1)
  else if (k' : ℕ) = k + 1 then
    atPlace ⟨j, by omega⟩ (Matrix.single (fun i => q (1, 0, i)) (fun i => p (1, 0, i)) 1) *
      atPlace ⟨j + 1, hj⟩ (Matrix.single (fun i => q (1, 1, i)) (fun i => p (1, 1, i)) 1)
  else 1

private theorem two_units_apply {n : ℕ} (j : ℕ) (hj : j + 1 < n) (q₀ p₀ q₁ p₁ : Conf S) (w v : Fin n → Conf S) :
    (atPlace (⟨j, by omega⟩ : Fin n) (Matrix.single q₀ p₀ (1 : ℂ)) * atPlace ⟨j + 1, hj⟩ (Matrix.single q₁ p₁ 1)) w v =
      if (∀ i : Fin n, (i : ℕ) ≠ j → (i : ℕ) ≠ j + 1 → w i = v i) ∧
        (q₀ = w ⟨j, by omega⟩ ∧ p₀ = v ⟨j, by omega⟩) ∧ (q₁ = w ⟨j + 1, hj⟩ ∧ p₁ = v ⟨j + 1, hj⟩) then 1 else 0 := by
  rw [atPlace_mul_apply (by simp [Fin.ext_iff])]
  simp only [Matrix.single_apply, ne_eq, Fin.ext_iff]
  split_ifs <;> simp_all

/-- A matrix unit of the window is a product operator over the strips. -/
private theorem embed_window_unit {K n : ℕ} (k j : ℕ) (hk : k + 1 < K) (hj : j + 1 < n) (q p : Conf (Fin 2 × Fin 2 × S)) :
    embed (slabWindow (K := K) k j hk hj) (Matrix.single q p 1) = stripProd (unitStrip k j hj q p) := by
  ext s t
  set Q : Fin K → Prop := fun k' =>
    (∀ (j' : Fin n) (i : S), (∀ v, (k', j', i) ≠ slabWindow (K := K) k j hk hj v) → s (k', j', i) = t (k', j', i)) ∧
      ∀ v : Fin 2 × Fin 2 × S, k + (v.1 : ℕ) = k' → q v = s (slabWindow k j hk hj v) ∧ p v = t (slabWindow k j hk hj v) with hQ
  have hunit : ∀ k', unitStrip k j hj q p k' (strips K n S s k') (strips K n S t k') = if Q k' then 1 else 0 := by
    intro k'
    have hne : ∀ (j' : Fin n) (i : S), (∀ v, (k', j', i) ≠ slabWindow (K := K) k j hk hj v) ↔
        ¬ (((k' : ℕ) = k ∨ (k' : ℕ) = k + 1) ∧ ((j' : ℕ) = j ∨ (j' : ℕ) = j + 1)) := by
      intro j' i
      constructor
      · rintro h ⟨ha, hb⟩
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact h (0, 0, i) (by simp [slabWindow, Prod.ext_iff, Fin.ext_iff, ha, hb])
        · exact h (0, 1, i) (by simp [slabWindow, Prod.ext_iff, Fin.ext_iff, ha, hb])
        · exact h (1, 0, i) (by simp [slabWindow, Prod.ext_iff, Fin.ext_iff, ha, hb])
        · exact h (1, 1, i) (by simp [slabWindow, Prod.ext_iff, Fin.ext_iff, ha, hb])
      · rintro h ⟨a, b, i'⟩ hv
        apply h
        simp only [slabWindow, Prod.ext_iff, Fin.ext_iff] at hv
        have ha := a.isLt
        have hb := b.isLt
        omega
    unfold unitStrip
    by_cases h0 : (k' : ℕ) = k
    · rw [if_pos h0, two_units_apply]
      refine if_congr ?_ rfl rfl
      have hk' : k' = ⟨k, lt_trans (Nat.lt_succ_self k) hk⟩ := Fin.ext h0
      subst hk'
      simp only [hQ, hne]
      constructor
      · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
        refine ⟨fun j' i hji => ?_, ?_⟩
        · have := congrFun (h1 j' (by simp at hji; tauto) (by simp at hji; tauto)) i
          exact this
        · rintro ⟨a, b, i⟩ hv
          have ha : a = 0 := by
            apply Fin.ext
            simp at hv
            simp [hv]
          subst ha
          fin_cases b
          · exact ⟨congrFun h2 i, congrFun h3 i⟩
          · exact ⟨congrFun h4 i, congrFun h5 i⟩
      · rintro ⟨h1, h2⟩
        refine ⟨fun j' ha hb => funext fun i => h1 j' i (by simp; tauto), ⟨funext fun i => ?_, funext fun i => ?_⟩,
          funext fun i => ?_, funext fun i => ?_⟩
        · exact (h2 (0, 0, i) (by simp)).1
        · exact (h2 (0, 0, i) (by simp)).2
        · exact (h2 (0, 1, i) (by simp)).1
        · exact (h2 (0, 1, i) (by simp)).2
    · rw [if_neg h0]
      by_cases h1 : (k' : ℕ) = k + 1
      · rw [if_pos h1, two_units_apply]
        refine if_congr ?_ rfl rfl
        have hk' : k' = ⟨k + 1, hk⟩ := Fin.ext h1
        subst hk'
        simp only [hQ, hne]
        constructor
        · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
          refine ⟨fun j' i hji => ?_, ?_⟩
          · have := congrFun (h1 j' (by simp at hji; tauto) (by simp at hji; tauto)) i
            exact this
          · rintro ⟨a, b, i⟩ hv
            have ha : a = 1 := by
              apply Fin.ext
              simp at hv
              simp [hv]
            subst ha
            fin_cases b
            · exact ⟨congrFun h2 i, congrFun h3 i⟩
            · exact ⟨congrFun h4 i, congrFun h5 i⟩
        · rintro ⟨h1, h2⟩
          refine ⟨fun j' ha hb => funext fun i => h1 j' i (by simp; tauto), ⟨funext fun i => ?_, funext fun i => ?_⟩,
            funext fun i => ?_, funext fun i => ?_⟩
          · exact (h2 (1, 0, i) (by simp)).1
          · exact (h2 (1, 0, i) (by simp)).2
          · exact (h2 (1, 1, i) (by simp)).1
          · exact (h2 (1, 1, i) (by simp)).2
      · rw [if_neg h1, Matrix.one_apply]
        refine if_congr ?_ rfl rfl
        simp only [hQ, hne]
        constructor
        · intro h
          refine ⟨fun j' i _ => congrFun (congrFun h j') i, ?_⟩
          rintro ⟨a, b, i⟩ hv
          exfalso
          have ha := a.isLt
          simp only at hv
          omega
        · rintro ⟨h, -⟩
          funext j' i
          exact h j' i (by tauto)
  simp only [stripProd, hunit]
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const_one, embed, Matrix.single_apply, Finset.mem_univ, true_implies]
  rw [← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2, h3⟩ k'
    refine ⟨fun j' i h => h1 _ h, fun v _ => ⟨congrFun h2 v, congrFun h3 v⟩⟩
  · intro h
    refine ⟨fun x hx => (h x.1).1 x.2.1 x.2.2 hx, funext fun v => ?_, funext fun v => ?_⟩
    · exact ((h (slabWindow k j hk hj v).1).2 v rfl).1
    · exact ((h (slabWindow k j hk hj v).1).2 v rfl).2

/-- Linearity of the expectation in the local operator. -/
private theorem trace_mul_embed_eq_sum {B V : Type*} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] (φ : B → V)
    (ρ : Op V) (X : Op B) :
    (ρ * embed φ X).trace = ∑ q, ∑ p, X q p * (ρ * embed φ (Matrix.single q p 1)).trace := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [embed_sum, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  have h : Matrix.single q p (X q p) = X q p • Matrix.single q p (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h, embed_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- The expectation of a matrix unit of the window. -/
private theorem trace_slabState_unit {A : Conf S → Matrix κ κ ℂ} (hA : ∑ s, A s * (A s)ᴴ = 1) {K n : ℕ} {τ : Fin K → Matrix κ κ ℂ}
    (hτ : ∀ k, (τ k).trace = 1) (k j : ℕ) (hk : k + 1 < K) (hj : j + 1 < n) (q p : Conf (Fin 2 × Fin 2 × S)) :
    (slabState A n τ * embed (slabWindow k j hk hj) (Matrix.single q p 1)).trace =
      ((transfer A)^[j] (τ ⟨k, by omega⟩) * dress A (Matrix.single (fun i => q (0, 0, i)) (fun i => p (0, 0, i)) 1)
          (dress A (Matrix.single (fun i => q (0, 1, i)) (fun i => p (0, 1, i)) 1) 1)).trace *
        ((transfer A)^[j] (τ ⟨k + 1, hk⟩) * dress A (Matrix.single (fun i => q (1, 0, i)) (fun i => p (1, 0, i)) 1)
          (dress A (Matrix.single (fun i => q (1, 1, i)) (fun i => p (1, 1, i)) 1) 1)).trace := by
  rw [embed_window_unit, slabState_eq_stripProd, stripProd_mul, trace_stripProd,
    Fintype.prod_eq_mul (⟨k, by omega⟩ : Fin K) ⟨k + 1, hk⟩ (by simp [Fin.ext_iff])]
  · congr 1
    · rw [← trace_chainState_two hA _ j hj]
      simp only [unitStrip, if_true]
    · rw [← trace_chainState_two hA _ j hj]
      simp only [unitStrip, if_true, Nat.succ_ne_self, if_false]
  · rintro k' ⟨h1, h2⟩
    have h1' : (k' : ℕ) ≠ k := fun h => h1 (Fin.ext h)
    have h2' : (k' : ℕ) ≠ k + 1 := fun h => h2 (Fin.ext h)
    simp only [unitStrip, if_neg h1', if_neg h2', mul_one]
    rw [trace_chainState hA, hτ]

private theorem trace_iterate_transfer {A : Conf S → Matrix κ κ ℂ} (hA : ∑ s, A s * (A s)ᴴ = 1) (τ : Matrix κ κ ℂ) (j : ℕ) :
    ((transfer A)^[j] τ).trace = τ.trace := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', trace_transfer hA, ih]

end Units

/-- **Locality.** The expectation of an operator on two strips and two neighboring cells is the one in a slab of two strips and two cells
that starts with the transported density matrices. By linearity take a product of matrix units of the four cells; then the trace is a
product over the strips, and `trace_chainState_two` applies to the two strips and `trace_chainState` to all others. -/
theorem trace_slabState_window (hA : ∑ s, A s * (A s)ᴴ = 1) {K n : ℕ} {τ : Fin K → Matrix κ κ ℂ} (hτ : ∀ k, (τ k).trace = 1)
    (k j : ℕ) (hk : k + 1 < K) (hj : j + 1 < n) (X : Op (Fin 2 × Fin 2 × S)) :
    (slabState A n τ * embed (slabWindow k j hk hj) X).trace =
      (slabState A 2 (fun a : Fin 2 => (transfer A)^[j] (τ ⟨k + a, by omega⟩)) * X).trace := by
  have hid : slabWindow (S := S) (K := 2) (n := 2) 0 0 (by omega) (by omega) = id := by
    funext v
    simp [slabWindow]
  have hX : X = embed (slabWindow (S := S) (K := 2) (n := 2) 0 0 (by omega) (by omega)) X := by
    rw [hid]
    ext x y
    simp only [embed, id_eq, Function.comp_id]
    rw [if_pos]
    intro v hv
    exact absurd rfl (hv v)
  conv_rhs => rw [hX]
  rw [trace_mul_embed_eq_sum, trace_mul_embed_eq_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  rw [trace_slabState_unit hA hτ, trace_slabState_unit hA (fun a => by rw [trace_iterate_transfer hA, hτ])]
  rfl

section UnitsColumn

end UnitsColumn

/-- The slab of two strips is linear in the density matrix of the first strip. -/
theorem slabState_two_sub_left (n : ℕ) (τ τ' σ : Matrix κ κ ℂ) :
    slabState A n ![τ - τ', σ] = slabState A n ![τ, σ] - slabState A n ![τ', σ] := by
  ext s t
  simp only [slabState, Matrix.sub_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.sub_mul,
    Matrix.trace_sub]
  ring

theorem slabState_two_sub_right (n : ℕ) (τ σ σ' : Matrix κ κ ℂ) :
    slabState A n ![τ, σ - σ'] = slabState A n ![τ, σ] - slabState A n ![τ, σ'] := by
  ext s t
  simp only [slabState, Matrix.sub_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.sub_mul,
    Matrix.trace_sub]
  ring

theorem slabState_two_posSemidef (n : ℕ) {τ σ : Matrix κ κ ℂ} (hτ : τ.PosSemidef) (hσ : σ.PosSemidef) :
    (slabState A n ![τ, σ]).PosSemidef := by
  rw [slabState_eq_stripProd]
  refine stripProd_posSemidef fun k => chainState_posSemidef ?_ n
  fin_cases k
  · exact hτ
  · exact hσ

theorem trace_slabState_two (hA : ∑ s, A s * (A s)ᴴ = 1) (n : ℕ) (τ σ : Matrix κ κ ℂ) :
    (slabState A n ![τ, σ]).trace = τ.trace * σ.trace := by
  rw [slabState_eq_stripProd, trace_stripProd, Fin.prod_univ_two, trace_chainState hA, trace_chainState hA]
  rfl

end J1J2NeelLRO
