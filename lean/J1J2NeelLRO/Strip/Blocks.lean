-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Strip.Exchange
public import J1J2NeelLRO.Spin.Embed

/-!
# The ground energy of a union of blocks
-/

public section

open Matrix Finset Complex
open scoped ComplexConjugate ComplexOrder

namespace J1J2NeelLRO

/-- The Hamiltonian `(1/2) ∑_(u,v) J(u,v) S_u · S_v`. -/
noncomputable def pairHam {V : Type*} [Fintype V] [DecidableEq V] (J : V → V → ℝ) : Op V :=
  (1 / 2 : ℂ) • ∑ u, ∑ v, (J u v : ℂ) • exchange u v

/-- Simultaneously relabeling the rows and columns preserves the ground energy. -/
private theorem groundEnergy_submatrix_equiv
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (H : Matrix β β ℂ) :
    groundEnergy (fun x y : α => H (e x) (e y)) = groundEnergy H := by
  classical
  unfold groundEnergy
  congr 1
  ext E
  constructor
  · rintro ⟨v, hv, he⟩
    refine ⟨fun b => v (e.symm b), ?_, ?_⟩
    · intro hz
      apply hv
      funext a
      have ha := congrFun hz (e a)
      simpa only [Equiv.symm_apply_apply, Pi.zero_apply] using ha
    · funext b
      have hb := congrFun he (e.symm b)
      change (∑ a : α, H (e (e.symm b)) (e a) * v a) =
        (E : ℂ) * v (e.symm b) at hb
      change (∑ c : β, H b c * v (e.symm c)) =
        (E : ℂ) * v (e.symm b)
      rw [← e.sum_comp (fun c : β => H b c * v (e.symm c))]
      simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using hb
  · rintro ⟨v, hv, he⟩
    refine ⟨fun a => v (e a), ?_, ?_⟩
    · intro hz
      apply hv
      funext b
      have hb := congrFun hz (e.symm b)
      simpa only [Equiv.apply_symm_apply, Pi.zero_apply] using hb
    · funext a
      change (∑ c : α, H (e a) (e c) * v (e c)) =
        (E : ℂ) * v (e a)
      rw [e.sum_comp (fun c : β => H (e a) c * v c)]
      exact congrFun he (e a)

section Generic
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem pairHam_isHermitian (J : V → V → ℝ) : (pairHam J).IsHermitian := by
  classical
  have hex (u v : V) (x y : Conf V) :
      conj (exchange u v y x) = exchange u v x y := by
    exact congrArg (fun A : Op V => A x y) (exchange_isHermitian u v)
  have htwo : conj (2 : ℂ) = (2 : ℂ) := by
    apply Complex.ext <;> norm_num
  change (pairHam J)ᴴ = pairHam J
  ext x y
  change conj ((pairHam J) y x) = (pairHam J) x y
  simp only [pairHam, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp [hex, htwo]

/-- The ground energy does not depend on the names of the sites. -/
theorem groundEnergy_pairHam_equiv (e : V ≃ W) (J : W → W → ℝ) :
    groundEnergy (pairHam fun u v => J (e u) (e v)) = groundEnergy (pairHam J) := by
  classical
  have hembed :
      embed e (pairHam fun u v : V => J (e u) (e v)) = pairHam J := by
    unfold pairHam
    simp only [embed_smul, embed_sum, embed_exchange e.injective]
    apply congrArg (fun A : Op W => (1 / 2 : ℂ) • A)
    calc
      (∑ u : V, ∑ v : V,
          (J (e u) (e v) : ℂ) • exchange (e u) (e v)) =
          ∑ u : V, ∑ v : W,
            (J (e u) v : ℂ) • exchange (e u) v := by
              apply Finset.sum_congr rfl
              intro u _
              exact e.sum_comp
                (fun v : W => (J (e u) v : ℂ) • exchange (e u) v)
      _ = ∑ u : W, ∑ v : W, (J u v : ℂ) • exchange u v :=
        e.sum_comp
          (fun u : W => ∑ v : W, (J u v : ℂ) • exchange u v)
  let c : Conf W ≃ Conf V :=
    { toFun := fun x => x ∘ e
      invFun := fun x => x ∘ e.symm
      left_inv := by
        intro x
        funext w
        exact congrArg x (e.apply_symm_apply w)
      right_inv := by
        intro x
        funext v
        exact congrArg x (e.symm_apply_apply v) }
  have hentry (x y : Conf W) :
      embed e (pairHam fun u v : V => J (e u) (e v)) x y =
        (pairHam fun u v : V => J (e u) (e v)) (c x) (c y) := by
    have houtside :
        ∀ j : W, (∀ a : V, j ≠ e a) → x j = y j := by
      intro j hj
      exact False.elim (hj (e.symm j) (e.apply_symm_apply j).symm)
    exact if_pos houtside
  have hm :
      (fun x y : Conf W =>
        (pairHam fun u v : V => J (e u) (e v)) (c x) (c y)) =
        pairHam J := by
    ext x y
    exact (hentry x y).symm.trans
      (congrArg (fun A : Op W => A x y) hembed)
  have hg := groundEnergy_submatrix_equiv c
    (pairHam fun u v : V => J (e u) (e v))
  rw [hm] at hg
  exact hg.symm

/-- The trace of the Hamiltonian is zero, so the smallest eigenvalue is at most zero. -/
theorem groundEnergy_pairHam_nonpos (J : V → V → ℝ) (h0 : ∀ u, J u u = 0) : groundEnergy (pairHam J) ≤ 0 := by
  classical
  have hterm (u v : V) : (J u v : ℂ) • (exchange u v).trace = 0 := by
    by_cases huv : u = v
    · subst v
      simp [h0 u]
    · simp [trace_exchange huv]
  have htrace : (pairHam J).trace = 0 := by
    simp only [pairHam, Matrix.trace_smul, Matrix.trace_sum, hterm,
      Finset.sum_const_zero, smul_zero]
  have hdiag (x : Conf V) :
      groundEnergy (pairHam J) ≤ ((pairHam J) x x).re := by
    let v : Conf V → ℂ := fun y => if y = x then 1 else 0
    have hs : star v = v := by
      funext y
      change star (if y = x then (1 : ℂ) else 0) =
        (if y = x then (1 : ℂ) else 0)
      by_cases hy : y = x <;> simp [hy]
    have hn : (star v ⬝ᵥ v).re = 1 := by
      rw [hs]
      simp [v, dotProduct, ite_mul, mul_ite]
    have he :
        (star v ⬝ᵥ pairHam J *ᵥ v).re = ((pairHam J) x x).re := by
      rw [hs]
      simp [v, dotProduct, Matrix.mulVec, ite_mul, mul_ite]
    simpa only [hn, he, mul_one] using
      (groundEnergy_le_rayleigh (pairHam_isHermitian J) v)
  have htrace_re : (∑ x : Conf V, ((pairHam J) x x).re) = 0 := by
    simpa [Matrix.trace] using congrArg Complex.re htrace
  have hsum :
      (Fintype.card (Conf V) : ℝ) * groundEnergy (pairHam J) ≤ 0 := by
    calc
      (Fintype.card (Conf V) : ℝ) * groundEnergy (pairHam J) =
          ∑ x : Conf V, groundEnergy (pairHam J) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ x : Conf V, ((pairHam J) x x).re :=
        Finset.sum_le_sum (fun x _ => hdiag x)
      _ = 0 := htrace_re
  have hcard : (0 : ℝ) < (Fintype.card (Conf V) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Conf V))
  by_contra hneg
  have hpos : 0 < groundEnergy (pairHam J) := lt_of_not_ge hneg
  exact (not_lt_of_ge hsum) (_root_.mul_pos hcard hpos)

/-- Real couplings give a Hamiltonian with real entries. -/
private theorem pairHam_entry_im (J : V → V → ℝ) (x y : Conf V) :
    ((pairHam J) x y).im = 0 := by
  classical
  have hhalf : (1 / 2 : ℂ).im = 0 := by norm_num
  simp [pairHam, Matrix.sum_apply, Complex.mul_im, exchange_real, hhalf]

/-- The second spin component is antisymmetric under transpose. -/
private theorem spin_one_transpose (i : V) :
    (spin 1 i)ᵀ = -spin 1 i := by
  classical
  have hpauli (s t : Bool) : pauli 1 t s = -pauli 1 s t := by
    cases s <;> cases t <;> simp [pauli]
  ext x y
  have hcond :
      (∀ j, j ≠ i → y j = x j) ↔ (∀ j, j ≠ i → x j = y j) := by
    constructor
    · intro h j hj
      exact (h j hj).symm
    · intro h j hj
      exact (h j hj).symm
  change (1 / 2 : ℂ) *
      (if ∀ j, j ≠ i → y j = x j then pauli 1 (y i) (x i) else 0) =
    -((1 / 2 : ℂ) *
      (if ∀ j, j ≠ i → x j = y j then pauli 1 (x i) (y i) else 0))
  simp only [hcond]
  by_cases hxy : ∀ j, j ≠ i → x j = y j
  · simp only [if_pos hxy]
    rw [hpauli (x i) (y i)]
    ring
  · simp only [if_neg hxy, mul_zero, neg_zero]

/-- The ground mean of the second spin component vanishes by transpose symmetry. -/
private theorem groundMean_pairHam_spin_one_zero (J : V → V → ℝ) (i : V) :
    groundMean (pairHam J) (spin 1 i) = 0 := by
  classical
  let P : Op V := groundProj (pairHam J)
  have hP : Pᵀ = P :=
    (real_groundProj_and_resolvent (pairHam_isHermitian J)
      (pairHam_entry_im J)).1
  have htr : (P * spin 1 i).trace = -(P * spin 1 i).trace := by
    calc
      (P * spin 1 i).trace = ((P * spin 1 i)ᵀ).trace := by
        rw [Matrix.trace_transpose]
      _ = ((spin 1 i)ᵀ * Pᵀ).trace := by
        rw [Matrix.transpose_mul]
      _ = (-(spin 1 i) * P).trace := by
        rw [spin_one_transpose, hP]
      _ = -(P * spin 1 i).trace := by
        rw [neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
  have hzero : (P * spin 1 i).trace = 0 := by
    linear_combination (1 / 2 : ℂ) * htr
  change (P * spin 1 i).trace / P.trace = 0
  rw [hzero, zero_div]

/-- Every one-spin ground mean vanishes for a real exchange Hamiltonian. -/
private theorem groundMean_pairHam_spin_zero
    (J : V → V → ℝ) (a : Fin 3) (i : V) :
    groundMean (pairHam J) (spin a i) = 0 := by
  classical
  obtain ⟨U, hUU, hU, hspin, hex⟩ := exists_axis_rotation (V := V)
  have hcomm : U * pairHam J = pairHam J * U := by
    simp only [pairHam, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.sum_mul, hex]
  have hcyc (b : Fin 3) :
      groundMean (pairHam J) (spin (b + 1) i) =
        groundMean (pairHam J) (spin b i) := by
    rw [← hspin b i]
    exact groundMean_conj hUU hcomm (pairHam_isHermitian J) (spin b i)
  have h01 :
      groundMean (pairHam J) (spin 1 i) =
        groundMean (pairHam J) (spin 0 i) := by
    simpa using hcyc 0
  have h12 :
      groundMean (pairHam J) (spin 2 i) =
        groundMean (pairHam J) (spin 1 i) := by
    simpa using hcyc 1
  have hz := groundMean_pairHam_spin_one_zero J i
  fin_cases a
  · exact h01.symm.trans hz
  · exact hz
  · exact h12.trans hz

/-- The normalized ground projection of an exchange Hamiltonian. -/
private noncomputable def pairHamDensity (J : V → V → ℝ) : Op V :=
  ((Module.finrank ℂ (groundSpace (pairHam J)) : ℝ)⁻¹) •
    groundProj (pairHam J)

/-- The normalized ground projection is a state. -/
private theorem pairHamDensity_isState (J : V → V → ℝ) :
    IsState (pairHamDensity J) := by
  classical
  refine ⟨?_, ?_⟩
  · exact (groundProj_posSemidef (pairHam_isHermitian J)).smul
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  · have hn :
        (Module.finrank ℂ (groundSpace (pairHam J)) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (finrank_groundSpace_pos (pairHam_isHermitian J)))
    unfold pairHamDensity
    rw [Matrix.trace_smul, trace_groundProj (pairHam_isHermitian J),
      Complex.real_smul]
    push_cast
    exact inv_mul_cancel₀ hn

/-- Expectations in the normalized ground projection are ground means. -/
private theorem pairHamDensity_trace_mul (J : V → V → ℝ) (B : Op V) :
    (pairHamDensity J * B).trace = groundMean (pairHam J) B := by
  classical
  unfold pairHamDensity groundMean
  rw [Matrix.smul_mul, Matrix.trace_smul,
    trace_groundProj (pairHam_isHermitian J), Complex.real_smul]
  push_cast
  rw [div_eq_mul_inv]
  exact mul_comm _ _

/-- The ground mean of the Hamiltonian is its ground energy. -/
private theorem groundMean_pairHam_self (J : V → V → ℝ) :
    groundMean (pairHam J) (pairHam J) = (groundEnergy (pairHam J) : ℂ) := by
  classical
  have hn : (groundProj (pairHam J)).trace ≠ 0 := by
    rw [trace_groundProj (pairHam_isHermitian J)]
    exact_mod_cast (ne_of_gt (finrank_groundSpace_pos (pairHam_isHermitian J)))
  unfold groundMean
  rw [groundProj_mul (pairHam_isHermitian J), Matrix.trace_smul]
  simp only [smul_eq_mul]
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hn, mul_one]

/-- States on two disjoint sets have a product state with factorized expectations. -/
private theorem exists_sum_product_state {ρ : Op V} {σ : Op W}
    (hρ : IsState ρ) (hσ : IsState σ) :
    ∃ τ : Op (V ⊕ W), IsState τ ∧
      ∀ (b : Op V) (c : Op W),
        (τ * (embed Sum.inl b * embed Sum.inr c)).trace =
          (ρ * b).trace * (σ * c).trace := by
  classical
  let e : Conf (V ⊕ W) ≃ Conf V × Conf W :=
    { toFun := fun x => (x ∘ Sum.inl, x ∘ Sum.inr)
      invFun := fun p => Sum.elim p.1 p.2
      left_inv := by
        intro x
        funext s
        cases s <;> rfl
      right_inv := by
        intro p
        cases p
        rfl }
  let lift :
      Matrix (Conf V × Conf W) (Conf V × Conf W) ℂ → Op (V ⊕ W) :=
    fun A x y => A (e x) (e y)
  have hkronecker_mul (A B : Op V) (C D : Op W) :
      Matrix.kronecker A C * Matrix.kronecker B D =
        Matrix.kronecker (A * B) (C * D) := by
    ext p q
    change
      (∑ r : Conf V × Conf W,
        (A p.1 r.1 * C p.2 r.2) * (B r.1 q.1 * D r.2 q.2)) =
      (∑ r : Conf V, A p.1 r * B r q.1) *
        (∑ s : Conf W, C p.2 s * D s q.2)
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hkronecker_trace (A : Op V) (B : Op W) :
      (Matrix.kronecker A B).trace = A.trace * B.trace := by
    change
      (∑ p : Conf V × Conf W, A p.1 p.1 * B p.2 p.2) =
      (∑ x : Conf V, A x x) * (∑ y : Conf W, B y y)
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hlift_mul
      (A B : Matrix (Conf V × Conf W) (Conf V × Conf W) ℂ) :
      lift (A * B) = lift A * lift B := by
    ext x y
    change (∑ p : Conf V × Conf W, A (e x) p * B p (e y)) =
      ∑ z : Conf (V ⊕ W), A (e x) (e z) * B (e z) (e y)
    exact (e.sum_comp
      (fun p : Conf V × Conf W => A (e x) p * B p (e y))).symm
  have hlift_trace
      (A : Matrix (Conf V × Conf W) (Conf V × Conf W) ℂ) :
      (lift A).trace = A.trace := by
    change (∑ x : Conf (V ⊕ W), A (e x) (e x)) =
      ∑ p : Conf V × Conf W, A p p
    exact e.sum_comp (fun p : Conf V × Conf W => A p p)
  have hleft (b : Op V) :
      embed Sum.inl b = lift (Matrix.kronecker b (1 : Op W)) := by
    ext x y
    have hcond :
        (∀ j : V ⊕ W, (∀ a : V, j ≠ Sum.inl a) → x j = y j) ↔
          x ∘ Sum.inr = y ∘ Sum.inr := by
      constructor
      · intro hh
        funext w
        apply hh (Sum.inr w)
        intro a ha
        cases ha
      · intro hh j hj
        cases j with
        | inl v => exact False.elim (hj v rfl)
        | inr w => exact congrFun hh w
    change
      (if ∀ j : V ⊕ W, (∀ a : V, j ≠ Sum.inl a) → x j = y j
        then b (x ∘ Sum.inl) (y ∘ Sum.inl) else 0) =
      b (x ∘ Sum.inl) (y ∘ Sum.inl) *
        (if (x ∘ Sum.inr) = (y ∘ Sum.inr) then 1 else 0)
    by_cases hxy : x ∘ Sum.inr = y ∘ Sum.inr
    · simp only [if_pos (hcond.mpr hxy), if_pos hxy, mul_one]
    · simp only [if_neg (mt hcond.mp hxy), if_neg hxy, mul_zero]
  have hright (c : Op W) :
      embed Sum.inr c = lift (Matrix.kronecker (1 : Op V) c) := by
    ext x y
    have hcond :
        (∀ j : V ⊕ W, (∀ a : W, j ≠ Sum.inr a) → x j = y j) ↔
          x ∘ Sum.inl = y ∘ Sum.inl := by
      constructor
      · intro hh
        funext v
        apply hh (Sum.inl v)
        intro a ha
        cases ha
      · intro hh j hj
        cases j with
        | inl v => exact congrFun hh v
        | inr w => exact False.elim (hj w rfl)
    change
      (if ∀ j : V ⊕ W, (∀ a : W, j ≠ Sum.inr a) → x j = y j
        then c (x ∘ Sum.inr) (y ∘ Sum.inr) else 0) =
      (if (x ∘ Sum.inl) = (y ∘ Sum.inl) then 1 else 0) *
        c (x ∘ Sum.inr) (y ∘ Sum.inr)
    by_cases hxy : x ∘ Sum.inl = y ∘ Sum.inl
    · simp only [if_pos (hcond.mpr hxy), if_pos hxy, one_mul]
    · simp only [if_neg (mt hcond.mp hxy), if_neg hxy, zero_mul]
  have hembed (b : Op V) (c : Op W) :
      embed Sum.inl b * embed Sum.inr c =
        lift (Matrix.kronecker b c) := by
    rw [hleft b, hright c, ← hlift_mul, hkronecker_mul]
    simp only [mul_one, one_mul]
  refine ⟨lift (Matrix.kronecker ρ σ), ⟨?_, ?_⟩, ?_⟩
  · change ((Matrix.kronecker ρ σ).submatrix e e).PosSemidef
    exact (hρ.1.kronecker hσ.1).submatrix e
  · rw [hlift_trace, hkronecker_trace, hρ.2, hσ.2, mul_one]
  · intro b c
    rw [hembed b c, ← hlift_mul, hlift_trace,
      hkronecker_mul, hkronecker_trace]

/-- **Two blocks.** The coupling between two blocks costs no energy. Let `ψ₁, ψ₂` be ground vectors of the blocks, and let `u_a`,
`a = 0, …, 3`, be the product of `1, σ^x, σ^y, σ^z` over all sites of the second block. It commutes with the Hamiltonian of the
second block, and `σ^a σ^b σ^a = ± σ^b` with signs that add up to zero over `a` for each `b`. So the mean of the energies of the four
vectors `ψ₁ ⊗ u_a ψ₂` is the sum of the two ground energies. -/
theorem groundEnergy_pairHam_sum (J : V ⊕ W → V ⊕ W → ℝ) :
    groundEnergy (pairHam J) ≤ groundEnergy (pairHam fun u v => J (Sum.inl u) (Sum.inl v)) +
      groundEnergy (pairHam fun u v => J (Sum.inr u) (Sum.inr v)) := by
  classical
  let JV : V → V → ℝ := fun u v => J (Sum.inl u) (Sum.inl v)
  let JW : W → W → ℝ := fun u v => J (Sum.inr u) (Sum.inr v)
  let ρ : Op V := pairHamDensity JV
  let σ : Op W := pairHamDensity JW
  have hρ : IsState ρ := pairHamDensity_isState JV
  have hσ : IsState σ := pairHamDensity_isState JW
  obtain ⟨τ, hτ, hprod⟩ :=
    exists_sum_product_state (ρ := ρ) (σ := σ) hρ hσ
  have hleft (b : Op V) :
      (τ * embed Sum.inl b).trace = (ρ * b).trace := by
    have hb := hprod b 1
    simpa only [embed_one, mul_one, hσ.2] using hb
  have hright (c : Op W) :
      (τ * embed Sum.inr c).trace = (σ * c).trace := by
    have hc := hprod 1 c
    simpa only [embed_one, one_mul, mul_one, hρ.2] using hc
  have hinl : Function.Injective (Sum.inl : V → V ⊕ W) := by
    intro u v huv
    exact Sum.inl.inj huv
  have hinr : Function.Injective (Sum.inr : W → V ⊕ W) := by
    intro u v huv
    exact Sum.inr.inj huv
  have hρspin (a : Fin 3) (u : V) :
      (ρ * spin a u).trace = 0 := by
    change (pairHamDensity JV * spin a u).trace = 0
    rw [pairHamDensity_trace_mul, groundMean_pairHam_spin_zero]
  have hdiagLeft (u v : V) :
      (τ * exchange (Sum.inl u) (Sum.inl v)).trace =
        (ρ * exchange u v).trace := by
    rw [← embed_exchange hinl u v]
    exact hleft _
  have hdiagRight (u v : W) :
      (τ * exchange (Sum.inr u) (Sum.inr v)).trace =
        (σ * exchange u v).trace := by
    rw [← embed_exchange hinr u v]
    exact hright _
  have hcross (u : V) (v : W) :
      (τ * exchange (Sum.inl u) (Sum.inr v)).trace = 0 := by
    simp only [exchange, Matrix.mul_sum, Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [← embed_spin hinl a u, ← embed_spin hinr a v,
      hprod, hρspin, zero_mul]
  have hcross' (u : W) (v : V) :
      (τ * exchange (Sum.inr u) (Sum.inl v)).trace = 0 := by
    rw [exchange_comm (Sum.inr u) (Sum.inl v)]
    exact hcross v u
  have henergy :
      (τ * pairHam J).trace =
        (ρ * pairHam JV).trace + (σ * pairHam JW).trace := by
    simp only [pairHam, Matrix.mul_smul, Matrix.mul_sum,
      Matrix.mul_add, Matrix.trace_smul, Matrix.trace_sum,
      Matrix.trace_add, smul_eq_mul,
      Fintype.sum_sum_type, hdiagLeft, hdiagRight, hcross, hcross',
      mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    dsimp only [JV, JW]
    ring
  have hρenergy :
      (ρ * pairHam JV).trace = (groundEnergy (pairHam JV) : ℂ) := by
    change (pairHamDensity JV * pairHam JV).trace = _
    rw [pairHamDensity_trace_mul, groundMean_pairHam_self]
  have hσenergy :
      (σ * pairHam JW).trace = (groundEnergy (pairHam JW) : ℂ) := by
    change (pairHamDensity JW * pairHam JW).trace = _
    rw [pairHamDensity_trace_mul, groundMean_pairHam_self]
  have hbound := groundEnergy_le_trace (pairHam_isHermitian J) hτ
  rw [henergy, hρenergy, hσenergy] at hbound
  simpa only [Complex.add_re, Complex.ofReal_re] using hbound

/-- **Packing.** Disjoint copies of a block, by induction with the theorem on two blocks. -/
theorem groundEnergy_pairHam_packing {m : ℕ} (φ : Fin m × W → V) (hφ : Function.Injective φ) (J : V → V → ℝ)
    (h0 : ∀ u, J u u = 0) (J' : W → W → ℝ) (h : ∀ c u v, J (φ (c, u)) (φ (c, v)) = J' u v) :
    groundEnergy (pairHam J) ≤ m * groundEnergy (pairHam J') := by
  classical
  induction m generalizing V with
  | zero =>
      simpa using groundEnergy_pairHam_nonpos J h0
  | succ m ih =>
      let R := {v : V // v ∉ Set.range (fun w : W => φ (0, w))}
      have hrest (p : Fin m × W) :
          φ (p.1.succ, p.2) ∉ Set.range (fun w : W => φ (0, w)) := by
        rintro ⟨w, hw⟩
        have hh : (0 : ℕ) = (p.1 : ℕ) + 1 :=
          congrArg (fun z : Fin (m + 1) × W => (z.1 : ℕ)) (hφ hw)
        omega
      let φ' : Fin m × W → R := fun p =>
        ⟨φ (p.1.succ, p.2), hrest p⟩
      have hφ' : Function.Injective φ' := by
        intro p q hpq
        have hpq' : (p.1.succ, p.2) = (q.1.succ, q.2) :=
          hφ (congrArg Subtype.val hpq)
        apply Prod.ext
        · apply Fin.ext
          have hh :=
            congrArg (fun z : Fin (m + 1) × W => (z.1 : ℕ)) hpq'
          simpa using hh
        · exact congrArg (fun z : Fin (m + 1) × W => z.2) hpq'
      let f : W ⊕ R → V :=
        Sum.elim (fun w => φ (0, w)) Subtype.val
      have hf : Function.Bijective f := by
        constructor
        · intro x y hxy
          cases x with
          | inl u =>
              cases y with
              | inl v =>
                  apply congrArg Sum.inl
                  exact congrArg Prod.snd (hφ hxy)
              | inr v =>
                  exact False.elim (v.property ⟨u, hxy⟩)
          | inr u =>
              cases y with
              | inl v =>
                  exact False.elim (u.property ⟨v, hxy.symm⟩)
              | inr v =>
                  apply congrArg Sum.inr
                  exact Subtype.ext hxy
        · intro v
          by_cases hv : v ∈ Set.range (fun w : W => φ (0, w))
          · obtain ⟨w, hw⟩ := hv
            exact ⟨Sum.inl w, hw⟩
          · exact ⟨Sum.inr ⟨v, hv⟩, rfl⟩
      let e : W ⊕ R ≃ V := Equiv.ofBijective f hf
      let Jr : R → R → ℝ := fun u v => J u.1 v.1
      have hfirst :
          (fun u v : W => J (e (Sum.inl u)) (e (Sum.inl v))) = J' := by
        funext u v
        exact h 0 u v
      have hsplit := groundEnergy_pairHam_sum
        (fun x y : W ⊕ R => J (e x) (e y))
      rw [groundEnergy_pairHam_equiv e J, hfirst] at hsplit
      change groundEnergy (pairHam J) ≤ groundEnergy (pairHam J') +
        groundEnergy (pairHam Jr) at hsplit
      have hr :
          groundEnergy (pairHam Jr) ≤ (m : ℝ) * groundEnergy (pairHam J') := by
        apply ih (φ := φ') (J := Jr)
        · exact hφ'
        · intro u
          exact h0 u.1
        · intro c u v
          exact h c.succ u v
      calc
        groundEnergy (pairHam J) ≤
            groundEnergy (pairHam J') + groundEnergy (pairHam Jr) := hsplit
        _ ≤ groundEnergy (pairHam J') +
            (m : ℝ) * groundEnergy (pairHam J') := by
          linarith only [hr]
        _ = ((m + 1 : ℕ) : ℝ) * groundEnergy (pairHam J') := by
          push_cast
          ring

end Generic

end J1J2NeelLRO
