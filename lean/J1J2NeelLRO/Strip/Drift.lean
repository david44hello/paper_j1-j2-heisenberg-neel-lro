-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Strip.Slab
import all J1J2NeelLRO.Strip.Slab
import all J1J2NeelLRO.Strip.Chain

/-!
# The expectation of a projection under the drift of the density matrices
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {S κ : Type*} [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ] {A : Conf S → Matrix κ κ ℂ}

/-- A positive contraction has expectation between zero and the trace of a positive slab matrix. -/
private theorem slab_trace_mul_bounds
    (hA : ∑ s, A s * (A s)ᴴ = 1) (n : ℕ)
    {τ σ : Matrix κ κ ℂ} (hτ : τ.PosSemidef) (hσ : σ.PosSemidef)
    {X : Op (Fin 2 × Fin n × S)} (hX : X.PosSemidef) (hX' : (1 - X).PosSemidef) :
    0 ≤ (slabState A n ![τ, σ] * X).trace.re ∧
      (slabState A n ![τ, σ] * X).trace.re ≤ (τ.trace * σ.trace).re := by
  have hs := slabState_two_posSemidef (A := A) n hτ hσ
  constructor
  · have hX0 : (X - (0 : Op (Fin 2 × Fin n × S))).PosSemidef := by
      simpa using hX
    simpa using (trace_mul_mono hs hX0)
  · simpa only [mul_one, trace_slabState_two hA] using
      (trace_mul_mono hs hX')

/-- Replacing the first boundary matrix loses at most the trace of its negative error. -/
private theorem slab_drift_sub_left_bound
    (hA : ∑ s, A s * (A s)ᴴ = 1) (n : ℕ)
    {ρ σ P Q τ : Matrix κ κ ℂ} (hτ : IsState τ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (h : ρ - σ = P - Q) {η : ℝ} (hQη : Q.trace.re ≤ η)
    {X : Op (Fin 2 × Fin n × S)} (hX : X.PosSemidef) (hX' : (1 - X).PosSemidef) :
    (slabState A n ![σ, τ] * X).trace.re - η ≤
      (slabState A n ![ρ, τ] * X).trace.re := by
  have hP0 :=
    (slab_trace_mul_bounds (A := A) hA n hP hτ.1 hX hX').1
  have hQ1 :=
    (slab_trace_mul_bounds (A := A) hA n hQ hτ.1 hX hX').2
  rw [hτ.2, mul_one] at hQ1
  have hd := congrArg
    (fun M : Op (Fin 2 × Fin n × S) => (M * X).trace.re)
    (slabState_two_sub_left (A := A) n ρ σ τ)
  rw [h, slabState_two_sub_left] at hd
  simp only [sub_mul, Matrix.trace_sub, Complex.sub_re] at hd
  linarith

/-- Replacing the second boundary matrix loses at most the trace of its negative error. -/
private theorem slab_drift_sub_right_bound
    (hA : ∑ s, A s * (A s)ᴴ = 1) (n : ℕ)
    {ρ σ P Q τ : Matrix κ κ ℂ} (hτ : IsState τ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (h : ρ - σ = P - Q) {η : ℝ} (hQη : Q.trace.re ≤ η)
    {X : Op (Fin 2 × Fin n × S)} (hX : X.PosSemidef) (hX' : (1 - X).PosSemidef) :
    (slabState A n ![τ, σ] * X).trace.re - η ≤
      (slabState A n ![τ, ρ] * X).trace.re := by
  have hP0 :=
    (slab_trace_mul_bounds (A := A) hA n hτ.1 hP hX hX').1
  have hQ1 :=
    (slab_trace_mul_bounds (A := A) hA n hτ.1 hQ hX hX').2
  rw [hτ.2, one_mul] at hQ1
  have hd := congrArg
    (fun M : Op (Fin 2 × Fin n × S) => (M * X).trace.re)
    (slabState_two_sub_right (A := A) n τ ρ σ)
  rw [h, slabState_two_sub_right] at hd
  simp only [sub_mul, Matrix.trace_sub, Complex.sub_re] at hd
  linarith

/-- If `ρ` differs from `σ` by `P - Q` with traces at most `η`, then the expectation of an operator `0 ≤ X ≤ 1` on two strips falls by at
most `2 η`: replace one density matrix after the other. -/
theorem slab_drift_two (hA : ∑ s, A s * (A s)ᴴ = 1) (n : ℕ) {ρ σ P Q : Matrix κ κ ℂ} (hρ : IsState ρ) (hσ : IsState σ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (h : ρ - σ = P - Q) {η : ℝ} (hPη : P.trace.re ≤ η) (hQη : Q.trace.re ≤ η)
    {X : Op (Fin 2 × Fin n × S)} (hX : X.PosSemidef) (hX' : (1 - X).PosSemidef) :
    (slabState A n ![σ, σ] * X).trace.re - 2 * η ≤ (slabState A n ![ρ, ρ] * X).trace.re := by
  have hleft :=
    slab_drift_sub_left_bound (A := A) hA n hρ hP hQ h hQη hX hX'
  have hright :=
    slab_drift_sub_right_bound (A := A) hA n hσ hP hQ h hQη hX hX'
  linarith

/-- A two-strip configuration is a pair of configurations. -/
private def twoStripConfEquiv (V : Type*) :
    Conf (Fin 2 × V) ≃ Conf V × Conf V where
  toFun x := (fun v => x (0, v), fun v => x (1, v))
  invFun p := fun v => if v.1 = 0 then p.1 v.2 else p.2 v.2
  left_inv x := by
    funext v
    rcases v with ⟨a, v⟩
    fin_cases a <;> simp
  right_inv p := by
    rcases p with ⟨p, q⟩
    simp

/-- Embedding on one strip imposes equality of the configurations on the other strip. -/
private theorem embed_strip_apply
    {V : Type*} [Fintype V] [DecidableEq V]
    (a b : Fin 2) (hab : a ≠ b) (Y : Op V)
    (x y : Conf (Fin 2 × V)) :
    embed (fun v : V => (a, v)) Y x y =
      if (fun v => x (b, v)) = (fun v => y (b, v)) then
        Y (fun v => x (a, v)) (fun v => y (a, v))
      else 0 := by
  classical
  have hsplit : ∀ c : Fin 2, c = a ∨ c = b := by
    intro c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  have hcond :
      (∀ j : Fin 2 × V, (∀ v : V, j ≠ (a, v)) → x j = y j) ↔
        (fun v => x (b, v)) = (fun v => y (b, v)) := by
    constructor
    · intro h
      funext v
      apply h (b, v)
      intro w hbw
      exact hab (congrArg Prod.fst hbw).symm
    · intro h j hj
      rcases j with ⟨c, v⟩
      rcases hsplit c with hc | hc
      · subst c
        exact False.elim (hj v rfl)
      · subst c
        exact congrFun h v
  change
    (if ∀ j : Fin 2 × V, (∀ v : V, j ≠ (a, v)) → x j = y j then
      Y (fun v => x (a, v)) (fun v => y (a, v)) else 0) = _
  by_cases hc : (fun v => x (b, v)) = (fun v => y (b, v))
  · rw [if_pos (hcond.mpr hc), if_pos hc]
  · have hnc :
        ¬ (∀ j : Fin 2 × V, (∀ v : V, j ≠ (a, v)) → x j = y j) :=
      fun hh => hc (hcond.mp hh)
    rw [if_neg hnc, if_neg hc]

/-- The expectation of a first-factor operator in a product matrix factors. -/
private theorem trace_mul_of_split
    {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (e : ι ≃ β × β)
    {M N Y : Matrix β β ℂ} {R X : Matrix ι ι ℂ}
    (hR : ∀ x y, R x y = M (e x).1 (e y).1 * N (e x).2 (e y).2)
    (hX : ∀ x y, X x y =
      if (e x).2 = (e y).2 then Y (e x).1 (e y).1 else 0) :
    (R * X).trace = (M * Y).trace * N.trace := by
  classical
  calc
    (R * X).trace =
        ∑ p : β × β, ∑ q : β × β,
          (M p.1 q.1 * N p.2 q.2) *
            (if q.2 = p.2 then Y q.1 p.1 else 0) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Fintype.sum_equiv e _ _ ?_
      intro x
      refine Fintype.sum_equiv e _ _ ?_
      intro y
      rw [hR x y, hX y x]
    _ = ∑ i : β, ∑ u : β, ∑ j : β,
          (M i j * N u u) * Y j i := by
      simp [Fintype.sum_prod_type, mul_ite]
    _ = ∑ i : β, ∑ j : β, ∑ u : β,
          (M i j * Y j i) * N u u := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro j hj
      refine Finset.sum_congr rfl ?_
      intro u hu
      ring
    _ = (M * Y).trace * N.trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]

/-- The chain state indexed by configurations of its sites. -/
private def stripChainState (A : Conf S → Matrix κ κ ℂ)
    (n : ℕ) (τ : Matrix κ κ ℂ) : Op (Fin n × S) :=
  fun x y => chainState A τ n
    (fun j i => x (j, i)) (fun j i => y (j, i))

/-- The trace of a strip state is the trace of its boundary matrix. -/
private theorem trace_stripChainState
    (hA : ∑ s, A s * (A s)ᴴ = 1) (n : ℕ) (τ : Matrix κ κ ℂ) :
    (stripChainState A n τ).trace = τ.trace := by
  let e : Conf (Fin n × S) ≃ (Fin n → Conf S) :=
    { toFun := fun x j i => x (j, i)
      invFun := fun w v => w v.1 v.2
      left_inv := by
        intro x
        funext v
        rcases v with ⟨j, i⟩
        rfl
      right_inv := by
        intro w
        rfl }
  calc
    (stripChainState A n τ).trace = (chainState A τ n).trace := by
      unfold Matrix.trace
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = τ.trace := trace_chainState hA τ n

/-- Each entry of a two-strip state is the product of its strip entries. -/
private theorem slabState_two_apply_split
    (n : ℕ) (τ σ : Matrix κ κ ℂ)
    (x y : Conf (Fin 2 × Fin n × S)) :
    slabState A n ![τ, σ] x y =
      stripChainState A n τ
          (fun v => x (0, v)) (fun v => y (0, v)) *
        stripChainState A n σ
          (fun v => x (1, v)) (fun v => y (1, v)) := by
  simp [slabState, Fin.prod_univ_two, stripChainState, chainState]

/-- An observable supported on one strip depends on the other boundary matrix only through its trace. -/
private theorem trace_slabState_two_embed_other_of_trace_eq
    (hA : ∑ s, A s * (A s)ᴴ = 1) (n : ℕ)
    (τ σ σ' : Matrix κ κ ℂ) (hσσ' : σ.trace = σ'.trace)
    (Y : Op (Fin n × S)) :
    (slabState A n ![τ, σ] *
        embed (fun v : Fin n × S => ((0 : Fin 2), v)) Y).trace =
      (slabState A n ![τ, σ'] *
        embed (fun v : Fin n × S => ((0 : Fin 2), v)) Y).trace ∧
    (slabState A n ![σ, τ] *
        embed (fun v : Fin n × S => ((1 : Fin 2), v)) Y).trace =
      (slabState A n ![σ', τ] *
        embed (fun v : Fin n × S => ((1 : Fin 2), v)) Y).trace := by
  have hzero (α β : Matrix κ κ ℂ) :
      (slabState A n ![α, β] *
          embed (fun v : Fin n × S => ((0 : Fin 2), v)) Y).trace =
        (stripChainState A n α * Y).trace * β.trace := by
    calc
      _ = (stripChainState A n α * Y).trace *
          (stripChainState A n β).trace := by
        refine trace_mul_of_split
          (twoStripConfEquiv (Fin n × S))
          (M := stripChainState A n α)
          (N := stripChainState A n β) (Y := Y) ?_ ?_
        · intro x y
          exact slabState_two_apply_split (A := A) n α β x y
        · intro x y
          exact embed_strip_apply 0 1 (by decide) Y x y
      _ = _ := by rw [trace_stripChainState hA]
  have hone (α β : Matrix κ κ ℂ) :
      (slabState A n ![α, β] *
          embed (fun v : Fin n × S => ((1 : Fin 2), v)) Y).trace =
        (stripChainState A n β * Y).trace * α.trace := by
    calc
      _ = (stripChainState A n β * Y).trace *
          (stripChainState A n α).trace := by
        refine trace_mul_of_split
          ((twoStripConfEquiv (Fin n × S)).trans
            (Equiv.prodComm (Conf (Fin n × S)) (Conf (Fin n × S))))
          (M := stripChainState A n β)
          (N := stripChainState A n α) (Y := Y) ?_ ?_
        · intro x y
          change slabState A n ![α, β] x y =
            stripChainState A n β
                (fun v => x (1, v)) (fun v => y (1, v)) *
              stripChainState A n α
                (fun v => x (0, v)) (fun v => y (0, v))
          rw [slabState_two_apply_split]
          exact mul_comm _ _
        · intro x y
          exact embed_strip_apply 1 0 (by decide) Y x y
      _ = _ := by rw [trace_stripChainState hA]
  constructor
  · rw [hzero τ σ, hzero τ σ', hσσ']
  · rw [hone σ τ, hone σ' τ, hσσ']

/-- An operator on the strip `a` alone does not see the density matrix of the other strip, and its expectation falls by at most `η`. -/
theorem slab_drift_one (hA : ∑ s, A s * (A s)ᴴ = 1) (n : ℕ) {ρ σ P Q : Matrix κ κ ℂ} (hρ : IsState ρ) (hσ : IsState σ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (h : ρ - σ = P - Q) {η : ℝ} (hPη : P.trace.re ≤ η) (hQη : Q.trace.re ≤ η)
    (a : Fin 2) {Y : Op (Fin n × S)} (hY : Y.PosSemidef) (hY' : (1 - Y).PosSemidef) :
    (slabState A n ![σ, σ] * embed (fun v => (a, v)) Y).trace.re - η ≤
      (slabState A n ![ρ, ρ] * embed (fun v => (a, v)) Y).trace.re := by
  have hi : Function.Injective (fun v : Fin n × S => (a, v)) := by
    intro v w hvw
    exact congrArg Prod.snd hvw
  have hX : (embed (fun v : Fin n × S => (a, v)) Y).PosSemidef :=
    embed_posSemidef hi hY
  have hX' : (1 - embed (fun v : Fin n × S => (a, v)) Y).PosSemidef := by
    simpa only [embed_sub, embed_one] using (embed_posSemidef hi hY')
  have hother := trace_slabState_two_embed_other_of_trace_eq
    (A := A) hA n ρ ρ σ (hρ.2.trans hσ.2.symm) Y
  fin_cases a
  · have hstep :=
      slab_drift_sub_left_bound (A := A) hA n hσ hP hQ h hQη hX hX'
    calc
      _ ≤ (slabState A n ![ρ, σ] *
          embed (fun v : Fin n × S => ((0 : Fin 2), v)) Y).trace.re := hstep
      _ = _ := (congrArg Complex.re hother.1).symm
  · have hstep :=
      slab_drift_sub_right_bound (A := A) hA n hσ hP hQ h hQη hX hX'
    calc
      _ ≤ (slabState A n ![σ, ρ] *
          embed (fun v : Fin n × S => ((1 : Fin 2), v)) Y).trace.re := hstep
      _ = _ := (congrArg Complex.re hother.2).symm

end J1J2NeelLRO
