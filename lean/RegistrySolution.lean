/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.ZMod.Basic

import J1J2NeelLRO.Proofs.Section2BondRP
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-!
# Ground-state simplicity on the reflected spin cylinder

In the time-reversed reflection basis, Pauli normalization gives four
times the spin-half Hamiltonian in §2.3. Width L/2 gives the square
torus. The conclusion includes the singular endpoint and strict
positivity of the unnormalized reflected trace. This result concerns
the coefficient-matrix representation.
-/

@[expose] public section
noncomputable section
namespace PauliGround

open Matrix Finset
open scoped ComplexOrder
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

abbrev Sites (w L : ℕ) := Fin w × ZMod L

section Cylinder
variable {w L : ℕ} [NeZero L]

/-- One horizontal bond and two diagonal bonds across neighboring columns. -/
def rowKernel (g : ℝ) (x y : ZMod L) : ℝ :=
  if x = y then 1 else if y = x + 1 ∨ x = y + 1 then g else 0

/-- Exchange coefficients on the open cylinder, periodic in the second index. -/
def exchange (g : ℝ) (x y : Sites w L) : ℝ :=
  if x.1 = y.1 then
    if y.2 = x.2 + 1 ∨ x.2 = y.2 + 1 then 1 else 0
  else if x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val then rowKernel g x.2 y.2 else 0

/-- Two copies of the physical crossing matrix, one on each boundary column. -/
def boundaryGram (g : ℝ) (x y : Sites w L) : ℝ :=
  if x.1 = y.1 ∧ (x.1.val = 0 ∨ x.1.val + 1 = w) then rowKernel g x.2 y.2 else 0
end Cylinder
/-- Every site in the starting layer is distinguished by a crossing row.
Each later site is distinguished among the remaining sites by an exchange
row of an earlier site. -/
private def layered (g : ℝ) (level : V → ℕ) (J : V → V → ℝ) (b : Fin m → V → ℝ) : Prop :=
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
    J1J2NeelLRO.IsIrreducibleFamily (half S J) (channels S b) := by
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
open J1J2NeelLRO J1J2NeelLRO.Proofs.Section2BondRP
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
      (lieb_schupp_abs_variational_and_kernel_invariance_proof H hh B hb).1 X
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
  have h := (lieb_schupp_abs_variational_and_kernel_invariance_proof H hh B hb).2.1 C hc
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
private theorem layered_ground_simplicity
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
  obtain ⟨hpd,hu,hr⟩ := J1J2NeelLRO.Proofs.Section2BondRP.ground_uniqueness_and_strict_bond_rp_proof
    (half S J) hh (channels S b) hb hi e P hn hp' he
  refine ⟨hi, e, P, hpd, he, hlow, fun C => ⟨fun h => hu C (hmin C h), ?_⟩,hu,hr⟩
  rintro ⟨z, rfl⟩
  have hsm : action (half S J) (channels S b) (z • P) = (e : ℂ) • z • P := by
    change op _ _ (z • P) = _
    rw [map_smul, show op (half S J) (channels S b) P = _ from he, smul_comm]
  simp [hsm,trace_smul]

section CylinderProof
open J1J2NeelLRO
variable {w L : ℕ}

private theorem nonwrap (hl : 4 ≤ L) :
    (1 : ZMod L) ≠ 0 ∧ (2 : ZMod L) ≠ 0 := by
  have aux (a : ℕ) (h : 0 < a) (h' : a < L) : (a : ZMod L) ≠ 0 := by
    intro ha
    have hc := ZMod.val_natCast_of_lt h'
    rw [ha,ZMod.val_zero] at hc
    omega
  exact ⟨by simpa using aux 1 (by decide) (by omega), by simpa using aux 2 (by decide) (by omega)⟩

private theorem row_eq (hl : 4 ≤ L) (g : ℝ) (x y : ZMod L) :
    rowKernel g x y = crossingKernelPhys L g x y := by
  have hn (z : ZMod L) : z ≠ z+1 := by
    intro h
    exact (nonwrap hl).1 (add_left_cancel (show z + 1 = z + 0 by simpa using h.symm))
  have hn2 : y = x+1 → x ≠ y+1 := by
    rintro rfl h
    apply (nonwrap hl).2
    apply add_left_cancel (a := x)
    rw [add_zero, ← one_add_one_eq_two, ← add_assoc]
    exact h.symm
  simp only [crossingKernelPhys,cyclicShift,Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,Matrix.transpose_apply,
    smul_eq_mul,rowKernel]
  by_cases he : x = y
  · subst y; simp [hn]
  rw [ite_eq_right he, ite_eq_right he, zero_add]
  by_cases h : y = x+1
  · rw [ite_eq_left (Or.inl h),ite_eq_left h,ite_eq_right (hn2 h),add_zero,mul_one]
  by_cases h' : x = y+1
  · rw [ite_eq_left (Or.inr h'),ite_eq_right h,ite_eq_left h',zero_add,mul_one]
  simp [h,h']

private theorem exch_symm (g : ℝ) (x y : Sites w L) : exchange g x y = exchange g y x := by
  unfold exchange rowKernel
  simp only [eq_comm (a := x.1) (b := y.1),eq_comm (a := x.2) (b := y.2),or_comm]

private theorem exch_diag (hl : 4 ≤ L) (g : ℝ) (x : Sites w L) : exchange g x x = 0 := by
  have h : x.2 ≠ x.2 + 1 := by
    intro h
    exact (nonwrap hl).1 (add_left_cancel (show x.2 + 1 = x.2 + 0 by simpa using h.symm))
  simp [exchange,h]

private theorem cylinder_layers (g : ℝ) (b : Fin m → Sites w L → ℝ)
    (hb : crossing b = boundaryGram g) :
    layered g (fun x => x.1.val) (exchange g) b := by
  unfold layered
  dsimp only
  constructor
  · intro x hx
    rw [hb]
    refine ⟨by simp [boundaryGram,hx,rowKernel], ?_⟩
    intro y hy
    by_cases hxy : x.1 = y.1
    · have hn : x.2 ≠ y.2 := fun h => hy (Prod.ext hxy h).symm
      rw [boundaryGram, ite_eq_left ⟨hxy, Or.inl hx⟩,rowKernel, ite_eq_right hn]
      split <;> simp
    simp [boundaryGram,hxy]
  · intro x hx
    let z : Sites w L := (⟨x.1.val-1,by omega⟩,x.2)
    have hz : z.1.val + 1 = x.1.val := Nat.sub_add_cancel hx
    have hne : z.1 ≠ x.1 := fun h => by rw [h] at hz; omega
    refine ⟨z, by omega, ?_, ?_⟩
    · rw [exchange,ite_eq_right hne,ite_eq_left (Or.inl hz)]
      exact ite_eq_left rfl
    intro y hy hyx
    have hn : z.1 ≠ y.1 := fun h => by rw [h] at hz; omega
    rw [exchange,ite_eq_right hn]
    split
    next h =>
      have hxy : x.1 = y.1 := Fin.ext (by omega)
      have hn' : z.2 ≠ y.2 := fun h => hyx (Prod.ext hxy h).symm
      rw [rowKernel,ite_eq_right hn']
      split <;> simp
    next => exact Or.inl rfl

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem gram_exists [NeZero L] (w : ℕ) (hl : 4 ≤ L) (hev : Even L)
    (g : ℝ) (h0 : 0 ≤ g) (hg : g ≤ 1/2) :
    ∃ m : ℕ, ∃ b : Fin m → Sites w L → ℝ, crossing b = boundaryGram g := by
  have hk := ((Proofs.Section2BondRP.crossing_kernel_psd_and_singular_boundary_proof
    L hev hl).1 g h0 hg).2
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hk.nonneg
  let B : Sites w L → Sites w L → ℝ := fun z x =>
    if z.1 = x.1 ∧ (x.1.val = 0 ∨ x.1.val + 1 = w) then R z.2 x.2 else 0
  let e := Fintype.equivFin (Sites w L)
  refine ⟨_,fun i => B (e.symm i), ?_⟩
  funext x y
  rw [crossing, e.symm.sum_comp (fun z => B z x * B z y), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x.1]
  · rw [boundaryGram,row_eq hl, hR, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
    by_cases hx : x.1.val = 0 ∨ x.1.val + 1 = w
    · by_cases he : x.1 = y.1
      · have hy : y.1.val = 0 ∨ y.1.val + 1 = w := he ▸ hx
        simp [B,he,hy]
      simp [B,hx,he]
    simp [B,hx]
  · intro i _ hi
    simp [B,hi]
  · simp
end CylinderProof

section Existence
variable [DecidableEq V] (e : Fin d ≃ (V → Bool))

private def move (x : V) (a : Fin 3) (i : Fin d) :=
  if a = 2 then i else e.symm (Function.update (e i) x (!(e i x)))

private def phase (a : Fin 3) (u : Bool) : ℂ :=
  if a = 0 then 1 else if a = 1 then (if u then Complex.I else -Complex.I)
  else (if u then -1 else 1)

private def site : Spins V d := fun x a => Matrix.of fun i j =>
  if move e x a i = j then phase a (e i x) else 0

omit [Fintype V] in
private theorem moved (x : V) (a : Fin 3) (i : Fin d) :
    e (move e x a i) x = if a = 2 then e i x else !(e i x) := by
  unfold move
  split <;> simp

omit [Fintype V] in
private theorem twice (x : V) (a : Fin 3) (i : Fin d) :
    move e x a (move e x a i) = i := by
  by_cases h : a = 2
  · simp [move,h]
  apply e.injective
  simp [move,h]

omit [Fintype V] in
private theorem entry (x y : V) (a b : Fin 3) (i j : Fin d) :
    (site e x a * site e y b) i j =
      if move e y b (move e x a i) = j then
        phase a (e i x) * phase b (e (move e x a i) y) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (move e x a i)]
  · simp only [site,Matrix.of_apply,ite_true, mul_ite,mul_zero]
  · intro k _ hk
    simp [site,hk.symm]
  · simp

omit [Fintype V] in
private theorem site_pauli : pauli (site e) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x a
    unfold Matrix.IsHermitian
    ext i j
    rw [Matrix.conjTranspose_apply]
    by_cases h : move e x a i = j
    · subst j
      simp only [site,Matrix.of_apply,twice,ite_true,moved]
      fin_cases a <;> cases e i x <;> simp [phase]
    have h' : move e x a j ≠ i := by
      intro hh
      apply h
      rw [← hh,twice]
    simp [site,h,h']
  · intro x a
    ext i j
    rw [entry,twice,moved,Matrix.one_apply]
    split
    · fin_cases a <;> cases e i x <;> simp [phase,Complex.I_mul_I]
    rfl
  · intro x a b hab
    ext i j
    rw [Matrix.neg_apply,entry,entry,moved,moved]
    have he : move e x b (move e x a i) = move e x a (move e x b i) := by
      by_cases ha : a = 2
      · simp [move,ha]
      by_cases hb : b = 2
      · simp [move,hb]
      simp [move,ha,hb]
    rw [he]
    split
    · fin_cases a <;> fin_cases b <;> cases e i x <;> simp_all [phase]
    simp
  · intro x a
    ext i j
    rw [entry, moved, Matrix.smul_apply,smul_eq_mul]
    have he : move e x (a+2) (move e x (a+1) i) = move e x a i := by
      fin_cases a <;> norm_num [move, Fin.reduceAdd]
    rw [he]
    simp only [site, Matrix.of_apply]
    split
    · fin_cases a <;> cases e i x <;> norm_num [phase,Complex.I_mul_I,Fin.reduceAdd]
    simp
  · intro x y hxy a b
    ext i j
    rw [entry,entry]
    have h1 : e (move e x a i) y = e i y := by unfold move; split <;> simp [hxy.symm]
    have h2 : e (move e y b i) x = e i x := by unfold move; split <;> simp [hxy]
    have he : move e y b (move e x a i) = move e x a (move e y b i) := by
      by_cases ha : a = 2
      · simp [ha,move]
      by_cases hb : b = 2
      · simp [hb,move]
      simp [move,ha,hb,hxy,hxy.symm,Function.update_comm hxy]
    rw [he,h1,h2,mul_comm]

private theorem has_spins (hd : d = 2 ^ Fintype.card V) : ∃ S : Spins V d, pauli S := by
  let e : Fin d ≃ (V → Bool) := Fintype.equivOfCardEq (by simp [hd])
  exact ⟨site e,site_pauli e⟩
end Existence

/-- For an open half-cylinder of width w at least two and even circumference
L at least four, the local Pauli triples and the prescribed boundary Gram
factorization both exist. Every such realization has irreducible half-system
action, a positive definite minimizing coefficient matrix, a simple lowest
eigenvalue and strictly positive unnormalized reflected trace. No inverse
of the crossing matrix is needed, including at g = 1/2. -/
theorem cylinder_ground_simplicity
    (w L : ℕ) [NeZero L] (_hw : 2 ≤ w) (hl : 4 ≤ L) (hev : Even L)
    (g : ℝ) (hg : 0 ≤ g) (hg' : g ≤ 1/2) :
    let d := 2 ^ (w * L)
    (∃ S : Spins (Sites w L) d, pauli S) ∧
    (∃ m : ℕ, ∃ b : Fin m → Sites w L → ℝ, crossing b = boundaryGram g) ∧
    ∀ (S : Spins (Sites w L) d) (_hp : pauli S)
      (m : ℕ) (b : Fin m → Sites w L → ℝ), crossing b = boundaryGram g →
    let H := half S (exchange g)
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
  let d := 2 ^ (w * L)
  have hd : d = 2 ^ Fintype.card (Sites w L) := by simp [Sites,d,ZMod.card]
  refine ⟨has_spins hd, gram_exists w hl hev g hg hg', ?_⟩
  intro S hp m b hb
  exact layered_ground_simplicity _ d m hd S hp g hg hg' (exchange g)
    (exch_diag hl g) (exch_symm g) b (fun x => x.1.val) (cylinder_layers g b hb)

end PauliGround
