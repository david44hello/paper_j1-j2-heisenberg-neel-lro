-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import J1J2NeelLRO.Defs
public import J1J2NeelLRO.Spin.Embed
public import J1J2NeelLRO.Witness.SpinInvariants
public import J1J2NeelLRO.Witness.Null

/-!
# Part 3: From Pauli-word normal forms to operator identities modulo `nullOps`

This module formalizes Part 3 of `checks/COMPUTER_CHECKS.md`:
1. Any finite complex linear combination of Pauli words on `Box`, each supported on at most six
   sites, whose normal form (formal sum of lattice-symmetry equivalence classes of fitting
   pairings) vanishes lies in `nullOps`.
2. Each omitted word has an odd occurrence count on at least one spin axis. Such words of any
   support belong to `nullOps`.
3. In `DualWitness.IsValidNormalForm`, the six exact splits into retained and omitted words and
   the vanishing pairing sums imply the operator identity modulo `nullOps`. The support,
   multiplier, patch and residual-charge conditions carry over separately to
   `DualWitness.IsValid`. With the same valid outer table this gives `CoupledWitness` from
   `NormalFormCoupledWitness`.
-/

@[expose] public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

open SpinInvariants

/-! ### Basic properties of `latticeSym` and `PairingEquiv` (definitions are in `Defs.lean`) -/

theorem latticeSym_injective (t : ℤ × ℤ) (e₁ e₂ : ℤˣ) (s : Bool) :
    Function.Injective (latticeSym t e₁ e₂ s) := by
  intro c₁ c₂ h
  simp only [latticeSym, Prod.mk.injEq] at h
  have h1 : (if s then c₁.swap else c₁).1 = (if s then c₂.swap else c₂).1 := by
    have ha : (e₁ : ℤ) * (if s then c₁.swap else c₁).1 = (e₁ : ℤ) * (if s then c₂.swap else c₂).1 :=
      add_left_cancel h.1
    rcases Int.units_eq_one_or e₁ with he | he <;> simp [he] at ha <;> omega
  have h2 : (if s then c₁.swap else c₁).2 = (if s then c₂.swap else c₂).2 := by
    have ha : (e₂ : ℤ) * (if s then c₁.swap else c₁).2 = (e₂ : ℤ) * (if s then c₂.swap else c₂).2 :=
      add_left_cancel h.2
    rcases Int.units_eq_one_or e₂ with he | he <;> simp [he] at ha <;> omega
  cases s
  · exact Prod.ext h1 h2
  · exact Prod.ext h2 h1

theorem pairingEquiv_refl (p : Finset (Sym2 Box)) : PairingEquiv p p := by
  refine ⟨(0, 0), 1, 1, false, ?_, ?_⟩ <;>
    exact fun a b hab => ⟨a, b, by simp [latticeSym], by simp [latticeSym], hab⟩

private theorem latticeSym_inv (t : ℤ × ℤ) (e₁ e₂ : ℤˣ) (s : Bool) :
    ∃ (t' : ℤ × ℤ) (e₁' e₂' : ℤˣ) (s' : Bool),
      ∀ c, latticeSym t' e₁' e₂' s' (latticeSym t e₁ e₂ s c) = c := by
  have hsq (e : ℤˣ) (x : ℤ) : (e : ℤ) * ((e : ℤ) * x) = x := by
    rcases Int.units_eq_one_or e with he | he <;> simp [he]
  cases s
  · refine ⟨(-(e₁ * t.1), -(e₂ * t.2)), e₁, e₂, false, fun ⟨x, y⟩ => ?_⟩
    simp only [latticeSym, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
    constructor <;> [have := hsq e₁ x; have := hsq e₂ y] <;> nlinarith
  · refine ⟨(-(e₂ * t.2), -(e₁ * t.1)), e₂, e₁, true, fun ⟨x, y⟩ => ?_⟩
    simp only [latticeSym, ↓reduceIte, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor <;> [have := hsq e₂ x; have := hsq e₁ y] <;> nlinarith

private theorem latticeSym_comp (t₁ : ℤ × ℤ) (a₁ b₁ : ℤˣ) (s₁ : Bool)
    (t₂ : ℤ × ℤ) (a₂ b₂ : ℤˣ) (s₂ : Bool) :
    ∃ (t : ℤ × ℤ) (a b : ℤˣ) (s : Bool),
      ∀ c, latticeSym t₂ a₂ b₂ s₂ (latticeSym t₁ a₁ b₁ s₁ c) = latticeSym t a b s c := by
  cases s₁ <;> cases s₂
  · refine ⟨(t₂.1 + a₂ * t₁.1, t₂.2 + b₂ * t₁.2), a₂ * a₁, b₂ * b₁, false, fun ⟨x, y⟩ => ?_⟩
    simp only [latticeSym, Bool.false_eq_true, ↓reduceIte, Units.val_mul, Prod.mk.injEq]
    constructor <;> ring
  · refine ⟨(t₂.1 + a₂ * t₁.2, t₂.2 + b₂ * t₁.1), a₂ * b₁, b₂ * a₁, true, fun ⟨x, y⟩ => ?_⟩
    simp only [latticeSym, Bool.false_eq_true, ↓reduceIte, Prod.swap_prod_mk, Units.val_mul, Prod.mk.injEq]
    constructor <;> ring
  · refine ⟨(t₂.1 + a₂ * t₁.1, t₂.2 + b₂ * t₁.2), a₂ * a₁, b₂ * b₁, true, fun ⟨x, y⟩ => ?_⟩
    simp only [latticeSym, Bool.false_eq_true, ↓reduceIte, Prod.swap_prod_mk, Units.val_mul, Prod.mk.injEq]
    constructor <;> ring
  · refine ⟨(t₂.1 + a₂ * t₁.2, t₂.2 + b₂ * t₁.1), a₂ * b₁, b₂ * a₁, false, fun ⟨x, y⟩ => ?_⟩
    simp only [latticeSym, Bool.false_eq_true, ↓reduceIte, Prod.swap_prod_mk, Units.val_mul, Prod.mk.injEq]
    constructor <;> ring

theorem pairingEquiv_symm {p q : Finset (Sym2 Box)} (h : PairingEquiv p q) : PairingEquiv q p := by
  rcases h with ⟨t, e₁, e₂, s, hfwd, hbwd⟩
  rcases latticeSym_inv t e₁ e₂ s with ⟨t', e₁', e₂', s', hinv⟩
  refine ⟨t', e₁', e₂', s', ?_, ?_⟩
  · intro a' b' hab'
    rcases hbwd a' b' hab' with ⟨a, b, ha, hb, hab⟩
    exact ⟨a, b, by rw [ha, hinv], by rw [hb, hinv], hab⟩
  · intro a b hab
    rcases hfwd a b hab with ⟨a', b', ha, hb, hab'⟩
    exact ⟨a', b', by rw [ha, hinv], by rw [hb, hinv], hab'⟩

theorem pairingEquiv_trans {p q r : Finset (Sym2 Box)}
    (h₁ : PairingEquiv p q) (h₂ : PairingEquiv q r) : PairingEquiv p r := by
  rcases h₁ with ⟨t₁, a₁, b₁, s₁, hf₁, hb₁⟩
  rcases h₂ with ⟨t₂, a₂, b₂, s₂, hf₂, hb₂⟩
  rcases latticeSym_comp t₁ a₁ b₁ s₁ t₂ a₂ b₂ s₂ with ⟨t, a, b, s, hcomp⟩
  refine ⟨t, a, b, s, ?_, ?_⟩
  · intro x y hxy
    rcases hf₁ x y hxy with ⟨x', y', hx', hy', hxy'⟩
    rcases hf₂ x' y' hxy' with ⟨x'', y'', hx'', hy'', hxy''⟩
    exact ⟨x'', y'', by rw [hx'', hx', hcomp], by rw [hy'', hy', hcomp], hxy''⟩
  · intro x'' y'' hxy''
    rcases hb₂ x'' y'' hxy'' with ⟨x', y', hx'', hy'', hxy'⟩
    rcases hb₁ x' y' hxy' with ⟨x, y, hx', hy', hxy⟩
    exact ⟨x, y, by rw [hx'', hx', hcomp], by rw [hy'', hy', hcomp], hxy⟩

theorem mem_fittingPairings_iff {W : Box → Option (Fin 3)} {p : Finset (Sym2 Box)} :
    p ∈ fittingPairings W ↔ PairingFits W p := by
  classical
  simp only [fittingPairings, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  intro hfit e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [Finset.mem_sym2_iff]
    intro c hc
    exact (hfit.1.2.2 c).mpr ⟨s(a, b), he, hc⟩

/-! ### Bridging `SpinTensor n` to `Op Box` via `embed` -/

/-- The Pauli tensor product `⨂_{i : Fin n} σ^{w i}` on `Op (Fin n)`. -/
def spinOp {n : ℕ} (w : Fin n → Fin 3) : Op (Fin n) :=
  fun x y => ∏ i : Fin n, pauli (w i) (x i) (y i)

/-- The Pauli word on `Box` supported on `range φ` with axes `w`. -/
noncomputable def wordOf {n : ℕ} (φ : Fin n → Box) (w : Fin n → Fin 3) : Box → Option (Fin 3) := by
  classical
  exact fun c => if h : ∃ i, φ i = c then some (w (Classical.choose h)) else none

theorem wordOf_apply_eq {n : ℕ} {φ : Fin n → Box} (hφ : Function.Injective φ)
    (w : Fin n → Fin 3) (i : Fin n) : wordOf φ w (φ i) = some (w i) := by
  classical
  unfold wordOf
  rw [dif_pos ⟨i, rfl⟩]
  congr 1
  exact congrArg w (hφ (Classical.choose_spec (show ∃ j, φ j = φ i from ⟨i, rfl⟩)))

theorem wordOf_apply_ne {n : ℕ} (φ : Fin n → Box) (w : Fin n → Fin 3) {c : Box}
    (hc : ∀ i, c ≠ φ i) : wordOf φ w c = none := by
  classical
  unfold wordOf
  rw [dif_neg]
  rintro ⟨i, hi⟩
  exact hc i hi.symm

theorem word_wordOf {n : ℕ} {φ : Fin n → Box} (hφ : Function.Injective φ) (w : Fin n → Fin 3) :
    word (wordOf φ w) = embed φ (spinOp w) := by
  classical
  ext x y
  unfold word embed spinOp
  by_cases hout : ∀ j : Box, (∀ i : Fin n, j ≠ φ i) → x j = y j
  · rw [if_pos hout]
    have hsplit : (∏ c : Box, (wordOf φ w c).elim (1 : Matrix Bool Bool ℂ) pauli (x c) (y c)) =
        ∏ c ∈ Finset.univ.image φ, (wordOf φ w c).elim (1 : Matrix Bool Bool ℂ) pauli (x c) (y c) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun c _ hc => ?_
      have hne : ∀ i : Fin n, c ≠ φ i := fun i hi =>
        hc (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
      rw [wordOf_apply_ne φ w hne]
      simp [Matrix.one_apply, hout c hne]
    rw [hsplit, Finset.prod_image (fun i _ j _ hij => hφ hij)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [wordOf_apply_eq hφ w i]
    rfl
  · rw [if_neg hout]
    push Not at hout
    rcases hout with ⟨c, hc, hxy⟩
    refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
    rw [wordOf_apply_ne φ w hc]
    simp [Matrix.one_apply, hxy]

/-- Linear embedding of `SpinTensor n` into `Op (Fin n)`. -/
def tensorToOp {n : ℕ} : SpinTensor n →ₗ[ℂ] Op (Fin n) where
  toFun v := ∑ w : Fin n → Fin 3, v w • spinOp w
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' z v := by simp [Finset.smul_sum, smul_smul]

/-- Linear embedding of `SpinTensor n` into `Op Box` along `φ : Fin n → Box`. -/
def embedTensor {n : ℕ} (φ : Fin n → Box) : SpinTensor n →ₗ[ℂ] Op Box where
  toFun v := embed φ (tensorToOp v)
  map_add' u v := by rw [map_add, embed_add]
  map_smul' z v := by rw [map_smul, embed_smul]; rfl

theorem embedTensor_basisVec {n : ℕ} {φ : Fin n → Box} (hφ : Function.Injective φ)
    (w : Fin n → Fin 3) : embedTensor φ (basisVec w) = word (wordOf φ w) := by
  rw [word_wordOf hφ w]
  change embed φ (∑ u : Fin n → Fin 3, basisVec w u • spinOp u) = embed φ (spinOp w)
  congr 1
  rw [Finset.sum_eq_single w]
  · simp [basisVec]
  · intro u _ hu; simp [basisVec, hu]
  · intro h; exact (h (Finset.mem_univ w)).elim

private theorem pauli_comm_genMat (c a : Fin 3) :
    (1 / 2 : ℂ) • (pauli c * pauli a - pauli a * pauli c) = ∑ b : Fin 3, genMat c b a • pauli b := by
  ext s t
  fin_cases c <;> fin_cases a <;> cases s <;> cases t <;>
    simp [pauli, genMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> norm_num

private theorem spin_comm_spinOp {n : ℕ} (c : Fin 3) (k : Fin n) (w : Fin n → Fin 3) :
    spin c k * spinOp w - spinOp w * spin c k =
      ∑ b : Fin 3, genMat c b (w k) • spinOp (Function.update w k b) := by
  classical
  -- Factor `spinOp w` as `siteOp k (pauli (w k))` times the remaining sites.
  let rest : Op (Fin n) := fun x y =>
    (if x k = y k then 1 else 0) * ∏ j ∈ Finset.univ.erase k, pauli (w j) (x j) (y j)
  have hspinOp_eq (a : Fin 3) :
      spinOp (Function.update w k a) = siteOp k (pauli a) * rest := by
    ext x y
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (Function.update x k (y k))]
    · have hrest : ∀ j : Fin n, j ≠ k → x j = Function.update x k (y k) j := fun j hj => by
        simp [hj]
      simp only [siteOp, if_pos hrest, Function.update_self, rest, if_pos rfl, one_mul, spinOp]
      have hmul_er := @Finset.mul_prod_erase (Fin n) ℂ _ _ (Finset.univ : Finset (Fin n))
        (fun j : Fin n => pauli (Function.update w k a j) (x j) (y j)) k (Finset.mem_univ k)
      rw [← hmul_er, Function.update_self]
      have hp : (∏ j ∈ Finset.univ.erase k, pauli (Function.update w k a j) (x j) (y j)) =
          ∏ j ∈ Finset.univ.erase k, pauli (w j) (x j) (y j) :=
        Finset.prod_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hp]
      simp only [ite_true, one_mul]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    · intro z _ hz
      by_cases h1 : ∀ j : Fin n, j ≠ k → x j = z j
      · have hzk : z k ≠ y k := by
          intro heq
          apply hz
          funext j
          by_cases hj : j = k
          · subst hj; simp [heq]
          · exact (h1 j hj).symm.trans (by simp [hj])
        simp [rest, hzk]
      · simp [siteOp, h1]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hcomm_rest (m : Matrix Bool Bool ℂ) : siteOp k m * rest = rest * siteOp k m := by
    ext x y
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (Function.update x k (y k))]
    · rw [Finset.sum_eq_single (Function.update y k (x k))]
      · have h1 : ∀ j : Fin n, j ≠ k → x j = Function.update x k (y k) j := fun j hj => by simp [hj]
        have h2 : ∀ j : Fin n, j ≠ k → Function.update y k (x k) j = y j := fun j hj => by simp [hj]
        simp only [siteOp, if_pos h1, if_pos h2, Function.update_self, rest, if_pos rfl, one_mul]
        have hprod : (∏ j ∈ Finset.univ.erase k, pauli (w j) (Function.update x k (y k) j) (y j)) =
            ∏ j ∈ Finset.univ.erase k, pauli (w j) (x j) (Function.update y k (x k) j) :=
          Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
        rw [hprod, mul_comm]
      · intro z _ hz
        by_cases h2 : ∀ j : Fin n, j ≠ k → z j = y j
        · have hzx : x k ≠ z k := by
            intro heq
            apply hz
            funext j
            by_cases hj : j = k
            · subst hj; simp [heq]
            · exact (h2 j hj).trans (by simp [hj])
          simp [rest, hzx]
        · simp [siteOp, h2]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hz
      by_cases h1 : ∀ j : Fin n, j ≠ k → x j = z j
      · have hzk : z k ≠ y k := by
          intro heq
          apply hz
          funext j
          by_cases hj : j = k
          · subst hj; simp [heq]
          · exact (h1 j hj).symm.trans (by simp [hj])
        simp [rest, hzk]
      · simp [siteOp, h1]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hw0 : spinOp w = siteOp k (pauli (w k)) * rest := by
    simpa [Function.update_eq_self] using hspinOp_eq (w k)
  calc spin c k * spinOp w - spinOp w * spin c k
      = (1 / 2 : ℂ) • (siteOp k (pauli c) * (siteOp k (pauli (w k)) * rest) -
          (siteOp k (pauli (w k)) * rest) * siteOp k (pauli c)) := by
        simp [spin, hw0, smul_sub, smul_mul_assoc, mul_smul_comm]
    _ = ((1 / 2 : ℂ) • siteOp k (pauli c * pauli (w k) - pauli (w k) * pauli c)) * rest := by
        rw [Matrix.mul_assoc (siteOp k (pauli (w k))), ← hcomm_rest (pauli c),
          ← Matrix.mul_assoc (siteOp k (pauli (w k))), ← Matrix.mul_assoc (siteOp k (pauli c)),
          siteOp_mul, siteOp_mul, ← sub_mul, smul_mul_assoc]
        congr 2
        ext x y
        by_cases h : ∀ j : Fin n, j ≠ k → x j = y j
        · simp only [Matrix.sub_apply, siteOp, if_pos h]
        · simp only [Matrix.sub_apply, siteOp, if_neg h, sub_zero]
    _ = (∑ b : Fin 3, genMat c b (w k) • siteOp k (pauli b)) * rest := by
        congr 1
        have hlin : (1 / 2 : ℂ) • siteOp k (pauli c * pauli (w k) - pauli (w k) * pauli c) =
            siteOp k ((1 / 2 : ℂ) • (pauli c * pauli (w k) - pauli (w k) * pauli c)) := by
          ext x y
          by_cases h : ∀ j : Fin n, j ≠ k → x j = y j
          · simp only [Matrix.smul_apply, siteOp, if_pos h]
          · simp only [Matrix.smul_apply, siteOp, if_neg h, smul_zero]
        rw [hlin, pauli_comm_genMat]
        ext x y
        by_cases h : ∀ j : Fin n, j ≠ k → x j = y j
        · simp [siteOp, h, Matrix.sum_apply]
        · simp [siteOp, h, Matrix.sum_apply]
    _ = ∑ b : Fin 3, genMat c b (w k) • spinOp (Function.update w k b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [smul_mul_assoc, hspinOp_eq b]

theorem totalSpin_comm_tensorToOp {n : ℕ} (c : Fin 3) (v : SpinTensor n) :
    totalSpin c * tensorToOp v - tensorToOp v * totalSpin c = tensorToOp (genL c v) := by
  have hbasis (w : Fin n → Fin 3) :
      totalSpin c * spinOp w - spinOp w * totalSpin c = tensorToOp (genL c (basisVec w)) := by
    calc totalSpin c * spinOp w - spinOp w * totalSpin c
        = ∑ k : Fin n, (spin c k * spinOp w - spinOp w * spin c k) := by
          simp only [totalSpin, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
      _ = ∑ k : Fin n, ∑ b : Fin 3, genMat c b (w k) • spinOp (Function.update w k b) :=
          Finset.sum_congr rfl fun k _ => spin_comm_spinOp c k w
      _ = ∑ u : Fin n → Fin 3, (genL c (basisVec w) u) • spinOp u := by
          simp only [genL, LinearMap.sum_apply, Finset.sum_apply, siteAct, LinearMap.coe_mk,
            AddHom.coe_mk, Finset.sum_smul]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hinner (u : Fin n → Fin 3) :
              (∑ a : Fin 3, genMat c (u k) a * basisVec w (Function.update u k a)) • spinOp u =
                if ∀ j, j ≠ k → u j = w j then genMat c (u k) (w k) • spinOp u else 0 := by
            by_cases hrest : ∀ j, j ≠ k → u j = w j
            · rw [if_pos hrest, Finset.sum_eq_single (w k)]
              · have hupd : Function.update u k (w k) = w := by
                  funext j
                  by_cases hj : j = k
                  · subst hj; simp
                  · simp [hj, hrest j hj]
                simp [basisVec, hupd]
              · intro a _ ha
                have hne : Function.update u k a ≠ w := fun h =>
                  ha (by simpa using congrFun h k)
                simp only [basisVec, if_neg hne, mul_zero]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · rw [if_neg hrest]
              have hzero : (∑ a : Fin 3, genMat c (u k) a * basisVec w (Function.update u k a)) = 0 := by
                refine Finset.sum_eq_zero fun a _ => ?_
                have hne : Function.update u k a ≠ w := by
                  intro h; apply hrest; intro j hj
                  simpa [hj] using congrFun h j
                simp only [basisVec, if_neg hne, mul_zero]
              rw [hzero, zero_smul]
          have hsum_inner : (∑ u : Fin n → Fin 3,
              ∑ a : Fin 3, (genMat c (u k) a * basisVec w (Function.update u k a)) • spinOp u) =
              ∑ u : Fin n → Fin 3, if ∀ j, j ≠ k → u j = w j then genMat c (u k) (w k) • spinOp u else 0 :=
            Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_smul]; exact hinner u
          rw [hsum_inner]
          symm
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun u _ => u k) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro u₁ hu₁ u₂ hu₂ heq
            have h1 := (Finset.mem_filter.mp hu₁).2
            have h2 := (Finset.mem_filter.mp hu₂).2
            funext j
            by_cases hj : j = k
            · subst hj; exact heq
            · exact (h1 j hj).trans (h2 j hj).symm
          · intro b _
            refine ⟨Function.update w k b, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro j hj; simp [hj]
          · intro u hu
            have h1 := (Finset.mem_filter.mp hu).2
            have heq : Function.update w k (u k) = u := by
              funext j
              by_cases hj : j = k
              · subst hj; simp
              · simp [hj, h1 j hj]
            rw [heq]
  have hv_sum : v = ∑ w : Fin n → Fin 3, v w • basisVec w := by
    funext u; simp [basisVec]
  calc totalSpin c * tensorToOp v - tensorToOp v * totalSpin c
      = ∑ w : Fin n → Fin 3, v w • (totalSpin c * spinOp w - spinOp w * totalSpin c) := by
        simp only [tensorToOp, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Finset.sum_mul,
          mul_smul_comm, smul_mul_assoc, Finset.sum_sub_distrib, smul_sub]
    _ = ∑ w : Fin n → Fin 3, v w • tensorToOp (genL c (basisVec w)) :=
        Finset.sum_congr rfl fun w _ => by rw [hbasis w]
    _ = tensorToOp (genL c v) := by
        conv_rhs => rw [hv_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun w _ => by rw [map_smul, map_smul]

theorem totalSpin_comm_embedTensor {n : ℕ} {φ : Fin n → Box} (hφ : Function.Injective φ)
    (c : Fin 3) (v : SpinTensor n) :
    totalSpin c * embedTensor φ v - embedTensor φ v * totalSpin c = embedTensor φ (genL c v) := by
  have heS : embed φ (totalSpin c : Op (Fin n)) = ∑ i : Fin n, spin c (φ i) := by
    rw [totalSpin, embed_sum]
    exact Finset.sum_congr rfl fun i _ => embed_spin hφ c i
  have hsum : (∑ j : Box, (spin c j * embedTensor φ v - embedTensor φ v * spin c j)) =
      ∑ i : Fin n, (spin c (φ i) * embedTensor φ v - embedTensor φ v * spin c (φ i)) := by
    calc (∑ j : Box, (spin c j * embedTensor φ v - embedTensor φ v * spin c j))
        = ∑ j ∈ Finset.univ.image φ, (spin c j * embedTensor φ v - embedTensor φ v * spin c j) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          have hnot : ∀ i : Fin n, φ i ≠ j := fun i hi =>
            hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
          exact sub_eq_zero.mpr (embed_commute_spin hφ (tensorToOp v) hnot c).symm
      _ = ∑ i : Fin n, (spin c (φ i) * embedTensor φ v - embedTensor φ v * spin c (φ i)) :=
          Finset.sum_image (fun i _ j _ hij => hφ hij)
  calc totalSpin c * embedTensor φ v - embedTensor φ v * totalSpin c
      = ∑ j : Box, (spin c j * embedTensor φ v - embedTensor φ v * spin c j) := by
        simp only [totalSpin, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    _ = ∑ i : Fin n, (spin c (φ i) * embedTensor φ v - embedTensor φ v * spin c (φ i)) := hsum
    _ = embed φ (totalSpin c : Op (Fin n)) * embed φ (tensorToOp v) -
          embed φ (tensorToOp v) * embed φ (totalSpin c : Op (Fin n)) := by
        rw [heS, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
        rfl
    _ = embed φ (totalSpin c * tensorToOp v - tensorToOp v * totalSpin c) := by
        rw [embed_mul hφ, embed_mul hφ, embed_sub]
    _ = embedTensor φ (genL c v) := by
        rw [totalSpin_comm_tensorToOp]; rfl

theorem embedTensor_mem_nullOps_of_commSpace {n : ℕ} {φ : Fin n → Box} (hφ : Function.Injective φ)
    {v : SpinTensor n} (hv : v ∈ commSpace n) : embedTensor φ v ∈ nullOps := by
  have hgen (c : Fin 3) (u : SpinTensor n) : embedTensor φ (genL c u) ∈ nullOps := by
    rw [← totalSpin_comm_embedTensor hφ c u]
    exact Submodule.subset_span (Or.inl (Or.inr ⟨c, embedTensor φ u, rfl⟩))
  rcases Submodule.mem_sup.mp hv with ⟨v₀₁, hv₀₁, v₂, ⟨u₂, rfl⟩, rfl⟩
  rw [map_add]
  refine Submodule.add_mem _ ?_ (hgen 2 u₂)
  rcases Submodule.mem_sup.mp hv₀₁ with ⟨v₀, ⟨u₀, rfl⟩, v₁, ⟨u₁, rfl⟩, rfl⟩
  rw [map_add]
  exact Submodule.add_mem _ (hgen 0 u₀) (hgen 1 u₁)

/-! ### Transpose of Pauli words and odd-word membership in `nullOps` -/

theorem pauli_transpose (a : Fin 3) : (pauli a)ᵀ = if a = 1 then -pauli a else pauli a := by
  fin_cases a <;> ext s t <;> cases s <;> cases t <;> simp [pauli]

theorem word_transpose (W : Box → Option (Fin 3)) :
    (word W)ᵀ = ((-1 : ℂ) ^ (Finset.univ.filter fun c : Box => W c = some 1).card) • word W := by
  ext x y
  simp only [Matrix.transpose_apply, word, Matrix.smul_apply, smul_eq_mul]
  have hfac (c : Box) :
      (W c).elim (1 : Matrix Bool Bool ℂ) pauli (y c) (x c) =
        (if W c = some 1 then (-1 : ℂ) else 1) * (W c).elim (1 : Matrix Bool Bool ℂ) pauli (x c) (y c) := by
    cases hW : W c with
    | none =>
      simp only [Option.elim_none, Matrix.one_apply]
      split_ifs <;> simp_all [eq_comm]
    | some a =>
      have ht := congrFun (congrFun (pauli_transpose a) (x c)) (y c)
      simp only [Matrix.transpose_apply] at ht
      simp only [Option.elim_some, ht]
      by_cases ha : a = 1
      · subst ha; simp
      · simp [ha]
  simp_rw [hfac, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c : Box => W c = some 1)]
  have h1 : (∏ c ∈ Finset.univ.filter (fun c : Box => W c = some 1),
      if W c = some 1 then (-1 : ℂ) else 1) =
      (-1 : ℂ) ^ (Finset.univ.filter fun c : Box => W c = some 1).card := by
    rw [Finset.prod_congr rfl fun c hc => if_pos (Finset.mem_filter.mp hc).2, Finset.prod_const]
  have h2 : (∏ c ∈ Finset.univ.filter (fun c : Box => ¬ W c = some 1),
      if W c = some 1 then (-1 : ℂ) else 1) = 1 :=
    Finset.prod_eq_one fun c hc => if_neg (Finset.mem_filter.mp hc).2
  rw [h1, h2, mul_one]

/-- Every Pauli word with an odd number of `σ^y` factors is antisymmetric and lies in `nullOps`. -/
theorem word_mem_nullOps_of_odd_y (W : Box → Option (Fin 3))
    (hodd : Odd (Finset.univ.filter fun c : Box => W c = some 1).card) :
    word W ∈ nullOps := by
  have htr : (word W)ᵀ = -word W := by
    rw [word_transpose, hodd.neg_one_pow, neg_one_smul]
  have heq : word W = (1 / 2 : ℂ) • (word W - (word W)ᵀ) := by
    rw [htr, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
    norm_num
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inl ⟨word W, rfl⟩)))

/-- No pairing fits a Pauli word with an odd number of `σ^y` factors. -/
theorem not_pairingFits_of_odd_y (W : Box → Option (Fin 3))
    (hodd : Odd (Finset.univ.filter fun c : Box => W c = some 1).card) (p : Finset (Sym2 Box)) :
    ¬ PairingFits W p := by
  intro ⟨⟨hnd, hdisj, hcov⟩, hval⟩
  -- Every site with `W c = some 1` is paired with another distinct site having `W c' = some 1`.
  let Y := Finset.univ.filter fun c : Box => W c = some 1
  let py := p.filter fun e => ∃ c ∈ Y, c ∈ e
  have hcard : Y.card = 2 * py.card := by
    have hbi : Y = py.biUnion Sym2.toFinset := by
      ext c
      simp only [Finset.mem_biUnion, py, Finset.mem_filter, Sym2.mem_toFinset]
      constructor
      · intro hc
        have hsupp : c ∈ wordSupport W := by
          simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          simp [wordSupport, hc]
        rcases (hcov c).mp hsupp with ⟨e, hep, hce⟩
        exact ⟨e, ⟨hep, ⟨c, hc, hce⟩⟩, hce⟩
      · rintro ⟨e, ⟨hep, ⟨d, hd, hde⟩⟩, hce⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab := hval a b hep
          simp only [Sym2.mem_iff] at hde hce
          simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
          rcases hde with rfl | rfl <;> rcases hce with rfl | rfl <;> simp_all
    rw [hbi, Finset.card_biUnion]
    · have h2 : ∀ e ∈ py, e.toFinset.card = 2 := by
        intro e he
        have hep : e ∈ p := (Finset.mem_filter.mp he).1
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd s(a, b) hep
          rw [Sym2.toFinset_mk_eq, Finset.card_pair hab]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro e₁ he₁ e₂ he₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      exact hdisj e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hne c
        (Sym2.mem_toFinset.mp hc₁) (Sym2.mem_toFinset.mp hc₂)
  dsimp only [Y] at hcard
  rcases hodd with ⟨m, hm⟩
  omega

/-- No pairing exists on a finite set of odd cardinality. -/
theorem not_isPairing_of_odd_card {S : Finset Box} (hodd : Odd S.card) (p : Finset (Sym2 Box)) :
    ¬ IsPairing S p := by
  intro ⟨hnd, hdisj, hcov⟩
  have hbi : S = p.biUnion Sym2.toFinset := by
    ext c
    simp only [Finset.mem_biUnion, Sym2.mem_toFinset]
    exact hcov c
  have hcard : S.card = 2 * p.card := by
    rw [hbi, Finset.card_biUnion]
    · have h2 : ∀ e ∈ p, e.toFinset.card = 2 := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd s(a, b) he
          rw [Sym2.toFinset_mk_eq, Finset.card_pair hab]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro e₁ he₁ e₂ he₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      exact hdisj e₁ he₁ e₂ he₂ hne c (Sym2.mem_toFinset.mp hc₁) (Sym2.mem_toFinset.mp hc₂)
  rcases hodd with ⟨m, hm⟩
  omega

/-- Every Pauli word supported on an odd number of sites lies in `nullOps`. -/
theorem word_mem_nullOps_of_odd_support (W : Box → Option (Fin 3))
    (hodd : Odd (wordSupport W).card) : word W ∈ nullOps := by
  classical
  rcases Nat.even_or_odd (Finset.univ.filter fun c : Box => W c = some 1).card with hev | hoddy
  · let n := (wordSupport W).card
    let e : Fin n ≃ wordSupport W := (Fintype.equivFinOfCardEq (by simp [n])).symm
    let φ : Fin n → Box := fun i => (e i).1
    have hφ : Function.Injective φ := Subtype.val_injective.comp e.injective
    let w : Fin n → Fin 3 := fun i => (W (φ i)).get (Option.isSome_iff_ne_none.mpr (Finset.mem_filter.mp (e i).2).2)
    have hW_eq : W = wordOf φ w := by
      funext c
      by_cases hc : c ∈ wordSupport W
      · let i := e.symm ⟨c, hc⟩
        have hφi : φ i = c := congrArg Subtype.val (e.apply_symm_apply ⟨c, hc⟩)
        rw [← hφi, wordOf_apply_eq hφ w i]
        simp [w]
      · have hnone : W c = none := by
          simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hc
          exact hc
        have hnot : ∀ i : Fin n, c ≠ φ i := fun i hi => hc (hi ▸ (e i).2)
        rw [wordOf_apply_ne φ w hnot, hnone]
    have hy_card : (Finset.univ.filter fun i : Fin n => w i = 1).card =
        (Finset.univ.filter fun c : Box => W c = some 1).card := by
      refine Finset.card_bij (fun i _ => φ i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [hW_eq, wordOf_apply_eq hφ w i, hi]
      · intro i _ j _ hij; exact hφ hij
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        have hcs : c ∈ wordSupport W := by simp [wordSupport, hc]
        refine ⟨e.symm ⟨c, hcs⟩, ?_, congrArg Subtype.val (e.apply_symm_apply ⟨c, hcs⟩)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hφi : φ (e.symm ⟨c, hcs⟩) = c := congrArg Subtype.val (e.apply_symm_apply ⟨c, hcs⟩)
        have h1 : some (w (e.symm ⟨c, hcs⟩)) = some 1 := by
          rw [← wordOf_apply_eq hφ w, ← hW_eq, hφi, hc]
        exact Option.some.inj h1
    have hcomm : basisVec w ∈ commSpace n :=
      basisVec_mem_commSpace_of_odd_even_y hodd w (hy_card.symm ▸ hev)
    rw [hW_eq, ← embedTensor_basisVec hφ w]
    exact embedTensor_mem_nullOps_of_commSpace hφ hcomm
  · exact word_mem_nullOps_of_odd_y W hoddy

/-! ### Equivalence between `FPFInv n` and `IsPairing (image φ)`, and equivariance of `phiOp` -/

/-- Convert a fixed-point-free involution on `Fin n` to a pairing on `Box` via `φ`. -/
def toBoxPairing {n : ℕ} (φ : Fin n → Box) (q : FPFInv n) : Finset (Sym2 Box) :=
  Finset.univ.image fun i : Fin n => s(φ i, φ (q.1 i))

theorem toBoxPairing_isPairing {n : ℕ} {φ : Fin n → Box} (hφ : Function.Injective φ) (q : FPFInv n) :
    IsPairing (Finset.univ.image φ) (toBoxPairing φ q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    rw [Sym2.mk_isDiag_iff]
    exact fun h => q.2.2 i (hφ h.symm)
  · intro e₁ he₁ e₂ he₂ hne c hc₁ hc₂
    rcases Finset.mem_image.mp he₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨j, _, rfl⟩
    simp only [Sym2.mem_iff] at hc₁ hc₂
    apply hne
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with h | h
    · have hij := hφ h.symm; subst hij; rfl
    · have hij := hφ h.symm; subst hij; rw [q.2.1 j, Sym2.eq_swap]
    · have hij := hφ h.symm; rw [hij, q.2.1 i, Sym2.eq_swap]
    · have hij := hφ h.symm; have hq := congrArg q.1 hij; rw [q.2.1 i, q.2.1 j] at hq; subst hq; rfl
  · intro c
    constructor
    · intro hc
      rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
      exact ⟨s(φ i, φ (q.1 i)), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, Sym2.mem_mk_left _ _⟩
    · rintro ⟨e, he, hce⟩
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      rcases Sym2.mem_iff.mp hce with rfl | rfl
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      · exact Finset.mem_image.mpr ⟨q.1 i, Finset.mem_univ _, rfl⟩

theorem toBoxPairing_injective {n : ℕ} {φ : Fin n → Box} (hφ : Function.Injective φ) :
    Function.Injective (toBoxPairing φ) := by
  intro q₁ q₂ h
  apply Subtype.ext
  funext i
  have hmem : s(φ i, φ (q₁.1 i)) ∈ toBoxPairing φ q₂ := by
    rw [← h]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  rcases Sym2.eq_iff.mp hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hij := hφ h1; subst hij; exact (hφ h2).symm
  · have hij := hφ h2; have hji := hφ h1
    have hq := congrArg q₂.1 hij
    rw [q₂.2.1 j] at hq
    rw [← hji, hq]

theorem toBoxPairing_surjective {n : ℕ} {φ : Fin n → Box} (hφ : Function.Injective φ)
    {p : Finset (Sym2 Box)} (hp : IsPairing (Finset.univ.image φ) p) :
    ∃ q : FPFInv n, toBoxPairing φ q = p := by
  classical
  have hex : ∀ i : Fin n, ∃ j : Fin n, j ≠ i ∧ s(φ i, φ j) ∈ p := by
    intro i
    rcases (hp.2.2 (φ i)).mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) with ⟨e, hep, hmem⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hp.1 s(a, b) hep
      rcases Sym2.mem_iff.mp hmem with hia | hib
      · rcases Finset.mem_image.mp ((hp.2.2 b).mpr ⟨s(a, b), hep, Sym2.mem_mk_right _ _⟩) with ⟨j, _, hjb⟩
        exact ⟨j, fun hji => hab (by rw [← hia, ← hjb, hji]), by rw [hia, hjb]; exact hep⟩
      · rcases Finset.mem_image.mp ((hp.2.2 a).mpr ⟨s(a, b), hep, Sym2.mem_mk_left _ _⟩) with ⟨j, _, hja⟩
        exact ⟨j, fun hji => hab (by rw [← hja, ← hib, hji]), by rw [Sym2.eq_swap, hja, hib]; exact hep⟩
  choose f hf_ne hf_mem using hex
  have hinv : ∀ i : Fin n, f (f i) = i := by
    intro i
    have h1 : s(φ (f i), φ (f (f i))) ∈ p := hf_mem (f i)
    have h2 : s(φ i, φ (f i)) ∈ p := hf_mem i
    by_contra hne
    have he_ne : s(φ (f i), φ (f (f i))) ≠ s(φ i, φ (f i)) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact hf_ne i (hφ ha)
      · exact hne (hφ hb)
    exact hp.2.1 _ h1 _ h2 he_ne (φ (f i)) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
  refine ⟨⟨f, hinv, hf_ne⟩, ?_⟩
  ext e
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact hf_mem i
  · intro he
    induction e using Sym2.ind with
    | _ a b =>
      rcases Finset.mem_image.mp ((hp.2.2 a).mpr ⟨s(a, b), he, Sym2.mem_mk_left _ _⟩) with ⟨i, _, rfl⟩
      have h2 := hf_mem i
      have heq : s(φ i, b) = s(φ i, φ (f i)) := by
        by_contra hne
        exact hp.2.1 _ he _ h2 hne (φ i) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      rw [heq]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

theorem toBoxPairing_comp_perm {n : ℕ} (φ : Fin n → Box) (σ : Equiv.Perm (Fin n)) (q : FPFInv n) :
    toBoxPairing (φ ∘ σ) (conjFPFInv σ.symm q) = toBoxPairing φ q := by
  ext e
  simp only [toBoxPairing, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
    conjFPFInv, Equiv.symm_symm, Equiv.apply_symm_apply]
  exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩

theorem embedTensor_comp_perm {n : ℕ} (φ : Fin n → Box) (σ : Equiv.Perm (Fin n)) (v : SpinTensor n) :
    embedTensor (φ ∘ σ) v = embedTensor φ (permTensor σ v) := by
  ext x y
  simp only [embedTensor, tensorToOp, LinearMap.coe_mk, AddHom.coe_mk, embed, Function.comp_apply]
  have hout : (∀ j : Box, (∀ i : Fin n, j ≠ φ (σ i)) → x j = y j) ↔
      (∀ j : Box, (∀ i : Fin n, j ≠ φ i) → x j = y j) :=
    ⟨fun h j hj => h j fun i => hj (σ i), fun h j hj => h j fun i => by simpa using hj (σ.symm i)⟩
  by_cases h : ∀ j : Box, (∀ i : Fin n, j ≠ φ i) → x j = y j
  · rw [if_pos (hout.mpr h), if_pos h]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, permTensor, spinOp]
    let e : (Fin n → Fin 3) ≃ (Fin n → Fin 3) :=
      { toFun := fun w => w ∘ σ
        invFun := fun w => w ∘ σ.symm
        left_inv := fun w => by funext i; simp
        right_inv := fun w => by funext i; simp }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [e, Equiv.coe_fn_mk, Function.comp_apply]
    congr 1
    exact Fintype.prod_equiv σ
      (fun i : Fin n => pauli (w (σ i)) (x (φ (σ i))) (y (φ (σ i))))
      (fun i : Fin n => pauli (w i) (x (φ i)) (y (φ i))) (fun _ => rfl)
  · rw [if_neg (fun h' => h (hout.mp h')), if_neg h]

/-- The sites covered by a pairing `p`. -/
def pairingSites (p : Finset (Sym2 Box)) : Finset Box := p.biUnion Sym2.toFinset

theorem pairingSites_eq_of_isPairing {S : Finset Box} {p : Finset (Sym2 Box)} (hp : IsPairing S p) :
    pairingSites p = S := by
  ext c
  simp only [pairingSites, Finset.mem_biUnion, Sym2.mem_toFinset]
  exact (hp.2.2 c).symm

/-- Canonical box operator `Φ(p)` associated to a pairing `p` (zero if `p` is not a valid pairing). -/
noncomputable def phiOp (p : Finset (Sym2 Box)) : Op Box := by
  classical
  let S := pairingSites p
  exact if hp : IsPairing S p then
    let n := S.card
    let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (by simp [n])).symm
    let φ : Fin n → Box := fun i => (e i).1
    have hφ : Function.Injective φ := Subtype.val_injective.comp e.injective
    have himg : Finset.univ.image φ = S := by
      ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and, φ]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hc => ⟨e.symm ⟨c, hc⟩, congrArg Subtype.val (e.apply_symm_apply ⟨c, hc⟩)⟩⟩
    let q : FPFInv n := Classical.choose (toBoxPairing_surjective hφ (himg.symm ▸ hp))
    embedTensor φ (phiVec q)
  else 0

private theorem embedTensor_phiVec_eq_of_toBoxPairing_eq {n m : ℕ}
    {φ₁ : Fin n → Box} (hφ₁ : Function.Injective φ₁) (q₁ : FPFInv n)
    {φ₂ : Fin m → Box} (hφ₂ : Function.Injective φ₂) (q₂ : FPFInv m)
    (heq : toBoxPairing φ₁ q₁ = toBoxPairing φ₂ q₂) :
    embedTensor φ₁ (phiVec q₁) = embedTensor φ₂ (phiVec q₂) := by
  classical
  have hS1 : pairingSites (toBoxPairing φ₁ q₁) = Finset.univ.image φ₁ :=
    pairingSites_eq_of_isPairing (toBoxPairing_isPairing hφ₁ q₁)
  have hS2 : pairingSites (toBoxPairing φ₂ q₂) = Finset.univ.image φ₂ :=
    pairingSites_eq_of_isPairing (toBoxPairing_isPairing hφ₂ q₂)
  have himg : Finset.univ.image φ₁ = Finset.univ.image φ₂ := by rw [← hS1, heq, hS2]
  have hnm : n = m := by
    have hc := congrArg Finset.card himg
    rw [Finset.card_image_of_injective _ hφ₁, Finset.card_image_of_injective _ hφ₂,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
    exact hc
  subst hnm
  have hex (i : Fin n) : ∃ j : Fin n, φ₂ j = φ₁ i := by
    have hmem : φ₁ i ∈ Finset.univ.image φ₂ := by rw [← himg]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  choose σfun hσfun using hex
  have hσ_inj : Function.Injective σfun := fun i j hij =>
    hφ₁ (by rw [← hσfun i, ← hσfun j, hij])
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
  have hφ_eq : φ₁ = φ₂ ∘ σ := funext fun i => (hσfun i).symm
  have hq_eq : q₁ = conjFPFInv σ.symm q₂ := by
    apply toBoxPairing_injective hφ₁
    rw [hφ_eq, toBoxPairing_comp_perm, ← heq, ← hφ_eq]
  have hconj : conjFPFInv σ (conjFPFInv σ.symm q₂) = q₂ :=
    Subtype.ext (funext fun i => by simp [conjFPFInv])
  rw [hφ_eq, hq_eq, embedTensor_comp_perm, permTensor_phiVec, hconj]

/-- `phiOp p` agrees with `embedTensor φ (phiVec q)` for *any* injective `φ : Fin n → Box` and
`q : FPFInv n` representing `p`. -/
theorem phiOp_eq_embedTensor {n : ℕ} {φ : Fin n → Box} (hφ : Function.Injective φ) (q : FPFInv n) :
    phiOp (toBoxPairing φ q) = embedTensor φ (phiVec q) := by
  classical
  let p := toBoxPairing φ q
  have hp : IsPairing (Finset.univ.image φ) p := toBoxPairing_isPairing hφ q
  have hS : pairingSites p = Finset.univ.image φ := pairingSites_eq_of_isPairing hp
  have hpS : IsPairing (pairingSites p) p := hS.symm ▸ hp
  unfold phiOp
  rw [dif_pos hpS]
  set n₀ := (pairingSites p).card
  set e₀ : Fin n₀ ≃ pairingSites p := (Fintype.equivFinOfCardEq (by simp [n₀])).symm
  set φ₀ : Fin n₀ → Box := fun i => (e₀ i).1
  have hφ₀ : Function.Injective φ₀ := Subtype.val_injective.comp e₀.injective
  have himg₀ : Finset.univ.image φ₀ = pairingSites p := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, φ₀]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e₀ i).2,
      fun hc => ⟨e₀.symm ⟨c, hc⟩, congrArg Subtype.val (e₀.apply_symm_apply ⟨c, hc⟩)⟩⟩
  set q₀ : FPFInv n₀ := Classical.choose (toBoxPairing_surjective hφ₀ (himg₀.symm ▸ hpS))
  have hq₀ : toBoxPairing φ₀ q₀ = p := Classical.choose_spec (toBoxPairing_surjective hφ₀ (himg₀.symm ▸ hpS))
  exact embedTensor_phiVec_eq_of_toBoxPairing_eq hφ₀ q₀ hφ q hq₀

/-- Step 4: If a lattice symmetry carries pairing `p` to pairing `p'`, then `phiOp p - phiOp p' ∈ nullOps`. -/
theorem phiOp_sub_mem_nullOps_of_pairingEquiv {S S' : Finset Box} {p p' : Finset (Sym2 Box)}
    (hp : IsPairing S p) (hp' : IsPairing S' p') (heq : PairingEquiv p p') :
    phiOp p - phiOp p' ∈ nullOps := by
  classical
  rcases heq with ⟨t, e₁, e₂, s, hfwd, hbwd⟩
  let n := S.card
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (by simp [n])).symm
  let φ : Fin n → Box := fun i => (e i).1
  have hφ : Function.Injective φ := Subtype.val_injective.comp e.injective
  have himg : Finset.univ.image φ = S := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, φ]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2,
      fun hc => ⟨e.symm ⟨c, hc⟩, congrArg Subtype.val (e.apply_symm_apply ⟨c, hc⟩)⟩⟩
  rcases toBoxPairing_surjective hφ (himg.symm ▸ hp) with ⟨q, hq⟩
  -- For each `i : Fin n`, `s(φ i, φ (q i)) ∈ p`, so `latticeSym` maps `φ i` to a site `ψ i ∈ Box`.
  have hsite (i : Fin n) : ∃ c' : Box, c'.1 = latticeSym t e₁ e₂ s (φ i).1 := by
    have hmem : s(φ i, φ (q.1 i)) ∈ p := by
      rw [← hq]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rcases hfwd (φ i) (φ (q.1 i)) hmem with ⟨a', _, ha', _, _⟩
    exact ⟨a', ha'⟩
  choose ψ hψ using hsite
  have hψ_inj : Function.Injective ψ := by
    intro i j hij
    apply hφ
    apply Subtype.ext
    apply latticeSym_injective t e₁ e₂ s
    rw [← hψ i, ← hψ j, hij]
  have hq' : toBoxPairing ψ q = p' := by
    ext edge
    constructor
    · intro hedge
      rcases Finset.mem_image.mp hedge with ⟨i, _, rfl⟩
      have hmem : s(φ i, φ (q.1 i)) ∈ p := by
        rw [← hq]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      rcases hfwd (φ i) (φ (q.1 i)) hmem with ⟨a', b', ha', hb', hab'⟩
      have ha_eq : a' = ψ i := Subtype.ext (ha'.trans (hψ i).symm)
      have hb_eq : b' = ψ (q.1 i) := Subtype.ext (hb'.trans (hψ (q.1 i)).symm)
      rwa [← ha_eq, ← hb_eq]
    · intro hedge
      induction edge using Sym2.ind with
      | _ a' b' =>
        rcases hbwd a' b' hedge with ⟨a, b, ha', hb', hab⟩
        rw [← hq] at hab
        rcases Finset.mem_image.mp hab with ⟨i, _, hi⟩
        rcases Sym2.eq_iff.mp hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have ha_eq : a' = ψ i := Subtype.ext (ha'.trans (by rw [← ha, hψ i]))
          have hb_eq : b' = ψ (q.1 i) := Subtype.ext (hb'.trans (by rw [← hb, hψ (q.1 i)]))
          rw [ha_eq, hb_eq]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        · have hb_eq : b' = ψ i := Subtype.ext (hb'.trans (by rw [← ha, hψ i]))
          have ha_eq : a' = ψ (q.1 i) := Subtype.ext (ha'.trans (by rw [← hb, hψ (q.1 i)]))
          rw [ha_eq, hb_eq, Sym2.eq_swap]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rw [← hq, ← hq', phiOp_eq_embedTensor hφ q, phiOp_eq_embedTensor hψ_inj q]
  exact Submodule.subset_span (Or.inr ⟨n, tensorToOp (phiVec q), φ, ψ, t, e₁, e₂, s, hφ, hψ, rfl⟩)

/-- For any Pauli word `W` with at most six sites, `word W - ∑_{p fits W} phiOp p ∈ nullOps`. -/
theorem word_sub_sum_phiOp_mem_nullOps (W : Box → Option (Fin 3))
    (hcard : (wordSupport W).card ≤ 6) :
    word W - ∑ p ∈ fittingPairings W, phiOp p ∈ nullOps := by
  classical
  rcases Nat.even_or_odd (wordSupport W).card with hev | hodd
  · rcases hev with ⟨m, hm⟩
    have hn : (wordSupport W).card = 0 ∨ (wordSupport W).card = 2 ∨
        (wordSupport W).card = 4 ∨ (wordSupport W).card = 6 := by omega
    let n := (wordSupport W).card
    let e : Fin n ≃ wordSupport W := (Fintype.equivFinOfCardEq (by simp [n])).symm
    let φ : Fin n → Box := fun i => (e i).1
    have hφ : Function.Injective φ := Subtype.val_injective.comp e.injective
    have himg : Finset.univ.image φ = wordSupport W := by
      ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and, φ]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2,
        fun hc => ⟨e.symm ⟨c, hc⟩, congrArg Subtype.val (e.apply_symm_apply ⟨c, hc⟩)⟩⟩
    let w : Fin n → Fin 3 := fun i =>
      (W (φ i)).get (Option.isSome_iff_ne_none.mpr (Finset.mem_filter.mp (e i).2).2)
    have hW_eq : W = wordOf φ w := by
      funext c
      by_cases hc : c ∈ wordSupport W
      · let i := e.symm ⟨c, hc⟩
        have hφi : φ i = c := congrArg Subtype.val (e.apply_symm_apply ⟨c, hc⟩)
        rw [← hφi, wordOf_apply_eq hφ w i]
        simp [w]
      · have hnone : W c = none := by
          simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hc
          exact hc
        have hnot : ∀ i : Fin n, c ≠ φ i := fun i hi => hc (hi ▸ (e i).2)
        rw [wordOf_apply_ne φ w hnot, hnone]
    have hfit_iff (q : FPFInv n) :
        PairingFits W (toBoxPairing φ q) ↔ ∀ i : Fin n, w (q.1 i) = w i := by
      constructor
      · intro hfit i
        have hmem : s(φ i, φ (q.1 i)) ∈ toBoxPairing φ q :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        have heq := hfit.2 (φ i) (φ (q.1 i)) hmem
        rw [hW_eq, wordOf_apply_eq hφ w i, wordOf_apply_eq hφ w (q.1 i)] at heq
        exact (Option.some.inj heq).symm
      · intro hw
        refine ⟨himg ▸ toBoxPairing_isPairing hφ q, fun a b hab => ?_⟩
        rcases Finset.mem_image.mp hab with ⟨i, _, hi⟩
        rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hW_eq, wordOf_apply_eq hφ w i, wordOf_apply_eq hφ w (q.1 i), hw i]
        · rw [hW_eq, wordOf_apply_eq hφ w i, wordOf_apply_eq hφ w (q.1 i), hw i]
    have hsum_eq : (∑ p ∈ fittingPairings W, phiOp p) =
        embedTensor φ (∑ q ∈ Finset.univ.filter (fun q : FPFInv n => ∀ i, w (q.1 i) = w i), phiVec q) := by
      rw [map_sum]
      symm
      refine Finset.sum_bij (fun q _ => toBoxPairing φ q) ?_ ?_ ?_ ?_
      · intro q hq
        rw [mem_fittingPairings_iff, hfit_iff]
        exact (Finset.mem_filter.mp hq).2
      · intro q₁ _ q₂ _ h; exact toBoxPairing_injective hφ h
      · intro p hp
        rw [mem_fittingPairings_iff] at hp
        rcases toBoxPairing_surjective hφ (himg.symm ▸ hp.1) with ⟨q, rfl⟩
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, (hfit_iff q).mp hp⟩, rfl⟩
      · intro q _
        exact (phiOp_eq_embedTensor hφ q).symm
    have hmem := embedTensor_mem_nullOps_of_commSpace hφ (basisVec_sub_sum_phiVec_mem_commSpace hn w)
    rw [map_sub, embedTensor_basisVec hφ w, ← hW_eq, ← hsum_eq] at hmem
    exact hmem
  · have hempty : fittingPairings W = ∅ := by
      ext p
      simp only [mem_fittingPairings_iff, Finset.notMem_empty, iff_false]
      exact fun h => not_isPairing_of_odd_card hodd p h.1
    rw [hempty, Finset.sum_empty, sub_zero]
    exact word_mem_nullOps_of_odd_support W hodd

/-! ### Main Part 3 Theorem: zero normal form implies membership in `nullOps` -/

private theorem pairingEquiv_setoid : Equivalence PairingEquiv :=
  ⟨pairingEquiv_refl, fun h => pairingEquiv_symm h, fun h₁ h₂ => pairingEquiv_trans h₁ h₂⟩

/-- **Main Lemma (Part 3 of `COMPUTER_CHECKS.md`)**: Let `A = ∑ W, c W • word W` be any complex
linear combination of Pauli words on `Box`, each supported on at most six sites. If the normal form
of `A` vanishes on every pairing class, then `A ∈ nullOps`. -/
theorem mem_nullOps_of_pauliNormalForm_eq_zero (c : (Box → Option (Fin 3)) →₀ ℂ)
    (hdeg : ∀ W ∈ c.support, (wordSupport W).card ≤ 6)
    (hzero : ∀ p₀ : Finset (Sym2 Box), pauliNormalForm c p₀ = 0) :
    c.sum (fun W z => z • word W) ∈ nullOps := by
  classical
  -- Step 1: reduce `A` modulo `nullOps` to `∑ W ∈ c.support, ∑ p ∈ fittingPairings W, c W • phiOp p`.
  have hstep1 : c.sum (fun W z => z • word W) -
      ∑ W ∈ c.support, ∑ p ∈ fittingPairings W, c W • phiOp p ∈ nullOps := by
    unfold Finsupp.sum
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun W hW => ?_
    rw [← Finset.smul_sum, ← smul_sub]
    exact Submodule.smul_mem _ _ (word_sub_sum_phiOp_mem_nullOps W (hdeg W hW))
  -- Step 2: group all `(W, p)` pairs by `Quot.mk PairingEquiv p`.
  let Ω : Finset ((Box → Option (Fin 3)) × Finset (Sym2 Box)) :=
    c.support.biUnion fun W => (fittingPairings W).map ⟨fun p => (W, p), fun _ _ h => (Prod.mk.inj h).2⟩
  have hΩ_sum : (∑ W ∈ c.support, ∑ p ∈ fittingPairings W, c W • phiOp p) =
      ∑ x ∈ Ω, c x.1 • phiOp x.2 := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun W _ => ?_
      rw [Finset.sum_map]
      rfl
    · intro W₁ _ W₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨p₁, _, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨p₂, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  letI : Setoid (Finset (Sym2 Box)) := ⟨PairingEquiv, pairingEquiv_setoid⟩
  let cls (x : (Box → Option (Fin 3)) × Finset (Sym2 Box)) : Quotient (inferInstance : Setoid (Finset (Sym2 Box))) :=
    Quotient.mk' x.2
  have hstep2 : (∑ x ∈ Ω, c x.1 • phiOp x.2) ∈ nullOps := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Ω) (t := Ω.image cls) (g := cls)
      (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)]
    refine Submodule.sum_mem _ fun q hq => ?_
    -- Pick a representative `(W₀, p₀)` of this class `q` in `Ω` (so `p₀` is a valid pairing!).
    rcases Finset.mem_image.mp hq with ⟨x₀, hx₀, rfl⟩
    let p₀ := x₀.2
    have hp₀ : PairingFits x₀.1 p₀ := by
      rcases Finset.mem_biUnion.mp hx₀ with ⟨W, _, hW⟩
      rcases Finset.mem_map.mp hW with ⟨p, hp, hxp⟩
      have : p = p₀ := (Prod.mk.inj hxp).2
      have hW' : W = x₀.1 := (Prod.mk.inj hxp).1
      rw [← hW', ← this]
      exact mem_fittingPairings_iff.mp hp
    -- Every `x` in the fiber has `PairingEquiv x.2 p₀`, so `phiOp x.2 - phiOp p₀ ∈ nullOps`.
    have hfiber_diff : (∑ x ∈ Ω.filter (fun x => cls x = cls x₀), c x.1 • phiOp x.2) -
        (∑ x ∈ Ω.filter (fun x => cls x = cls x₀), c x.1) • phiOp p₀ ∈ nullOps := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun x hx => ?_
      rw [← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      have hxΩ : x ∈ Ω := (Finset.mem_filter.mp hx).1
      have heq : PairingEquiv x.2 p₀ := Quotient.exact (Finset.mem_filter.mp hx).2
      have hxfit : PairingFits x.1 x.2 := by
        rcases Finset.mem_biUnion.mp hxΩ with ⟨W, _, hW⟩
        rcases Finset.mem_map.mp hW with ⟨p, hp, hxp⟩
        have hp' : p = x.2 := (Prod.mk.inj hxp).2
        have hW' : W = x.1 := (Prod.mk.inj hxp).1
        rw [← hW', ← hp']
        exact mem_fittingPairings_iff.mp hp
      exact phiOp_sub_mem_nullOps_of_pairingEquiv hxfit.1 hp₀.1 heq
    -- The scalar coefficient sum equals `pauliNormalForm c p₀ = 0`!
    have hcoeff : (∑ x ∈ Ω.filter (fun x => cls x = cls x₀), c x.1) = pauliNormalForm c p₀ := by
      unfold pauliNormalForm Finsupp.sum
      have hΩf : Ω.filter (fun x => cls x = cls x₀) =
          c.support.biUnion fun W =>
            ((fittingPairings W).filter fun p => PairingEquiv p p₀).map
              ⟨fun p => (W, p), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨W, p⟩
        simp only [Ω, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨W', hW', p', hp', hWp⟩, hcls⟩
          cases hWp
          exact ⟨W, hW', p, ⟨hp', Quotient.exact hcls⟩, rfl⟩
        · rintro ⟨W', hW', p', ⟨hp', heq⟩, hWp⟩
          cases hWp
          exact ⟨⟨W, hW', p, hp', rfl⟩, Quotient.sound heq⟩
      rw [hΩf, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun W _ => ?_
        rw [Finset.sum_map]
        trans ∑ _p ∈ (fittingPairings W).filter (fun p => PairingEquiv p p₀), c W
        · rfl
        · simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
      · intro W₁ _ W₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_map.mp hx₁ with ⟨p₁, _, rfl⟩
        rcases Finset.mem_map.mp hx₂ with ⟨p₂, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
    rw [hcoeff, hzero p₀, zero_smul, sub_zero] at hfiber_diff
    exact hfiber_diff
  have hcomb := Submodule.add_mem nullOps hstep1 (hΩ_sum.symm ▸ hstep2)
  simpa using hcomb

/-! ### "What the program leaves out" (Part 3, items 1–3 of `COMPUTER_CHECKS.md`) and unrestricted omitted words (`IsOmittedWord` is in `Defs.lean`) -/

theorem isOmittedWord_of_odd_y (W : Box → Option (Fin 3))
    (hodd : Odd (Finset.univ.filter fun c : Box => W c = some 1).card) :
    IsOmittedWord W :=
  ⟨1, hodd⟩

theorem isOmittedWord_of_odd_support (W : Box → Option (Fin 3))
    (hodd : Odd (wordSupport W).card) :
    IsOmittedWord W := by
  let s0 := Finset.univ.filter fun c : Box => W c = some 0
  let s1 := Finset.univ.filter fun c : Box => W c = some 1
  let s2 := Finset.univ.filter fun c : Box => W c = some 2
  have h01 : Disjoint s0 s1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by simp [h0] at h1
  have h12 : Disjoint s1 s2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
  have h02 : Disjoint s0 s2 := Finset.disjoint_filter.mpr fun _ _ h0 h2 => by simp [h0] at h2
  have hunion : wordSupport W = s0 ∪ s1 ∪ s2 := by
    ext c
    simp only [wordSupport, s0, s1, s2, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    cases hW : W c with
    | none => simp
    | some a => fin_cases a <;> simp
  have hcard : (wordSupport W).card = s0.card + s1.card + s2.card := by
    rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
      Finset.card_union_of_disjoint h01]
  rcases Nat.even_or_odd s0.card with h0 | h0
  · rcases Nat.even_or_odd s1.card with h1 | h1
    · rcases Nat.even_or_odd s2.card with h2 | h2
      · exfalso
        rcases h0 with ⟨a, ha⟩; rcases h1 with ⟨b, hb⟩; rcases h2 with ⟨c, hc⟩
        rcases hodd with ⟨m, hm⟩; omega
      · exact ⟨2, h2⟩
    · exact ⟨1, h1⟩
  · exact ⟨0, h0⟩

theorem not_pairingFits_of_odd_axis (W : Box → Option (Fin 3)) (a : Fin 3)
    (hodd : Odd (Finset.univ.filter fun c : Box => W c = some a).card)
    (p : Finset (Sym2 Box)) : ¬ PairingFits W p := by
  intro ⟨⟨hnd, hdisj, hcov⟩, hval⟩
  let A : Finset Box := Finset.univ.filter fun c : Box => W c = some a
  let pa : Finset (Sym2 Box) := p.filter fun e => ∃ c ∈ A, c ∈ e
  have hcard : A.card = 2 * pa.card := by
    have hbi : A = pa.biUnion Sym2.toFinset := by
      ext c
      simp only [Finset.mem_biUnion, Sym2.mem_toFinset, pa, Finset.mem_filter]
      constructor
      · intro hc
        have hcs : c ∈ wordSupport W := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          simp [wordSupport, hc]
        rcases (hcov c).mp hcs with ⟨e, hep, hce⟩
        exact ⟨e, ⟨hep, c, hc, hce⟩, hce⟩
      · rintro ⟨e, ⟨hep, d, hd, hde⟩, hce⟩
        induction e using Sym2.ind with
        | _ u v =>
          have huv := hval u v hep
          simp only [Sym2.mem_iff] at hde hce
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
          rcases hde with rfl | rfl <;> rcases hce with rfl | rfl <;> simp_all
    rw [hbi, Finset.card_biUnion]
    · have h2 : ∀ e ∈ pa, e.toFinset.card = 2 := by
        intro e he
        have hep : e ∈ p := (Finset.mem_filter.mp he).1
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd s(u, v) hep
          rw [Sym2.toFinset_mk_eq, Finset.card_pair huv]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro e₁ he₁ e₂ he₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      exact hdisj e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hne c
        (Sym2.mem_toFinset.mp hc₁) (Sym2.mem_toFinset.mp hc₂)
  dsimp only [A] at hcard
  rcases hodd with ⟨m, hm⟩
  omega

theorem fittingPairings_eq_empty_of_isOmittedWord (W : Box → Option (Fin 3))
    (h : IsOmittedWord W) : fittingPairings W = ∅ := by
  classical
  rcases h with ⟨a, ha⟩
  ext p
  simp only [mem_fittingPairings_iff, Finset.notMem_empty, iff_false]
  exact not_pairingFits_of_odd_axis W a ha p

/-- Any Pauli word (of *arbitrary* support size) with an odd count of `σ^x`, `σ^y`, or `σ^z`
factors lies in `nullOps`. -/
theorem word_mem_nullOps_of_isOmittedWord (W : Box → Option (Fin 3))
    (h : IsOmittedWord W) : word W ∈ nullOps := by
  classical
  rcases Nat.even_or_odd (Finset.univ.filter fun c : Box => W c = some 1).card with hevy | hoddy
  · rcases h with ⟨a, ha⟩
    let n := (wordSupport W).card
    let e : Fin n ≃ wordSupport W := (Fintype.equivFinOfCardEq (by simp [n])).symm
    let φ : Fin n → Box := fun i => (e i).1
    have hφ : Function.Injective φ := Subtype.val_injective.comp e.injective
    let w : Fin n → Fin 3 := fun i =>
      (W (φ i)).get (Option.isSome_iff_ne_none.mpr (Finset.mem_filter.mp (e i).2).2)
    have hW_eq : W = wordOf φ w := by
      funext c
      by_cases hc : c ∈ wordSupport W
      · let i := e.symm ⟨c, hc⟩
        have hφi : φ i = c := congrArg Subtype.val (e.apply_symm_apply ⟨c, hc⟩)
        rw [← hφi, wordOf_apply_eq hφ w i]
        simp [w]
      · have hnone : W c = none := by
          simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hc
          exact hc
        have hnot : ∀ i : Fin n, c ≠ φ i := fun i hi => hc (hi ▸ (e i).2)
        rw [wordOf_apply_ne φ w hnot, hnone]
    have haxis_card (b : Fin 3) :
        (Finset.univ.filter fun i : Fin n => w i = b).card =
          (Finset.univ.filter fun c : Box => W c = some b).card := by
      refine Finset.card_bij (fun i _ => φ i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [hW_eq, wordOf_apply_eq hφ w i, hi]
      · intro i _ j _ hij; exact hφ hij
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        have hcs : c ∈ wordSupport W := by simp [wordSupport, hc]
        refine ⟨e.symm ⟨c, hcs⟩, ?_, congrArg Subtype.val (e.apply_symm_apply ⟨c, hcs⟩)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hφi : φ (e.symm ⟨c, hcs⟩) = c := congrArg Subtype.val (e.apply_symm_apply ⟨c, hcs⟩)
        have h1 : some (w (e.symm ⟨c, hcs⟩)) = some b := by
          rw [← wordOf_apply_eq hφ w, ← hW_eq, hφi, hc]
        exact Option.some.inj h1
    have hcomm : basisVec w ∈ commSpace n := by
      fin_cases a
      · change Odd (Finset.univ.filter fun c : Box => W c = some 0).card at ha
        apply basisVec_mem_commSpace_of_odd_xy w
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => w i = 0)
            (Finset.univ.filter fun i : Fin n => w i = 1) :=
          Finset.disjoint_filter.mpr fun _ _ h0 h1 => by simp [h0] at h1
        have hunion : (Finset.univ.filter fun i : Fin n => w i = 0 ∨ w i = 1) =
            (Finset.univ.filter fun i : Fin n => w i = 0) ∪
            (Finset.univ.filter fun i : Fin n => w i = 1) := by ext i; simp
        rw [hunion, Finset.card_union_of_disjoint hdisj, haxis_card 0, haxis_card 1]
        rcases ha with ⟨p, hp⟩; rcases hevy with ⟨q, hq⟩
        exact ⟨p + q, by omega⟩
      · change Odd (Finset.univ.filter fun c : Box => W c = some 1).card at ha
        exfalso
        rcases ha with ⟨p, hp⟩; rcases hevy with ⟨q, hq⟩; omega
      · change Odd (Finset.univ.filter fun c : Box => W c = some 2).card at ha
        apply basisVec_mem_commSpace_of_odd_yz w
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => w i = 1)
            (Finset.univ.filter fun i : Fin n => w i = 2) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
        have hunion : (Finset.univ.filter fun i : Fin n => w i = 1 ∨ w i = 2) =
            (Finset.univ.filter fun i : Fin n => w i = 1) ∪
            (Finset.univ.filter fun i : Fin n => w i = 2) := by ext i; simp
        rw [hunion, Finset.card_union_of_disjoint hdisj, haxis_card 1, haxis_card 2]
        rcases ha with ⟨p, hp⟩; rcases hevy with ⟨q, hq⟩
        exact ⟨p + q, by omega⟩
    rw [hW_eq, ← embedTensor_basisVec hφ w]
    exact embedTensor_mem_nullOps_of_commSpace hφ hcomm
  · exact word_mem_nullOps_of_odd_y W hoddy

/-- Any explicitly omitted word has normal form zero and lies in `nullOps`. -/
theorem omitted_isOmittedWord (W : Box → Option (Fin 3)) (h : IsOmittedWord W) :
    word W ∈ nullOps ∧ ∀ p₀, pauliNormalForm (Finsupp.single W 1) p₀ = 0 := by
  refine ⟨word_mem_nullOps_of_isOmittedWord W h, fun p₀ => ?_⟩
  classical
  unfold pauliNormalForm
  rw [Finsupp.sum_single_index (by simp), fittingPairings_eq_empty_of_isOmittedWord W h]
  simp

/-- Generalized Part 3 reduction: a finite Pauli expansion combining short words (`≤ 6` sites) and
arbitrarily long explicitly omitted words (`IsOmittedWord`, including seven-site words from odd
moments) lies in `nullOps` whenever its Pauli normal form vanishes. -/
theorem mem_nullOps_of_pauliNormalForm_eq_zero_general (c : (Box → Option (Fin 3)) →₀ ℂ)
    (hsupp : ∀ W ∈ c.support, (wordSupport W).card ≤ 6 ∨ IsOmittedWord W)
    (hzero : ∀ p₀ : Finset (Sym2 Box), pauliNormalForm c p₀ = 0) :
    c.sum (fun W z => z • word W) ∈ nullOps := by
  classical
  let c_ret : (Box → Option (Fin 3)) →₀ ℂ := c.filter fun W => (wordSupport W).card ≤ 6
  let c_omit : (Box → Option (Fin 3)) →₀ ℂ := c.filter fun W => ¬ (wordSupport W).card ≤ 6
  have hsplit : c = c_ret + c_omit := by
    ext W
    simp only [Finsupp.add_apply, c_ret, c_omit, Finsupp.filter_apply]
    by_cases h : (wordSupport W).card ≤ 6 <;> simp [h]
  have hret_deg : ∀ W ∈ c_ret.support, (wordSupport W).card ≤ 6 := fun W hW => by
    have h1 := (Finsupp.support_filter (p := fun W => (wordSupport W).card ≤ 6) (f := c))
    rw [h1, Finset.mem_filter] at hW
    exact hW.2
  have homit_pred : ∀ W ∈ c_omit.support, IsOmittedWord W := fun W hW => by
    have h1 := (Finsupp.support_filter (p := fun W => ¬ (wordSupport W).card ≤ 6) (f := c))
    rw [h1, Finset.mem_filter] at hW
    rcases hsupp W hW.1 with hle | hom
    · exact (hW.2 hle).elim
    · exact hom
  have homit_null : c_omit.sum (fun W z => z • word W) ∈ nullOps := by
    unfold Finsupp.sum
    refine Submodule.sum_mem _ fun W hW => ?_
    exact Submodule.smul_mem _ _ (word_mem_nullOps_of_isOmittedWord W (homit_pred W hW))
  have homit_nf : ∀ p₀, pauliNormalForm c_omit p₀ = 0 := fun p₀ => by
    unfold pauliNormalForm Finsupp.sum
    refine Finset.sum_eq_zero fun W hW => ?_
    dsimp only
    rw [fittingPairings_eq_empty_of_isOmittedWord W (homit_pred W hW)]
    simp
  have hret_nf : ∀ p₀, pauliNormalForm c_ret p₀ = 0 := fun p₀ => by
    have hadd : pauliNormalForm c p₀ = pauliNormalForm c_ret p₀ + pauliNormalForm c_omit p₀ := by
      rw [hsplit]
      unfold pauliNormalForm
      exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
    have hz := hzero p₀
    rw [hadd, homit_nf p₀, add_zero] at hz
    exact hz
  have hret_null : c_ret.sum (fun W z => z • word W) ∈ nullOps :=
    mem_nullOps_of_pauliNormalForm_eq_zero c_ret hret_deg hret_nf
  have hsum_add : c.sum (fun W z => z • word W) =
      c_ret.sum (fun W z => z • word W) + c_omit.sum (fun W z => z • word W) := by
    rw [hsplit]
    exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  rw [hsum_add]
  exact Submodule.add_mem nullOps hret_null homit_null

/-- Item 1: Any word with an odd number of sites has normal form zero and lies in `nullOps`. -/
theorem omitted_odd_support (W : Box → Option (Fin 3)) (hodd : Odd (wordSupport W).card) :
    word W ∈ nullOps ∧ ∀ p₀, pauliNormalForm (Finsupp.single W 1) p₀ = 0 := by
  refine ⟨word_mem_nullOps_of_odd_support W hodd, fun p₀ => ?_⟩
  classical
  unfold pauliNormalForm
  rw [Finsupp.sum_single_index (by simp)]
  have hempty : fittingPairings W = ∅ := by
    ext p; simp only [mem_fittingPairings_iff, Finset.notMem_empty, iff_false]
    exact fun h => not_isPairing_of_odd_card hodd p h.1
  simp [hempty]

/-- Item 2: Any word with an odd number of `σ^y` factors has normal form zero and lies in `nullOps`. -/
theorem omitted_odd_y (W : Box → Option (Fin 3))
    (hodd : Odd (Finset.univ.filter fun c : Box => W c = some 1).card) :
    word W ∈ nullOps ∧ ∀ p₀, pauliNormalForm (Finsupp.single W 1) p₀ = 0 := by
  refine ⟨word_mem_nullOps_of_odd_y W hodd, fun p₀ => ?_⟩
  classical
  unfold pauliNormalForm
  rw [Finsupp.sum_single_index (by simp)]
  have hempty : fittingPairings W = ∅ := by
    ext p; simp only [mem_fittingPairings_iff, Finset.notMem_empty, iff_false]
    exact not_pairingFits_of_odd_y W hodd p
  simp [hempty]

/-- Item 3: `boxHamiltonian g` and `boxSpin l` are symmetric matrices (`Mᵀ = M`), so `k` nested
commutators with `boxHamiltonian g` have transpose `(-1)^k` times themselves; in an odd moment,
any product of two disjointly supported Pauli words (one symmetric, one antisymmetric) has an odd
number of `σ^y` factors, hence zero normal form and membership in `nullOps`. -/
theorem boxSpin_transpose (l : ℕ × ℕ) : (boxSpin l)ᵀ = boxSpin l := by
  unfold boxSpin
  split_ifs with h
  · ext x y
    simp only [Matrix.transpose_apply, spin, Matrix.smul_apply, siteOp]
    by_cases hrest : ∀ j : Box, j ≠ ⟨((l.1 : ℤ), (l.2 : ℤ)), h⟩ → x j = y j
    · have hrest' : ∀ j : Box, j ≠ ⟨((l.1 : ℤ), (l.2 : ℤ)), h⟩ → y j = x j := fun j hj => (hrest j hj).symm
      rw [if_pos hrest', if_pos hrest]
      let u : Box := ⟨((l.1 : ℤ), (l.2 : ℤ)), h⟩
      have ht := congrFun (congrFun (pauli_transpose 2) (x u)) (y u)
      simpa [u] using ht
    · have hrest' : ¬ ∀ j : Box, j ≠ ⟨((l.1 : ℤ), (l.2 : ℤ)), h⟩ → y j = x j := fun hh => hrest fun j hj => (hh j hj).symm
      rw [if_neg hrest', if_neg hrest]
  · simp

private theorem transpose_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → Matrix α α ℂ) :
    (∑ i ∈ s, f i)ᵀ = ∑ i ∈ s, (f i)ᵀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.transpose_add, ih]

private theorem exchange_transpose_gen {V : Type*} [Fintype V] [DecidableEq V] (u v : V) :
    (exchange u v)ᵀ = exchange u v := by
  have hspin_tr (a : Fin 3) (w : V) : (spin a w)ᵀ = if a = 1 then -spin a w else spin a w := by
    ext x y
    simp only [Matrix.transpose_apply, spin, Matrix.smul_apply]
    by_cases hrest : ∀ j : V, j ≠ w → x j = y j
    · have hrest' : ∀ j : V, j ≠ w → y j = x j := fun j hj => (hrest j hj).symm
      have ht := congrFun (congrFun (pauli_transpose a) (x w)) (y w)
      simp only [Matrix.transpose_apply] at ht
      by_cases ha : a = 1
      · subst ha; simp only [ite_true, siteOp, if_pos hrest, if_pos hrest', ht, Matrix.neg_apply,
          Matrix.smul_apply, smul_eq_mul, mul_neg]
      · simp only [if_neg ha, siteOp, if_pos hrest, if_pos hrest', ht, Matrix.smul_apply]
    · have hrest' : ¬ ∀ j : V, j ≠ w → y j = x j := fun hh => hrest fun j hj => (hh j hj).symm
      by_cases ha : a = 1
      · subst ha; simp only [ite_true, siteOp, if_neg hrest, if_neg hrest', Matrix.neg_apply,
          Matrix.smul_apply, smul_eq_mul, mul_zero, neg_zero]
      · simp only [if_neg ha, siteOp, if_neg hrest, if_neg hrest', Matrix.smul_apply, smul_eq_mul,
          mul_zero]
  unfold exchange
  rw [transpose_finset_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.transpose_mul, hspin_tr a u, hspin_tr a v]
  by_cases huv : u = v
  · subst huv; by_cases ha : a = 1 <;> simp [ha, neg_mul, mul_neg]
  · by_cases ha : a = 1
    · subst ha; simp [spin_commute (Ne.symm huv) 1 1]
    · simp [ha, spin_commute (Ne.symm huv) a a]

theorem boxHamiltonian_transpose (g : ℝ) : (boxHamiltonian g)ᵀ = boxHamiltonian g := by
  have hexch : ∀ c d : ℤ × ℤ, (boxExchange c d)ᵀ = boxExchange c d := by
    intro c d
    unfold boxExchange
    by_cases h : c ∈ Box ∧ d ∈ Box
    · rw [dif_pos h]
      apply exchange_transpose_gen
    · rw [dif_neg h]
      exact Matrix.transpose_zero
  unfold boxHamiltonian
  rw [Matrix.transpose_add, Matrix.transpose_smul, transpose_finset_sum, transpose_finset_sum]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun c _ => by rw [Matrix.transpose_add, hexch, hexch]
  · apply congrArg ((g : ℂ) • ·)
    refine Finset.sum_congr rfl fun c _ => by rw [Matrix.transpose_add, hexch, hexch]

private theorem ad_iterate_transpose_gen {α : Type*} [Fintype α] [DecidableEq α]
    (H : Matrix α α ℂ) (hH : Hᵀ = H) (k : ℕ) (B : Matrix α α ℂ) (hB : Bᵀ = B) :
    ((fun X => H * X - X * H)^[k] B)ᵀ = ((-1 : ℂ) ^ k) • (fun X => H * X - X * H)^[k] B := by
  induction k with
  | zero => simpa using hB
  | succ k ih =>
    rw [Function.iterate_succ_apply', Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_mul, hH, ih, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, pow_succ,
      mul_neg_one, neg_smul, ← smul_neg, neg_sub]

theorem boxAd_iterate_transpose (g : ℝ) (k : ℕ) (B : Op Box) (hB : Bᵀ = B) :
    ((boxAd g)^[k] B)ᵀ = ((-1 : ℂ) ^ k) • (boxAd g)^[k] B :=
  ad_iterate_transpose_gen (boxHamiltonian g) (boxHamiltonian_transpose g) k B hB

theorem disjoint_word_mul_omitted (W₁ W₂ : Box → Option (Fin 3))
    (hdisj : Disjoint (wordSupport W₁) (wordSupport W₂))
    (h₁ : Even (Finset.univ.filter fun c : Box => W₁ c = some 1).card)
    (h₂ : Odd (Finset.univ.filter fun c : Box => W₂ c = some 1).card) :
    let W : Box → Option (Fin 3) := fun c => (W₁ c).or (W₂ c)
    word W₁ * word W₂ = word W ∧
    word W ∈ nullOps ∧
    ∀ p₀, pauliNormalForm (Finsupp.single W 1) p₀ = 0 := by
  classical
  intro W
  have hmul : word W₁ * word W₂ = word W := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [word, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (c : Box) (b : Bool) =>
      (W₁ c).elim (1 : Matrix Bool Bool ℂ) pauli (x c) b *
      (W₂ c).elim (1 : Matrix Bool Bool ℂ) pauli b (y c))]
    refine Finset.prod_congr rfl fun c _ => ?_
    change ((W₁ c).elim (1 : Matrix Bool Bool ℂ) pauli * (W₂ c).elim (1 : Matrix Bool Bool ℂ) pauli) (x c) (y c) =
      (W c).elim (1 : Matrix Bool Bool ℂ) pauli (x c) (y c)
    cases hW₁ : W₁ c with
    | none =>
      simp [W, hW₁]
    | some a =>
      have h1 : c ∈ wordSupport W₁ := by simp [wordSupport, hW₁]
      have h2 : c ∉ wordSupport W₂ := Finset.disjoint_left.mp hdisj h1
      have hW₂ : W₂ c = none := by simpa [wordSupport] using h2
      simp [W, hW₁, hW₂]
  have hodd : Odd (Finset.univ.filter fun c : Box => W c = some 1).card := by
    have hsplit : (Finset.univ.filter fun c : Box => W c = some 1) =
        (Finset.univ.filter fun c : Box => W₁ c = some 1) ∪
        (Finset.univ.filter fun c : Box => W₂ c = some 1) := by
      ext c
      simp only [W, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      cases hW₁ : W₁ c <;> cases hW₂ : W₂ c <;> simp
      · exfalso
        exact Finset.disjoint_left.mp hdisj
          (show c ∈ wordSupport W₁ by simp [wordSupport, hW₁])
          (show c ∈ wordSupport W₂ by simp [wordSupport, hW₂])
    have hd : Disjoint (Finset.univ.filter fun c : Box => W₁ c = some 1)
        (Finset.univ.filter fun c : Box => W₂ c = some 1) := by
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      have h1 : c ∈ wordSupport W₁ := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁
        simp [wordSupport, hc₁]
      have h2 : c ∈ wordSupport W₂ := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₂
        simp [wordSupport, hc₂]
      exact Finset.disjoint_left.mp hdisj h1 h2
    rw [hsplit, Finset.card_union_of_disjoint hd]
    rcases h₁ with ⟨a, ha⟩; rcases h₂ with ⟨b, hb⟩
    exact ⟨a + b, by omega⟩
  exact ⟨hmul, omitted_odd_y W hodd⟩

/-! ### Exact degree-5 polynomial expansion of the dual defect operator in `g` (coefficient definitions are in `Defs.lean`) -/

private theorem boxHamiltonian_eq_add_smul (g : ℝ) :
    boxHamiltonian g = boxH0 + (g : ℂ) • boxH1 := rfl

private theorem siteEnergy_eq_add_smul (g : ℝ) :
    siteEnergy g = siteEnergy0 + (g : ℂ) • siteEnergy1 := rfl

private theorem boxAd_eq_add_smul (g : ℝ) (B : Op Box) :
    boxAd g B = boxAd0 B + (g : ℂ) • boxAd1 B := by
  simp only [boxAd, boxAd0, boxAd1, boxHamiltonian_eq_add_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  abel

private theorem boxAd0_zero : boxAd0 0 = 0 := by simp [boxAd0]
private theorem boxAd1_zero : boxAd1 0 = 0 := by simp [boxAd1]

private theorem boxAd0_smul (c : ℂ) (B : Op Box) : boxAd0 (c • B) = c • boxAd0 B := by
  simp [boxAd0, smul_sub]

private theorem boxAd1_smul (c : ℂ) (B : Op Box) : boxAd1 (c • B) = c • boxAd1 B := by
  simp [boxAd1, smul_sub]

private theorem boxAd0_sum {ι : Type*} (s : Finset ι) (f : ι → Op Box) :
    boxAd0 (∑ i ∈ s, f i) = ∑ i ∈ s, boxAd0 (f i) := by
  simp only [boxAd0, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_sub_distrib]

private theorem boxAd1_sum {ι : Type*} (s : Finset ι) (f : ι → Op Box) :
    boxAd1 (∑ i ∈ s, f i) = ∑ i ∈ s, boxAd1 (f i) := by
  simp only [boxAd1, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_sub_distrib]

theorem boxAdCoeff_eq_zero_of_gt : ∀ (k j : ℕ) (B : Op Box), k < j → boxAdCoeff k j B = 0
  | 0, 0, _, h => (Nat.lt_irrefl 0 h).elim
  | 0, _ + 1, _, _ => rfl
  | _ + 1, 0, _, h => (Nat.not_lt_zero _ h).elim
  | k + 1, j + 1, B, h => by
    have h1 : k < j + 1 := by omega
    have h2 : k < j := by omega
    simp [boxAdCoeff, boxAdCoeff_eq_zero_of_gt k (j + 1) B h1,
      boxAdCoeff_eq_zero_of_gt k j B h2, boxAd0_zero, boxAd1_zero]

theorem boxAd_iterate_eq_sum (g : ℝ) (k : ℕ) (B : Op Box) :
    (boxAd g)^[k] B = ∑ j ∈ Finset.range (k + 1), ((g : ℂ) ^ j) • boxAdCoeff k j B := by
  induction k with
  | zero => simp [boxAdCoeff]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, boxAd_eq_add_smul, boxAd0_sum, boxAd1_sum, Finset.smul_sum]
    simp_rw [boxAd0_smul, boxAd1_smul, smul_smul]
    rw [Finset.sum_range_succ' (fun j => ((g : ℂ) ^ j) • boxAdCoeff (k + 1) j B) (k + 1)]
    rw [Finset.sum_range_succ' (fun j => ((g : ℂ) ^ j) • boxAd0 (boxAdCoeff k j B)) k]
    simp only [boxAdCoeff, pow_zero, one_smul, smul_add, Finset.sum_add_distrib]
    have hpow (j : ℕ) : (g : ℂ) * (g : ℂ) ^ j = (g : ℂ) ^ (j + 1) := by
      rw [pow_succ, mul_comm]
    simp_rw [hpow]
    have hlast : ((g : ℂ) ^ (k + 1)) • boxAd0 (boxAdCoeff k (k + 1) B) = 0 := by
      rw [boxAdCoeff_eq_zero_of_gt k (k + 1) B (Nat.lt_succ_self k), boxAd0_zero, smul_zero]
    rw [Finset.sum_range_succ (fun j => ((g : ℂ) ^ (j + 1)) • boxAd0 (boxAdCoeff k (j + 1) B)) k,
      hlast, add_zero]
    abel

private theorem conjTranspose_sum_op {ι : Type*} (s : Finset ι) (f : ι → Op Box) :
    (∑ i ∈ s, f i)ᴴ = ∑ i ∈ s, (f i)ᴴ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.conjTranspose_add, ih]

theorem momentOp_eq_sum (g : ℝ) (n : ℕ) (l : ℕ × ℕ) (hn : n ≤ 5) :
    momentOp g n l = ∑ d : Fin 6, ((g : ℂ) ^ (d : ℕ)) • momentOpCoeff n l d := by
  classical
  unfold momentOp momentOpCoeff
  rw [boxAd_iterate_eq_sum g (n / 2) (boxSpin l), boxAd_iterate_eq_sum g ((n + 1) / 2) (boxSpin (0, 0))]
  rw [conjTranspose_sum_op]
  have hconj (a : ℕ) :
      (((g : ℂ) ^ a) • boxAdCoeff (n / 2) a (boxSpin l))ᴴ =
        ((g : ℂ) ^ a) • (boxAdCoeff (n / 2) a (boxSpin l))ᴴ := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, map_pow, Complex.conj_ofReal]
  simp_rw [hconj]
  have hrhs : (∑ d : Fin 6, ((g : ℂ) ^ (d : ℕ)) • (((-1) ^ (l.1 + l.2) : ℂ) •
      ∑ a ∈ Finset.range ((d : ℕ) + 1),
        (boxAdCoeff (n / 2) a (boxSpin l))ᴴ * boxAdCoeff ((n + 1) / 2) ((d : ℕ) - a) (boxSpin (0, 0)))) =
      ((-1) ^ (l.1 + l.2) : ℂ) • ∑ d : Fin 6, ((g : ℂ) ^ (d : ℕ)) •
        ∑ a ∈ Finset.range ((d : ℕ) + 1),
          (boxAdCoeff (n / 2) a (boxSpin l))ᴴ * boxAdCoeff ((n + 1) / 2) ((d : ℕ) - a) (boxSpin (0, 0)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => smul_comm _ _ _
  rw [hrhs]
  apply congrArg (((-1) ^ (l.1 + l.2) : ℂ) • ·)
  simp_rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  let A : ℕ → Op Box := fun a => (boxAdCoeff (n / 2) a (boxSpin l))ᴴ
  let B : ℕ → Op Box := fun b => boxAdCoeff ((n + 1) / 2) b (boxSpin (0, 0))
  let S : Finset (ℕ × ℕ) := Finset.range (n / 2 + 1) ×ˢ Finset.range ((n + 1) / 2 + 1)
  have hprod : (∑ a ∈ Finset.range (n / 2 + 1), ∑ b ∈ Finset.range ((n + 1) / 2 + 1),
      ((g : ℂ) ^ a * (g : ℂ) ^ b) • (A a * B b)) =
      ∑ p ∈ S, ((g : ℂ) ^ (p.1 + p.2)) • (A p.1 * B p.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [pow_add]
  rw [hprod]
  let idx : ℕ × ℕ → Fin 6 := fun p =>
    if h : p.1 + p.2 < 6 then ⟨p.1 + p.2, h⟩ else 0
  have hmaps : ∀ p ∈ S, idx p ∈ (Finset.univ : Finset (Fin 6)) := fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hfib_eq : (∑ p ∈ S.filter (fun p => idx p = d), ((g : ℂ) ^ (p.1 + p.2)) • (A p.1 * B p.2)) =
      ((g : ℂ) ^ (d : ℕ)) • ∑ p ∈ S.filter (fun p => idx p = d), A p.1 * B p.2 := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hidx : idx p = d := (Finset.mem_filter.mp hp).2
    have hlt : p.1 + p.2 < 6 := by
      simp only [S, Finset.mem_product, Finset.mem_range] at hpS
      omega
    have heq : p.1 + p.2 = d.1 := by
      have := congrArg Fin.val hidx
      simpa [idx, hlt] using this
    rw [heq]
  rw [hfib_eq]
  apply congrArg (((g : ℂ) ^ (d : ℕ)) • ·)
  symm
  refine Finset.sum_bij_ne_zero (fun a _ _ => (a, d.1 - a)) ?_ ?_ ?_ ?_
  · intro a ha hne
    simp only [Finset.mem_range] at ha
    have ha_le : a ≤ n / 2 := by
      by_contra hgt
      have h0 : boxAdCoeff (n / 2) a (boxSpin l) = 0 :=
        boxAdCoeff_eq_zero_of_gt (n / 2) a (boxSpin l) (by omega)
      exact hne (by rw [h0, Matrix.conjTranspose_zero, Matrix.zero_mul])
    have hb_le : d.1 - a ≤ (n + 1) / 2 := by
      by_contra hgt
      have h0 : boxAdCoeff ((n + 1) / 2) (d.1 - a) (boxSpin (0, 0)) = 0 :=
        boxAdCoeff_eq_zero_of_gt ((n + 1) / 2) (d.1 - a) (boxSpin (0, 0)) (by omega)
      exact hne (by rw [h0, Matrix.mul_zero])
    simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range, idx]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hsum : a + (d.1 - a) = d.1 := by omega
    rw [dif_pos (by omega)]
    exact Fin.ext hsum
  · intro a₁ _ _ a₂ _ _ h
    exact (Prod.mk.inj h).1
  · intro p hp hne
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hidx : idx p = d := (Finset.mem_filter.mp hp).2
    simp only [S, Finset.mem_product, Finset.mem_range] at hpS
    have hsum : p.1 + p.2 = d.1 := by
      have := congrArg Fin.val hidx
      simpa [idx, show p.1 + p.2 < 6 by omega] using this
    refine ⟨p.1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
    · have hp2 : d.1 - p.1 = p.2 := by omega
      rwa [hp2]
    · ext
      · rfl
      · dsimp only; omega
  · intro a _ _
    rfl

theorem OuterTable.target_eq_sum_coeff {K r M : ℕ} (T : OuterTable K r M) (h g : ℝ) :
    T.target h g = ∑ d : Fin 6, ((g : ℂ) ^ (d : ℕ)) • T.targetCoeff h d := by
  have hfinsupp (f : ℕ × ℕ →₀ ℝ) (n : ℕ) (hn : n ≤ 5) :
      f.sum (fun l a => (a : ℂ) • momentOp g n l) =
        ∑ d : Fin 6, ((g : ℂ) ^ (d : ℕ)) • f.sum (fun l a => (a : ℂ) • momentOpCoeff n l d) := by
    unfold Finsupp.sum
    calc (∑ l ∈ f.support, (f l : ℂ) • momentOp g n l)
        = ∑ l ∈ f.support, ∑ d : Fin 6, (f l : ℂ) • (((g : ℂ) ^ (d : ℕ)) • momentOpCoeff n l d) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [momentOp_eq_sum g n l hn, Finset.smul_sum]
      _ = ∑ d : Fin 6, ∑ l ∈ f.support, ((g : ℂ) ^ (d : ℕ)) • ((f l : ℂ) • momentOpCoeff n l d) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ => smul_comm _ _ _
      _ = ∑ d : Fin 6, ((g : ℂ) ^ (d : ℕ)) • ∑ l ∈ f.support, (f l : ℂ) • momentOpCoeff n l d := by
          refine Finset.sum_congr rfl fun d _ => (Finset.smul_sum).symm
  have hodd : (∑ n ∈ ({1, 3, 5} : Finset ℕ), ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      ((if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * T.priceIntegral h n i j : ℂ) • momentOp g n (i, j)) =
      ∑ d : Fin 6, ((g : ℂ) ^ (d : ℕ)) •
        (∑ n ∈ ({1, 3, 5} : Finset ℕ), ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ((if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * T.priceIntegral h n i j : ℂ) •
            momentOpCoeff n (i, j) d) := by
    have hinner (n : ℕ) (hn : n ∈ ({1, 3, 5} : Finset ℕ)) :
        (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ((if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * T.priceIntegral h n i j : ℂ) • momentOp g n (i, j)) =
        ∑ d : Fin 6, ((g : ℂ) ^ (d : ℕ)) •
          (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            ((if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * T.priceIntegral h n i j : ℂ) •
              momentOpCoeff n (i, j) d) := by
      have hn5 : n ≤ 5 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hn; omega
      calc (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
              ((if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * T.priceIntegral h n i j : ℂ) •
                momentOp g n (i, j))
          = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), ∑ d : Fin 6,
              ((if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * T.priceIntegral h n i j : ℂ) •
                (((g : ℂ) ^ (d : ℕ)) • momentOpCoeff n (i, j) d) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [momentOp_eq_sum g n (i, j) hn5, Finset.smul_sum]
        _ = ∑ i ∈ Finset.range (n + 1), ∑ d : Fin 6, ∑ j ∈ Finset.range (n + 1),
              ((g : ℂ) ^ (d : ℕ)) •
                (((if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * T.priceIntegral h n i j : ℂ) •
                  momentOpCoeff n (i, j) d) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
        _ = ∑ d : Fin 6, ((g : ℂ) ^ (d : ℕ)) •
              (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
                ((if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * T.priceIntegral h n i j : ℂ) •
                  momentOpCoeff n (i, j) d) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => (Finset.smul_sum).symm
    calc (∑ n ∈ ({1, 3, 5} : Finset ℕ), ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            ((if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * T.priceIntegral h n i j : ℂ) • momentOp g n (i, j))
        = ∑ n ∈ ({1, 3, 5} : Finset ℕ), ∑ d : Fin 6, ((g : ℂ) ^ (d : ℕ)) •
            (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
              ((if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * T.priceIntegral h n i j : ℂ) •
                momentOpCoeff n (i, j) d) := Finset.sum_congr rfl hinner
      _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => (Finset.smul_sum).symm
  unfold OuterTable.target OuterTable.targetCoeff
  rw [hfinsupp T.w 0 (by omega), hfinsupp T.b₂ 2 (by omega), hfinsupp T.b₄ 4 (by omega), hodd]
  simp_rw [smul_sub, smul_neg, smul_add, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_add_distrib]

theorem DualWitness.dual_eq_sum_coeff {m : ℕ} (W : DualWitness m) (g : ℝ) :
    W.dual g = ∑ d : Fin 6, ((g : ℂ) ^ (d : ℕ)) • W.dualCoeff d := by
  have hslice (s : Fin 2) :
      (∑ k, ((W.Q s k)ᴴ * W.Q s k + (W.O s k)ᴴ * boxAd g (W.O s k) + W.B s k * boxReflection (W.B s k))) +
        boxAd g (W.S s) + (W.μ s : ℂ) • ((-0.6679209412 + 0.4061558609 * g : ℂ) • 1 - siteEnergy g) =
      W.dualTerm0 s + (g : ℂ) • W.dualTerm1 s := by
    have hk : (∑ k, ((W.Q s k)ᴴ * W.Q s k + (W.O s k)ᴴ * boxAd g (W.O s k) + W.B s k * boxReflection (W.B s k))) =
        (∑ k, ((W.Q s k)ᴴ * W.Q s k + (W.O s k)ᴴ * boxAd0 (W.O s k) + W.B s k * boxReflection (W.B s k))) +
        (g : ℂ) • (∑ k, (W.O s k)ᴴ * boxAd1 (W.O s k)) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [boxAd_eq_add_smul, Matrix.mul_add, Matrix.mul_smul]
      abel
    have hce : (W.μ s : ℂ) • ((-0.6679209412 + 0.4061558609 * g : ℂ) • (1 : Op Box) - siteEnergy g) =
        (W.μ s : ℂ) • ((-0.6679209412 : ℂ) • 1 - siteEnergy0) +
        (g : ℂ) • ((W.μ s : ℂ) • ((0.4061558609 : ℂ) • 1 - siteEnergy1)) := by
      have h1 : (-0.6679209412 + 0.4061558609 * g : ℂ) • (1 : Op Box) - siteEnergy g =
          ((-0.6679209412 : ℂ) • 1 - siteEnergy0) + (g : ℂ) • ((0.4061558609 : ℂ) • 1 - siteEnergy1) := by
        rw [siteEnergy_eq_add_smul, add_smul, mul_comm (0.4061558609 : ℂ) (g : ℂ), mul_smul, smul_sub]
        abel
      rw [h1, smul_add, smul_comm (W.μ s : ℂ) (g : ℂ)]
    rw [hk, boxAd_eq_add_smul, hce]
    unfold DualWitness.dualTerm0 DualWitness.dualTerm1
    rw [smul_add, smul_add]
    abel
  unfold DualWitness.dual
  simp_rw [hslice]
  rw [Fin.sum_univ_two, Fin.sum_univ_six]
  simp only [DualWitness.dualCoeff, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, one_mul, one_smul, smul_zero, add_zero, smul_add, smul_smul]
  have hg2 : (g : ℂ) * (g : ℂ) = (g : ℂ) ^ 2 := (sq (g : ℂ)).symm
  rw [hg2]
  abel

/-- Exact polynomial identity linking all six coefficient operators `W.defectCoeff T h d`
(`d : Fin 6`) to the operator in `DualWitness.IsValid.identity` for every real coupling `g`. -/
theorem DualWitness.defect_eq_sum_coeff {m K r M : ℕ} (W : DualWitness m) (T : OuterTable K r M)
    (h g : ℝ) :
    T.target h g - W.dual g +
        ∑ d : Fin 6, (W.ρ d).sum (fun V a => ((g ^ (d : ℕ) * a : ℝ) : ℂ) • word V) =
      ∑ d : Fin 6, ((g : ℂ) ^ (d : ℕ)) • W.defectCoeff T h d := by
  rw [T.target_eq_sum_coeff h g, W.dual_eq_sum_coeff g]
  have hres (d : Fin 6) :
      (W.ρ d).sum (fun V a => ((g ^ (d : ℕ) * a : ℝ) : ℂ) • word V) =
        ((g : ℂ) ^ (d : ℕ)) • (W.ρ d).sum (fun V a => (a : ℂ) • word V) := by
    unfold Finsupp.sum
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun V _ => ?_
    dsimp only
    rw [smul_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  simp_rw [hres, DualWitness.defectCoeff, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

/-! ### Connecting normal-form identities to `DualWitness.IsValid` and `CoupledWitness` (`IsValidNormalForm`, `NormalFormCoupledWitness` are in `Defs.lean`) -/

/-- Single-expansion helper: six full Pauli expansions `c 0, …, c 5` (one per power of `g`), each
supported on words with `≤ 6` sites or `IsOmittedWord`, whose Pauli normal forms vanish, directly
supply `DualWitness.IsValidNormalForm.identity_normalForm`. -/
theorem identity_normalForm_of_single {m K r M : ℕ} {W : DualWitness m} {T : OuterTable K r M}
    {h : ℝ} (c : Fin 6 → ((Box → Option (Fin 3)) →₀ ℂ))
    (hsupp : ∀ d : Fin 6, ∀ V ∈ (c d).support, (wordSupport V).card ≤ 6 ∨ IsOmittedWord V)
    (heq : ∀ d : Fin 6, W.defectCoeff T h d = (c d).sum (fun V z => z • word V))
    (hzero : ∀ d : Fin 6, ∀ p₀, pauliNormalForm (c d) p₀ = 0) :
    ∀ d : Fin 6, ∃ (c_ret c_omit : (Box → Option (Fin 3)) →₀ ℂ),
      (∀ V ∈ c_ret.support, (wordSupport V).card ≤ 6) ∧
      (∀ V ∈ c_omit.support, IsOmittedWord V) ∧
      W.defectCoeff T h d =
        c_ret.sum (fun V z => z • word V) + c_omit.sum (fun V z => z • word V) ∧
      ∀ p₀, pauliNormalForm c_ret p₀ = 0 := by
  classical
  intro d
  let c_ret := (c d).filter fun V => (wordSupport V).card ≤ 6
  let c_omit := (c d).filter fun V => ¬ (wordSupport V).card ≤ 6
  have hsplit : c d = c_ret + c_omit := by
    ext V
    simp only [Finsupp.add_apply, c_ret, c_omit, Finsupp.filter_apply]
    by_cases hV : (wordSupport V).card ≤ 6 <;> simp [hV]
  have hret_deg : ∀ V ∈ c_ret.support, (wordSupport V).card ≤ 6 := fun V hV => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hV; exact hV.2
  have homit_pred : ∀ V ∈ c_omit.support, IsOmittedWord V := fun V hV => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hV
    rcases hsupp d V hV.1 with hle | hom
    · exact (hV.2 hle).elim
    · exact hom
  refine ⟨c_ret, c_omit, hret_deg, homit_pred, ?_, ?_⟩
  · rw [heq d, hsplit]
    exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  · intro p₀
    have homit_nf : pauliNormalForm c_omit p₀ = 0 := by
      unfold pauliNormalForm Finsupp.sum
      refine Finset.sum_eq_zero fun V hV => ?_
      dsimp only
      rw [fittingPairings_eq_empty_of_isOmittedWord V (homit_pred V hV)]
      simp
    have hadd : pauliNormalForm (c d) p₀ = pauliNormalForm c_ret p₀ + pauliNormalForm c_omit p₀ := by
      rw [hsplit]
      unfold pauliNormalForm
      exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
    have hz := hzero d p₀
    rw [hadd, homit_nf, add_zero] at hz
    exact hz

/-- **Bridge Theorem (Part 3)**: finite six-coefficient normal-form validity (allowing explicitly
checkable omitted words of arbitrary support size) implies `DualWitness.IsValid`. -/
theorem DualWitness.isValid_of_isValidNormalForm {m K r M : ℕ} {W : DualWitness m}
    {T : OuterTable K r M} {h I : ℝ} (hW : W.IsValidNormalForm T h I) :
    W.IsValid T h I where
  inner := hW.inner
  left := hW.left
  multiplier := hW.multiplier
  patches := hW.patches
  identity := fun g => by
    rw [W.defect_eq_sum_coeff T h g]
    refine Submodule.sum_mem nullOps fun d _ => ?_
    refine Submodule.smul_mem nullOps _ ?_
    rcases hW.identity_normalForm d with ⟨c_ret, c_omit, hdeg, homit, heq, hzero⟩
    rw [heq]
    have hret : c_ret.sum (fun V z => z • word V) ∈ nullOps :=
      mem_nullOps_of_pauliNormalForm_eq_zero c_ret hdeg hzero
    have hom : c_omit.sum (fun V z => z • word V) ∈ nullOps := by
      unfold Finsupp.sum
      refine Submodule.sum_mem nullOps fun V hV => ?_
      exact Submodule.smul_mem nullOps _ (word_mem_nullOps_of_isOmittedWord V (homit V hV))
    exact Submodule.add_mem nullOps hret hom
  residual := hW.residual

/-- **End-to-end Part 3 Bridge**: `NormalFormCoupledWitness` implies `CoupledWitness`. -/
theorem coupledWitness_of_normalForm (hW : NormalFormCoupledWitness) : CoupledWitness := by
  rcases hW with ⟨T, m, W, hT, hWN⟩
  exact ⟨T, m, W, hT, DualWitness.isValid_of_isValidNormalForm hWN⟩

/-! ### Concrete non-vacuous witnesses for Part 3 (including the seven-site fifth-moment word) -/

/-- Two distinct 2-site Pauli words (`σ^x_{(0,0)} σ^x_{(1,0)}` vs `σ^z_{(0,0)} σ^z_{(0,1)}`) whose
difference is nonzero yet has vanishing Pauli normal form, showing that `mem_nullOps_of_pauliNormalForm_eq_zero`
non-trivially combines `SO(3)` spin-rotation invariance and lattice-symmetry equivalence. -/
theorem normalForm_nonvacuous_witness :
    ∃ c : (Box → Option (Fin 3)) →₀ ℂ,
      (∀ W ∈ c.support, (wordSupport W).card ≤ 6) ∧
      (∀ p₀, pauliNormalForm c p₀ = 0) ∧
      c.sum (fun W z => z • word W) ≠ 0 ∧
      c.sum (fun W z => z • word W) ∈ nullOps := by
  classical
  let c₀ : Box := ⟨(0, 0), by simp [Box]⟩
  let c₁ : Box := ⟨(1, 0), by simp [Box]⟩
  let c₂ : Box := ⟨(0, 1), by simp [Box]⟩
  have h01 : c₀ ≠ c₁ := fun h => by
    have h1 := congrArg (fun x : Box => x.1.1) h; norm_num [c₀, c₁] at h1
  have h02 : c₀ ≠ c₂ := fun h => by
    have h1 := congrArg (fun x : Box => x.1.2) h; norm_num [c₀, c₂] at h1
  let W₁ : Box → Option (Fin 3) := fun c => if c = c₀ ∨ c = c₁ then some 0 else none
  let W₂ : Box → Option (Fin 3) := fun c => if c = c₀ ∨ c = c₂ then some 2 else none
  have hsupp_pair (a b : Box) (k : Fin 3) :
      wordSupport (fun c => if c = a ∨ c = b then some k else none) = {a, b} := by
    ext c
    simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases h : c = a ∨ c = b <;> simp [h]
  have hsupp1 : wordSupport W₁ = {c₀, c₁} := hsupp_pair c₀ c₁ 0
  have hsupp2 : wordSupport W₂ = {c₀, c₂} := hsupp_pair c₀ c₂ 2
  have hfit_pair (a b : Box) (hab : a ≠ b) (k : Fin 3) :
      fittingPairings (fun c => if c = a ∨ c = b then some k else none) = {{s(a, b)}} := by
    ext p
    rw [mem_fittingPairings_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hnd, hdisj, hcov⟩, _⟩
      rw [hsupp_pair a b k] at hcov
      have hmem : ∀ e ∈ p, e = s(a, b) := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd s(u, v) he
          have hu : u ∈ ({a, b} : Finset Box) := (hcov u).mpr ⟨s(u, v), he, Sym2.mem_mk_left _ _⟩
          have hv : v ∈ ({a, b} : Finset Box) := (hcov v).mpr ⟨s(u, v), he, Sym2.mem_mk_right _ _⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact (huv rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (huv rfl).elim
      rcases (hcov a).mp (by simp) with ⟨e, he, _⟩
      have heab : s(a, b) ∈ p := hmem e he ▸ he
      ext e'
      exact ⟨fun he' => Finset.mem_singleton.mpr (hmem e' he'), fun he' => (Finset.mem_singleton.mp he') ▸ heab⟩
    · rintro rfl
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro e he; rw [Finset.mem_singleton.mp he]; simpa [Sym2.mk_isDiag_iff] using hab
      · intro e₁ h₁ e₂ h₂ hne; exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
      · intro c
        rw [hsupp_pair a b k]
        simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_left, Sym2.mem_iff]
      · intro u v huv
        rw [Finset.mem_singleton] at huv
        rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hfit1 : fittingPairings W₁ = {{s(c₀, c₁)}} := hfit_pair c₀ c₁ h01 0
  have hfit2 : fittingPairings W₂ = {{s(c₀, c₂)}} := hfit_pair c₀ c₂ h02 2
  have hequiv12 : PairingEquiv {s(c₀, c₁)} {s(c₀, c₂)} := by
    refine ⟨(0, 0), 1, 1, true, ?_, ?_⟩
    · intro a b hab
      rw [Finset.mem_singleton] at hab
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨c₀, c₂, by simp [c₀, latticeSym], by simp [c₁, c₂, latticeSym], Finset.mem_singleton_self _⟩
      · exact ⟨c₂, c₀, by simp [c₁, c₂, latticeSym], by simp [c₀, latticeSym], by rw [Sym2.eq_swap]; exact Finset.mem_singleton_self _⟩
    · intro a' b' hab'
      rw [Finset.mem_singleton] at hab'
      rcases Sym2.eq_iff.mp hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨c₀, c₁, by simp [c₀, latticeSym], by simp [c₁, c₂, latticeSym], Finset.mem_singleton_self _⟩
      · exact ⟨c₁, c₀, by simp [c₁, c₂, latticeSym], by simp [c₀, latticeSym], by rw [Sym2.eq_swap]; exact Finset.mem_singleton_self _⟩
  let c : (Box → Option (Fin 3)) →₀ ℂ := Finsupp.single W₁ 1 - Finsupp.single W₂ 1
  have hdeg : ∀ W ∈ c.support, (wordSupport W).card ≤ 6 := by
    intro W hW
    have hmem : W ∈ ({W₁, W₂} : Finset _) := by
      have hsub := Finsupp.support_sub (f := Finsupp.single W₁ (1 : ℂ)) (g := Finsupp.single W₂ (1 : ℂ)) hW
      rcases Finset.mem_union.mp hsub with h1 | h2
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]
        exact Finset.mem_insert_self W₁ {W₂}
      · exact Finset.mem_insert_of_mem (Finsupp.support_single_subset h2)
    rcases Finset.mem_insert.mp hmem with rfl | h2
    · rw [hsupp1]; exact (Finset.card_le_two).trans (by omega)
    · rw [Finset.mem_singleton.mp h2, hsupp2]; exact (Finset.card_le_two).trans (by omega)
  have hzero : ∀ p₀, pauliNormalForm c p₀ = 0 := by
    intro p₀
    unfold pauliNormalForm
    rw [show c = Finsupp.single W₁ (1 : ℂ) + Finsupp.single W₂ (-1 : ℂ) by
      simp only [c, sub_eq_add_neg, Finsupp.single_neg]]
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _),
      hfit1, hfit2, Finset.filter_singleton, Finset.filter_singleton]
    have hiff : PairingEquiv {s(c₀, c₁)} p₀ ↔ PairingEquiv {s(c₀, c₂)} p₀ :=
      ⟨fun h => pairingEquiv_trans (pairingEquiv_symm hequiv12) h,
       fun h => pairingEquiv_trans hequiv12 h⟩
    by_cases hp : PairingEquiv {s(c₀, c₁)} p₀
    · rw [if_pos hp, if_pos (hiff.mp hp)]; simp
    · rw [if_neg hp, if_neg (mt hiff.mpr hp)]; simp
  have hsum_eq : c.sum (fun W z => z • word W) = word W₁ - word W₂ := by
    rw [show c = Finsupp.single W₁ (1 : ℂ) + Finsupp.single W₂ (-1 : ℂ) by
      simp only [c, sub_eq_add_neg, Finsupp.single_neg]]
    rw [Finsupp.sum_add_index' (fun W => zero_smul ℂ (word W)) (fun W z₁ z₂ => add_smul z₁ z₂ (word W)),
      Finsupp.sum_single_index (zero_smul ℂ (word W₁)), Finsupp.sum_single_index (zero_smul ℂ (word W₂)),
      one_smul, neg_one_smul, sub_eq_add_neg]
  have hne : c.sum (fun W z => z • word W) ≠ 0 := by
    rw [hsum_eq]
    intro h0
    let x : Conf Box := fun _ => true
    have hxx := congrFun (congrFun h0 x) x
    simp only [Matrix.sub_apply, Matrix.zero_apply] at hxx
    have hw1 : word W₁ x x = 0 := by
      unfold word
      apply Finset.prod_eq_zero (Finset.mem_univ c₀)
      simp [W₁, x, pauli]
    have hw2 : word W₂ x x = 1 := by
      unfold word
      apply Finset.prod_eq_one
      intro b _
      by_cases hb : b = c₀ ∨ b = c₂
      · simp [W₂, hb, x, pauli]
      · simp [W₂, hb, x]
    rw [hw1, hw2] at hxx
    norm_num at hxx
  exact ⟨c, hdeg, hzero, hne, mem_nullOps_of_pauliNormalForm_eq_zero c hdeg hzero⟩

/-- Concrete seven-site witness demonstrating resolution of the fifth-moment seven-site obstruction:
the exact seven-site Pauli word `(5,5)↦Y, (6,6)↦Z, (7,7)↦Y, (0,0)↦Y, (-1,-1)↦Z, (-2,-2)↦Z,
(-3,-3)↦X` with purely imaginary coefficient `i` (support size 7, odd support and 3 `σ^y` factors)
combines with a nontrivial short-word cancellation to produce a nonzero operator with vanishing
normal form that lies in `nullOps` via `mem_nullOps_of_pauliNormalForm_eq_zero_general`. -/
theorem normalForm_sevenSite_witness :
    ∃ (W₇ : Box → Option (Fin 3)) (c : (Box → Option (Fin 3)) →₀ ℂ),
      (wordSupport W₇).card = 7 ∧
      IsOmittedWord W₇ ∧
      W₇ ∈ c.support ∧
      (∀ W ∈ c.support, (wordSupport W).card ≤ 6 ∨ IsOmittedWord W) ∧
      (∀ p₀, pauliNormalForm c p₀ = 0) ∧
      c.sum (fun W z => z • word W) ≠ 0 ∧
      c.sum (fun W z => z • word W) ∈ nullOps := by
  classical
  let s₀ : Box := ⟨(5, 5), by simp [Box]⟩
  let s₁ : Box := ⟨(6, 6), by simp [Box]⟩
  let s₂ : Box := ⟨(7, 7), by simp [Box]⟩
  let s₃ : Box := ⟨(0, 0), by simp [Box]⟩
  let s₄ : Box := ⟨(-1, -1), by simp [Box]⟩
  let s₅ : Box := ⟨(-2, -2), by simp [Box]⟩
  let s₆ : Box := ⟨(-3, -3), by simp [Box]⟩
  have hbox_ne {a b : Box} (h : a.1.1 ≠ b.1.1) : a ≠ b :=
    fun heq => h (congrArg (fun x : Box => x.1.1) heq)
  have h10 : s₁ ≠ s₀ := hbox_ne (by norm_num [s₁, s₀])
  have h20 : s₂ ≠ s₀ := hbox_ne (by norm_num [s₂, s₀])
  have h21 : s₂ ≠ s₁ := hbox_ne (by norm_num [s₂, s₁])
  have h30 : s₃ ≠ s₀ := hbox_ne (by norm_num [s₃, s₀])
  have h31 : s₃ ≠ s₁ := hbox_ne (by norm_num [s₃, s₁])
  have h32 : s₃ ≠ s₂ := hbox_ne (by norm_num [s₃, s₂])
  have h40 : s₄ ≠ s₀ := hbox_ne (by norm_num [s₄, s₀])
  have h41 : s₄ ≠ s₁ := hbox_ne (by norm_num [s₄, s₁])
  have h42 : s₄ ≠ s₂ := hbox_ne (by norm_num [s₄, s₂])
  have h43 : s₄ ≠ s₃ := hbox_ne (by norm_num [s₄, s₃])
  have h50 : s₅ ≠ s₀ := hbox_ne (by norm_num [s₅, s₀])
  have h51 : s₅ ≠ s₁ := hbox_ne (by norm_num [s₅, s₁])
  have h52 : s₅ ≠ s₂ := hbox_ne (by norm_num [s₅, s₂])
  have h53 : s₅ ≠ s₃ := hbox_ne (by norm_num [s₅, s₃])
  have h54 : s₅ ≠ s₄ := hbox_ne (by norm_num [s₅, s₄])
  have h60 : s₆ ≠ s₀ := hbox_ne (by norm_num [s₆, s₀])
  have h61 : s₆ ≠ s₁ := hbox_ne (by norm_num [s₆, s₁])
  have h62 : s₆ ≠ s₂ := hbox_ne (by norm_num [s₆, s₂])
  have h63 : s₆ ≠ s₃ := hbox_ne (by norm_num [s₆, s₃])
  have h64 : s₆ ≠ s₄ := hbox_ne (by norm_num [s₆, s₄])
  have h65 : s₆ ≠ s₅ := hbox_ne (by norm_num [s₆, s₅])
  let W₇ : Box → Option (Fin 3) := fun c =>
    if c = s₀ then some 1
    else if c = s₁ then some 2
    else if c = s₂ then some 1
    else if c = s₃ then some 1
    else if c = s₄ then some 2
    else if c = s₅ then some 2
    else if c = s₆ then some 0
    else none
  have hsupp7 : wordSupport W₇ = ({s₀, s₁, s₂, s₃, s₄, s₅, s₆} : Finset Box) := by
    ext c
    simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, W₇]
    by_cases h0 : c = s₀
    · subst h0; simp
    · by_cases h1 : c = s₁
      · subst h1; simp [h10]
      · by_cases h2 : c = s₂
        · subst h2; simp [h20, h21]
        · by_cases h3 : c = s₃
          · subst h3; simp [h30, h31, h32]
          · by_cases h4 : c = s₄
            · subst h4; simp [h40, h41, h42, h43]
            · by_cases h5 : c = s₅
              · subst h5; simp [h50, h51, h52, h53, h54]
              · by_cases h6 : c = s₆
                · subst h6; simp [h60, h61, h62, h63, h64, h65]
                · simp [h0, h1, h2, h3, h4, h5, h6]
  have hcard7 : (wordSupport W₇).card = 7 := by
    rw [hsupp7]
    rw [Finset.card_insert_of_notMem (by simp [h10.symm, h20.symm, h30.symm, h40.symm, h50.symm, h60.symm])]
    rw [Finset.card_insert_of_notMem (by simp [h21.symm, h31.symm, h41.symm, h51.symm, h61.symm])]
    rw [Finset.card_insert_of_notMem (by simp [h32.symm, h42.symm, h52.symm, h62.symm])]
    rw [Finset.card_insert_of_notMem (by simp [h43.symm, h53.symm, h63.symm])]
    rw [Finset.card_insert_of_notMem (by simp [h54.symm, h64.symm])]
    rw [Finset.card_insert_of_notMem (by simp [h65.symm])]
    simp
  have homit7 : IsOmittedWord W₇ :=
    isOmittedWord_of_odd_support W₇ (by rw [hcard7]; exact ⟨3, by omega⟩)
  let c : (Box → Option (Fin 3)) →₀ ℂ := Finsupp.single W₇ Complex.I
  have hmem7 : W₇ ∈ c.support := by
    simp [c, Complex.I_ne_zero]
  have hsupp_c : ∀ W ∈ c.support, (wordSupport W).card ≤ 6 ∨ IsOmittedWord W := by
    intro W hW
    have hEq : W = W₇ := Finset.mem_singleton.mp (Finsupp.support_single_subset hW)
    exact Or.inr (hEq ▸ homit7)
  have hzero_c : ∀ p₀, pauliNormalForm c p₀ = 0 := by
    intro p₀
    unfold pauliNormalForm
    rw [Finsupp.sum_single_index (zero_mul _), fittingPairings_eq_empty_of_isOmittedWord W₇ homit7]
    simp
  have hne_c : c.sum (fun W z => z • word W) ≠ 0 := by
    dsimp only [c]
    rw [Finsupp.sum_single_index (zero_smul ℂ (word W₇))]
    intro h0
    let x : Conf Box := fun _ => true
    let y : Conf Box := fun b => !(b = s₀ ∨ b = s₂ ∨ b = s₃ ∨ b = s₆)
    have hxy := congrFun (congrFun h0 x) y
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, word] at hxy
    have hprod_ne : (∏ b : Box, (W₇ b).elim (1 : Matrix Bool Bool ℂ) pauli (x b) (y b)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro b _
      by_cases h0' : b = s₀
      · subst h0'; simp [W₇, x, y, pauli]
      · by_cases h1' : b = s₁
        · subst h1'; simp [W₇, x, y, pauli, h10, h21.symm, h31.symm, h61.symm]
        · by_cases h2' : b = s₂
          · subst h2'; simp [W₇, x, y, pauli, h20, h21]
          · by_cases h3' : b = s₃
            · subst h3'; simp [W₇, x, y, pauli, h30, h31, h32]
            · by_cases h4' : b = s₄
              · subst h4'; simp [W₇, x, y, pauli, h40, h41, h42, h43, h64.symm]
              · by_cases h5' : b = s₅
                · subst h5'; simp [W₇, x, y, pauli, h50, h51, h52, h53, h54, h65.symm]
                · by_cases h6' : b = s₆
                  · subst h6'; simp [W₇, x, y, pauli, h60, h61, h62, h63, h64, h65]
                  · simp [W₇, x, y, h0', h1', h2', h3', h4', h5', h6']
    exact (mul_ne_zero Complex.I_ne_zero hprod_ne) hxy
  exact ⟨W₇, c, hcard7, homit7, hmem7, hsupp_c, hzero_c, hne_c,
    mem_nullOps_of_pauliNormalForm_eq_zero_general c hsupp_c hzero_c⟩

end J1J2NeelLRO
