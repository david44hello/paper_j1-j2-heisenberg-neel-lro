-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Rotational invariants of Pauli words up to six sites

This module formalizes the finite-dimensional `so(3)` invariant decomposition on `(ℂ^3)^{⊗ n}`
used in the reduction from Pauli-word normal forms to `nullOps`.
-/

@[expose] public section

open Matrix Finset Complex

namespace J1J2NeelLRO

namespace SpinInvariants

/-- The space `(ℂ^3)^{⊗ n}` of complex linear combinations of Pauli words on `n` fixed sites. -/
abbrev SpinTensor (n : ℕ) := (Fin n → Fin 3) → ℂ

/-- Standard Hermitian inner product on `SpinTensor n` (conjugate-linear in the first argument). -/
def spinInner {n : ℕ} (u v : SpinTensor n) : ℂ := ∑ w, star (u w) * v w

theorem spinInner_add_left {n : ℕ} (u₁ u₂ v : SpinTensor n) :
    spinInner (u₁ + u₂) v = spinInner u₁ v + spinInner u₂ v := by
  simp [spinInner, add_mul, Finset.sum_add_distrib]

theorem spinInner_sub_left {n : ℕ} (u₁ u₂ v : SpinTensor n) :
    spinInner (u₁ - u₂) v = spinInner u₁ v - spinInner u₂ v := by
  simp [spinInner, sub_mul, Finset.sum_sub_distrib]

theorem spinInner_add_right {n : ℕ} (u v₁ v₂ : SpinTensor n) :
    spinInner u (v₁ + v₂) = spinInner u v₁ + spinInner u v₂ := by
  simp [spinInner, mul_add, Finset.sum_add_distrib]

theorem spinInner_sub_right {n : ℕ} (u v₁ v₂ : SpinTensor n) :
    spinInner u (v₁ - v₂) = spinInner u v₁ - spinInner u v₂ := by
  simp [spinInner, mul_sub, Finset.sum_sub_distrib]

theorem spinInner_smul_left {n : ℕ} (z : ℂ) (u v : SpinTensor n) :
    spinInner (z • u) v = star z * spinInner u v := by
  simp [spinInner, Finset.mul_sum, mul_assoc]

theorem spinInner_smul_right {n : ℕ} (z : ℂ) (u v : SpinTensor n) :
    spinInner u (z • v) = z * spinInner u v := by
  simp only [spinInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem spinInner_zero_left {n : ℕ} (v : SpinTensor n) : spinInner 0 v = 0 := by
  simp [spinInner]

theorem spinInner_zero_right {n : ℕ} (u : SpinTensor n) : spinInner u 0 = 0 := by
  simp [spinInner]

theorem spinInner_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SpinTensor n) (v : SpinTensor n) :
    spinInner (∑ i ∈ s, f i) v = ∑ i ∈ s, spinInner (f i) v := by
  unfold spinInner
  simp_rw [Finset.sum_apply, star_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem spinInner_sum_right {n : ℕ} {ι : Type*} (s : Finset ι) (u : SpinTensor n) (f : ι → SpinTensor n) :
    spinInner u (∑ i ∈ s, f i) = ∑ i ∈ s, spinInner u (f i) := by
  unfold spinInner
  simp_rw [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem spinInner_self_re_nonneg {n : ℕ} (u : SpinTensor n) : 0 ≤ (spinInner u u).re := by
  unfold spinInner
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun w _ => ?_
  have h : (star (u w) * u w).re = (u w).re ^ 2 + (u w).im ^ 2 := by
    simp [Complex.mul_re]; ring
  rw [h]
  positivity

theorem spinInner_self_eq_zero {n : ℕ} {u : SpinTensor n} : spinInner u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hre : (spinInner u u).re = 0 := by rw [h]; simp
    unfold spinInner at hre
    rw [Complex.re_sum] at hre
    have hterm : ∀ w : Fin n → Fin 3, (star (u w) * u w).re = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => by
        have h1 : (star (u w) * u w).re = (u w).re ^ 2 + (u w).im ^ 2 := by
          simp [Complex.mul_re]; ring
        rw [h1]; positivity).mp hre
      exact fun w => hall w (Finset.mem_univ w)
    funext w
    have hw := hterm w
    have h1 : (star (u w) * u w).re = (u w).re ^ 2 + (u w).im ^ 2 := by
      simp [Complex.mul_re]; ring
    rw [h1] at hw
    have hre0 : (u w).re = 0 := by nlinarith [sq_nonneg (u w).re, sq_nonneg (u w).im]
    have him0 : (u w).im = 0 := by nlinarith [sq_nonneg (u w).re, sq_nonneg (u w).im]
    exact Complex.ext hre0 him0
  · rintro rfl
    exact spinInner_zero_left 0

theorem spinInner_conj_symm {n : ℕ} (u v : SpinTensor n) :
    star (spinInner u v) = spinInner v u := by
  simp only [spinInner, star_sum, star_mul', star_star, mul_comm]

private theorem complex_eq_zero_of_eq_neg {z : ℂ} (h : z = -z) : z = 0 := by
  have h2 : (2 : ℂ) * z = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Standard basis vector of `SpinTensor n` for a single Pauli axis assignment `w`. -/
def basisVec {n : ℕ} (w : Fin n → Fin 3) : SpinTensor n :=
  fun u => if u = w then 1 else 0

theorem spinInner_basisVec_right {n : ℕ} (u : SpinTensor n) (w : Fin n → Fin 3) :
    spinInner u (basisVec w) = star (u w) := by
  simp [spinInner, basisVec]

theorem spinInner_basisVec_left {n : ℕ} (w : Fin n → Fin 3) (v : SpinTensor n) :
    spinInner (basisVec w) v = v w := by
  simp [spinInner, basisVec]

/-- The three Hermitian `3 × 3` spin-1 generators `J_0, J_1, J_2` of `so(3)`:
`[S^c, σ^a] = ∑_b (genMat c b a) • σ^b`. -/
def genMat : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => !![0, 0, 0; 0, 0, -I; 0, I, 0]
  | 1 => !![0, 0, I; 0, 0, 0; -I, 0, 0]
  | 2 => !![0, -I, 0; I, 0, 0; 0, 0, 0]

theorem genMat_conjTranspose (c : Fin 3) : (genMat c)ᴴ = genMat c := by
  fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [genMat]

theorem genMat_transpose (c : Fin 3) : (genMat c)ᵀ = -genMat c := by
  fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [genMat]

theorem genMat_comm_01 : genMat 0 * genMat 1 - genMat 1 * genMat 0 = I • genMat 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [genMat]

theorem genMat_comm_12 : genMat 1 * genMat 2 - genMat 2 * genMat 1 = I • genMat 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [genMat]

theorem genMat_comm_20 : genMat 2 * genMat 0 - genMat 0 * genMat 2 = I • genMat 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [genMat]

/-- Single-site action of a `3 × 3` matrix `M` on slot `k` of `SpinTensor n`. -/
def siteAct {n : ℕ} (k : Fin n) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    SpinTensor n →ₗ[ℂ] SpinTensor n where
  toFun v w := ∑ a : Fin 3, M (w k) a * v (Function.update w k a)
  map_add' u v := by
    funext w
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' z v := by
    funext w
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem siteAct_comp_same {n : ℕ} (k : Fin n) (M N : Matrix (Fin 3) (Fin 3) ℂ) :
    siteAct k M ∘ₗ siteAct k N = siteAct k (M * N) := by
  refine LinearMap.ext fun v => funext fun w => ?_
  simp only [LinearMap.comp_apply, siteAct, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply]
  trans ∑ a : Fin 3, ∑ b : Fin 3, M (w k) a * (N a b * v (Function.update w k b))
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Function.update_self, Function.update_idem]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring

theorem siteAct_comm_ne {n : ℕ} {k l : Fin n} (hkl : k ≠ l) (M N : Matrix (Fin 3) (Fin 3) ℂ) :
    siteAct k M ∘ₗ siteAct l N = siteAct l N ∘ₗ siteAct k M := by
  refine LinearMap.ext fun v => funext fun w => ?_
  simp only [LinearMap.comp_apply, siteAct, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Function.update_of_ne hkl.symm, Function.update_of_ne hkl, Function.update_comm hkl]
  ring

theorem siteAct_add {n : ℕ} (k : Fin n) (M N : Matrix (Fin 3) (Fin 3) ℂ) :
    siteAct k (M + N) = siteAct k M + siteAct k N := by
  refine LinearMap.ext fun v => funext fun w => ?_
  simp [siteAct, add_mul, Finset.sum_add_distrib]

theorem siteAct_sub {n : ℕ} (k : Fin n) (M N : Matrix (Fin 3) (Fin 3) ℂ) :
    siteAct k (M - N) = siteAct k M - siteAct k N := by
  refine LinearMap.ext fun v => funext fun w => ?_
  simp [siteAct, sub_mul, Finset.sum_sub_distrib]

theorem siteAct_smul {n : ℕ} (k : Fin n) (z : ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    siteAct k (z • M) = z • siteAct k M := by
  refine LinearMap.ext fun v => funext fun w => ?_
  simp only [siteAct, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, smul_eq_mul,
    LinearMap.smul_apply, Pi.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem spinInner_siteAct {n : ℕ} (k : Fin n) (M : Matrix (Fin 3) (Fin 3) ℂ) (u v : SpinTensor n) :
    spinInner u (siteAct k M v) = spinInner (siteAct k Mᴴ u) v := by
  classical
  let e : (Fin n → Fin 3) × Fin 3 ≃ (Fin n → Fin 3) × Fin 3 :=
    { toFun := fun p => (Function.update p.1 k p.2, p.1 k)
      invFun := fun p => (Function.update p.1 k p.2, p.1 k)
      left_inv := fun ⟨w, a⟩ => by
        ext j
        · by_cases hj : j = k
          · subst hj; simp
          · simp [hj]
        · simp
      right_inv := fun ⟨w, a⟩ => by
        ext j
        · by_cases hj : j = k
          · subst hj; simp
          · simp [hj]
        · simp }
  unfold spinInner
  simp only [siteAct, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, star_sum, Finset.sum_mul]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun ⟨w, a⟩ _ => ?_
  simp only [e, Equiv.coe_fn_mk, Function.update_self, Function.update_idem, Function.update_eq_self,
    star_mul', Matrix.conjTranspose_apply, star_star]
  ring

/-- The total `so(3)` generator `L_c = ∑_k J_c^{(k)}` on `(ℂ^3)^{⊗ n}`. -/
def genL {n : ℕ} (c : Fin 3) : SpinTensor n →ₗ[ℂ] SpinTensor n :=
  ∑ k : Fin n, siteAct k (genMat c)

theorem spinInner_genL {n : ℕ} (c : Fin 3) (u v : SpinTensor n) :
    spinInner u (genL c v) = spinInner (genL c u) v := by
  simp only [genL, LinearMap.sum_apply, spinInner_sum_left, spinInner_sum_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [spinInner_siteAct, genMat_conjTranspose]

private theorem sum_siteAct_comm {n : ℕ} (M N : Matrix (Fin 3) (Fin 3) ℂ) :
    (∑ k : Fin n, siteAct k M) ∘ₗ (∑ l : Fin n, siteAct l N) -
      (∑ l : Fin n, siteAct l N) ∘ₗ (∑ k : Fin n, siteAct k M) =
        ∑ k : Fin n, siteAct k (M * N - N * M) := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun x d => siteAct d N (siteAct x M v))]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · have h1 := congrArg (fun f : SpinTensor n →ₗ[ℂ] SpinTensor n => f v) (siteAct_comp_same k M N)
    have h2 := congrArg (fun f : SpinTensor n →ₗ[ℂ] SpinTensor n => f v) (siteAct_comp_same k N M)
    have h3 := congrArg (fun f : SpinTensor n →ₗ[ℂ] SpinTensor n => f v) (siteAct_sub k (M * N) (N * M))
    simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h1 h2 h3
    rw [h1, h2, ← h3]
  · intro l _ hlk
    have h := congrArg (fun f : SpinTensor n →ₗ[ℂ] SpinTensor n => f v) (siteAct_comm_ne hlk M N)
    simp only [LinearMap.comp_apply] at h
    rw [h, sub_self]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

theorem genL_comm_01 {n : ℕ} :
    genL (n := n) 0 ∘ₗ genL 1 - genL 1 ∘ₗ genL 0 = I • genL 2 := by
  simp only [genL, sum_siteAct_comm, genMat_comm_01, siteAct_smul, Finset.smul_sum]

theorem genL_comm_12 {n : ℕ} :
    genL (n := n) 1 ∘ₗ genL 2 - genL 2 ∘ₗ genL 1 = I • genL 0 := by
  simp only [genL, sum_siteAct_comm, genMat_comm_12, siteAct_smul, Finset.smul_sum]

theorem genL_comm_20 {n : ℕ} :
    genL (n := n) 2 ∘ₗ genL 0 - genL 0 ∘ₗ genL 2 = I • genL 1 := by
  simp only [genL, sum_siteAct_comm, genMat_comm_20, siteAct_smul, Finset.smul_sum]

/-- The invariant subspace `V^{inv} = ⋂_c ker(L_c)`. -/
def invSpace (n : ℕ) : Submodule ℂ (SpinTensor n) :=
  LinearMap.ker (genL (n := n) 0) ⊓ LinearMap.ker (genL (n := n) 1) ⊓ LinearMap.ker (genL (n := n) 2)

/-- The commutator subspace `∑_c range(L_c)`. -/
def commSpace (n : ℕ) : Submodule ℂ (SpinTensor n) :=
  LinearMap.range (genL (n := n) 0) ⊔ LinearMap.range (genL (n := n) 1) ⊔ LinearMap.range (genL (n := n) 2)

theorem mem_invSpace_iff {n : ℕ} {v : SpinTensor n} :
    v ∈ invSpace n ↔ genL 0 v = 0 ∧ genL 1 v = 0 ∧ genL 2 v = 0 := by
  simp [invSpace, and_assoc]

theorem spinInner_eq_zero_of_inv_comm {n : ℕ} {u v : SpinTensor n}
    (hu : u ∈ invSpace n) (hv : v ∈ commSpace n) : spinInner u v = 0 := by
  rw [mem_invSpace_iff] at hu
  rcases Submodule.mem_sup.mp hv with ⟨v₀₁, hv₀₁, v₂, hv₂, rfl⟩
  rw [spinInner_add_right]
  have h2 : spinInner u v₂ = 0 := by
    rcases hv₂ with ⟨x, rfl⟩
    rw [spinInner_genL, hu.2.2, spinInner_zero_left]
  rcases Submodule.mem_sup.mp hv₀₁ with ⟨v₀, hv₀, v₁, hv₁, rfl⟩
  rw [spinInner_add_right]
  have h0 : spinInner u v₀ = 0 := by
    rcases hv₀ with ⟨x, rfl⟩
    rw [spinInner_genL, hu.1, spinInner_zero_left]
  have h1 : spinInner u v₁ = 0 := by
    rcases hv₁ with ⟨x, rfl⟩
    rw [spinInner_genL, hu.2.1, spinInner_zero_left]
  rw [h0, h1, h2, add_zero, add_zero]

/-- The orthogonal complement of a subspace with respect to `spinInner`. -/
def spinOrtho {n : ℕ} (S : Submodule ℂ (SpinTensor n)) : Submodule ℂ (SpinTensor n) where
  carrier := {u | ∀ v ∈ S, spinInner v u = 0}
  zero_mem' := fun _ _ => spinInner_zero_right _
  add_mem' := fun hu₁ hu₂ v hv => by rw [spinInner_add_right, hu₁ v hv, hu₂ v hv, add_zero]
  smul_mem' := fun z u hu v hv => by rw [spinInner_smul_right, hu v hv, mul_zero]

theorem inf_spinOrtho_eq_bot {n : ℕ} (S : Submodule ℂ (SpinTensor n)) :
    S ⊓ spinOrtho S = ⊥ := by
  rw [eq_bot_iff]
  intro u ⟨huS, huO⟩
  exact (Submodule.mem_bot ℂ).2 (spinInner_self_eq_zero.mp (huO u huS))

theorem sup_spinOrtho_eq_top {n : ℕ} (S : Submodule ℂ (SpinTensor n)) :
    S ⊔ spinOrtho S = ⊤ := by
  let b := Module.finBasis ℂ S
  let ψ : SpinTensor n →ₗ[ℂ] (Fin (Module.finrank ℂ S) → ℂ) :=
    { toFun := fun u i => spinInner (b i).1 u
      map_add' := fun u₁ u₂ => funext fun i => spinInner_add_right (b i).1 u₁ u₂
      map_smul' := fun z u => funext fun i => spinInner_smul_right z (b i).1 u }
  have hker : LinearMap.ker ψ ≤ spinOrtho S := by
    intro u hu v hv
    have hlin : (⟨v, hv⟩ : S) = ∑ i, b.repr ⟨v, hv⟩ i • b i := (b.sum_repr ⟨v, hv⟩).symm
    have hv_eq : v = ∑ i, b.repr ⟨v, hv⟩ i • (b i).1 := by
      have h1 := congrArg Subtype.val hlin
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
    rw [hv_eq, spinInner_sum_left]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [spinInner_smul_left]
    have hi : spinInner (b i).1 u = 0 := congrFun hu i
    rw [hi, mul_zero]
  have hrank := LinearMap.finrank_range_add_finrank_ker ψ
  have hrange : Module.finrank ℂ (LinearMap.range ψ) ≤ Module.finrank ℂ S := by
    calc Module.finrank ℂ (LinearMap.range ψ)
        ≤ Module.finrank ℂ (Fin (Module.finrank ℂ S) → ℂ) := Submodule.finrank_le _
      _ = Module.finrank ℂ S := Module.finrank_fin_fun ℂ
  have hker_le : Module.finrank ℂ (LinearMap.ker ψ) ≤ Module.finrank ℂ (spinOrtho S) :=
    Submodule.finrank_mono hker
  have hdim : Module.finrank ℂ (↥(S ⊔ spinOrtho S)) + Module.finrank ℂ (↥(S ⊓ spinOrtho S)) =
      Module.finrank ℂ S + Module.finrank ℂ (spinOrtho S) :=
    Submodule.finrank_sup_add_finrank_inf_eq S (spinOrtho S)
  rw [inf_spinOrtho_eq_bot, finrank_bot, add_zero] at hdim
  have hge : Module.finrank ℂ (SpinTensor n) ≤ Module.finrank ℂ (↥(S ⊔ spinOrtho S)) := by omega
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hge)

theorem finrank_add_finrank_spinOrtho {n : ℕ} (S : Submodule ℂ (SpinTensor n)) :
    Module.finrank ℂ S + Module.finrank ℂ (spinOrtho S) = Module.finrank ℂ (SpinTensor n) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq S (spinOrtho S)
  rw [sup_spinOrtho_eq_top, inf_spinOrtho_eq_bot, finrank_top, finrank_bot, add_zero] at h
  exact h.symm

theorem spinOrtho_commSpace_eq_invSpace (n : ℕ) : spinOrtho (commSpace n) = invSpace n := by
  apply le_antisymm
  · intro u hu
    rw [mem_invSpace_iff]
    have hker (c : Fin 3) (hsub : LinearMap.range (genL (n := n) c) ≤ commSpace n) : genL c u = 0 := by
      have h0 : spinInner (genL c (genL c u)) u = 0 := hu (genL c (genL c u)) (hsub ⟨genL c u, rfl⟩)
      rw [← spinInner_genL] at h0
      exact spinInner_self_eq_zero.mp h0
    exact ⟨hker 0 (le_sup_of_le_left le_sup_left), hker 1 (le_sup_of_le_left le_sup_right),
      hker 2 le_sup_right⟩
  · intro u hu v hv
    have h := spinInner_eq_zero_of_inv_comm hu hv
    rw [← spinInner_conj_symm, h, star_zero]

theorem spinOrtho_invSpace_eq_commSpace (n : ℕ) : spinOrtho (invSpace n) = commSpace n := by
  have hle : commSpace n ≤ spinOrtho (invSpace n) := fun v hv u hu =>
    spinInner_eq_zero_of_inv_comm hu hv
  have h1 := finrank_add_finrank_spinOrtho (commSpace n)
  rw [spinOrtho_commSpace_eq_invSpace] at h1
  have h2 := finrank_add_finrank_spinOrtho (invSpace n)
  have heq : Module.finrank ℂ (commSpace n) = Module.finrank ℂ (spinOrtho (invSpace n)) := by omega
  exact (Submodule.eq_of_le_of_finrank_eq hle heq).symm

/-- Key orthogonality test: if `v` has the same inner products with all `so(3)`-invariant vectors as
`u`, then `v - u` lies in the commutator subspace `commSpace n`. -/
theorem sub_mem_commSpace_of_spinInner_invSpace {n : ℕ} {u v : SpinTensor n}
    (h : ∀ x ∈ invSpace n, spinInner x v = spinInner x u) : v - u ∈ commSpace n := by
  rw [← spinOrtho_invSpace_eq_commSpace]
  intro x hx
  rw [spinInner_sub_right, h x hx, sub_self]

/-! ### Diagonalizing `L_2` and the parity/odd-word vanishing -/

/-- Tensor-product action `M^{⊗ n}` of a `3 × 3` matrix `M` on `SpinTensor n`. -/
def tensorAct {n : ℕ} (M : Matrix (Fin 3) (Fin 3) ℂ) : SpinTensor n →ₗ[ℂ] SpinTensor n where
  toFun v w := ∑ u : Fin n → Fin 3, (∏ k : Fin n, M (w k) (u k)) * v u
  map_add' u v := by
    funext w
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' z v := by
    funext w
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem tensorAct_one {n : ℕ} : tensorAct (n := n) 1 = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun w => ?_
  simp only [tensorAct, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
  rw [Finset.sum_eq_single w]
  · simp [Matrix.one_apply]
  · intro u _ hu
    have hex : ∃ k, w k ≠ u k := by
      by_contra hall
      push Not at hall
      exact hu (funext hall).symm
    rcases hex with ⟨k, hk⟩
    have hprod : (∏ j : Fin n, (1 : Matrix (Fin 3) (Fin 3) ℂ) (w j) (u j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Matrix.one_apply, hk])
    rw [hprod, zero_mul]
  · intro hw; exact (hw (Finset.mem_univ w)).elim

theorem tensorAct_comp {n : ℕ} (M N : Matrix (Fin 3) (Fin 3) ℂ) :
    tensorAct (n := n) M ∘ₗ tensorAct N = tensorAct (M * N) := by
  refine LinearMap.ext fun v => funext fun w => ?_
  simp only [LinearMap.comp_apply, tensorAct, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply]
  calc ∑ u : Fin n → Fin 3, (∏ k, M (w k) (u k)) *
        (∑ t : Fin n → Fin 3, (∏ k, N (u k) (t k)) * v t)
      = ∑ t : Fin n → Fin 3, (∑ u : Fin n → Fin 3, ∏ k, M (w k) (u k) * N (u k) (t k)) * v t := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← mul_assoc, ← Finset.prod_mul_distrib]
    _ = ∑ t : Fin n → Fin 3, (∏ k, ∑ a : Fin 3, M (w k) a * N a (t k)) * v t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        rw [Fintype.prod_sum]

theorem siteAct_comp_tensorAct {n : ℕ} (k : Fin n) (A M : Matrix (Fin 3) (Fin 3) ℂ)
    (d : Fin 3 → ℂ) (hAM : ∀ i j, (A * M) i j = M i j * d j) :
    siteAct k A ∘ₗ tensorAct M =
      tensorAct M ∘ₗ (LinearMap.mk
        ⟨fun v u => d (u k) * v u, fun v₁ v₂ => by funext u; simp [mul_add]⟩
        (fun z v => by funext u; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)) := by
  classical
  refine LinearMap.ext fun v => funext fun w => ?_
  simp only [LinearMap.comp_apply, siteAct, tensorAct, LinearMap.coe_mk, AddHom.coe_mk]
  calc ∑ a : Fin 3, A (w k) a *
        (∑ u : Fin n → Fin 3, (∏ j : Fin n, M (Function.update w k a j) (u j)) * v u)
      = ∑ u : Fin n → Fin 3,
          (∑ a : Fin 3, A (w k) a * M a (u k)) *
          (∏ j ∈ Finset.univ.erase k, M (w j) (u j)) * v u := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsplit : (∏ j : Fin n, M (Function.update w k a j) (u j)) =
            M a (u k) * ∏ j ∈ Finset.univ.erase k, M (w j) (u j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          simp only [Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hsplit]
        ring
    _ = ∑ u : Fin n → Fin 3, (∏ j : Fin n, M (w j) (u j)) * (d (u k) * v u) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hmul : (∑ a : Fin 3, A (w k) a * M a (u k)) = M (w k) (u k) * d (u k) := by
          simpa [Matrix.mul_apply] using hAM (w k) (u k)
        rw [hmul, ← Finset.mul_prod_erase Finset.univ (fun j => M (w j) (u j)) (Finset.mem_univ k)]
        ring

/-- Diagonalizing matrix for `genMat 2` with eigenvalues `-1, 0, +1` on columns `0, 1, 2`. -/
def eigMat2 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 1; -I, 0, I; 0, 1, 0]

noncomputable def eigMat2Inv : Matrix (Fin 3) (Fin 3) ℂ := !![1 / 2, I / 2, 0; 0, 0, 1; 1 / 2, -I / 2, 0]

theorem eigMat2_mul_inv : eigMat2 * eigMat2Inv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [eigMat2, eigMat2Inv, Matrix.mul_apply, Fin.sum_univ_three]; try ring_nf; try norm_num)

theorem eigMat2Inv_mul : eigMat2Inv * eigMat2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [eigMat2, eigMat2Inv, Matrix.mul_apply, Fin.sum_univ_three]; try ring_nf; try norm_num)

/-- Integer weight `-1, 0, +1` of a `Fin 3` index. -/
def weightInt : Fin 3 → ℤ
  | 0 => -1
  | 1 => 0
  | 2 => 1

theorem genMat2_mul_eigMat2 (i j : Fin 3) :
    (genMat 2 * eigMat2) i j = eigMat2 i j * (weightInt j : ℂ) := by
  fin_cases i <;> fin_cases j <;>
    simp [genMat, eigMat2, weightInt, Matrix.mul_apply, Fin.sum_univ_three]

/-- Linear equivalence on `SpinTensor n` diagonalizing `genL 2`. -/
noncomputable def eigEquiv2 (n : ℕ) : SpinTensor n ≃ₗ[ℂ] SpinTensor n :=
  LinearEquiv.ofLinear (tensorAct eigMat2) (tensorAct eigMat2Inv)
    (by rw [tensorAct_comp, eigMat2_mul_inv, tensorAct_one])
    (by rw [tensorAct_comp, eigMat2Inv_mul, tensorAct_one])

/-- Total weight `∑_k weightInt (m k)` of a weight configuration `m : Fin n → Fin 3`. -/
def totalWeight {n : ℕ} (m : Fin n → Fin 3) : ℤ := ∑ k : Fin n, weightInt (m k)

/-- Diagonal weight operator on `SpinTensor n`. -/
def diagWeight (n : ℕ) : SpinTensor n →ₗ[ℂ] SpinTensor n where
  toFun v m := (totalWeight m : ℂ) * v m
  map_add' u v := by funext m; simp [mul_add]
  map_smul' z v := by funext m; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private theorem genL_comp_tensorAct {n : ℕ} (c : Fin 3) (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hGM : ∀ i j, (genMat c * M) i j = M i j * (weightInt j : ℂ)) :
    genL (n := n) c ∘ₗ tensorAct M = tensorAct M ∘ₗ diagWeight n := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, genL, LinearMap.sum_apply]
  have hterm (k : Fin n) : siteAct k (genMat c) (tensorAct M v) =
      tensorAct M (fun u => (weightInt (u k) : ℂ) * v u) := by
    have h := congrArg (fun f : SpinTensor n →ₗ[ℂ] SpinTensor n => f v)
      (siteAct_comp_tensorAct k (genMat c) M (fun j => (weightInt j : ℂ)) hGM)
    exact h
  simp_rw [hterm, ← map_sum]
  congr 1
  funext m
  simp [diagWeight, totalWeight, Finset.sum_mul]

theorem genL2_comp_eigEquiv2 (n : ℕ) :
    genL (n := n) 2 ∘ₗ (eigEquiv2 n).toLinearMap =
      (eigEquiv2 n).toLinearMap ∘ₗ diagWeight n :=
  genL_comp_tensorAct 2 eigMat2 genMat2_mul_eigMat2

/-- Number of weight tuples of length `n` with total weight `k`. -/
def weightCount (n : ℕ) (k : ℤ) : ℕ :=
  (Finset.univ.filter fun m : Fin n → Fin 3 => totalWeight m = k).card

theorem weightCount_zero (k : ℤ) : weightCount 0 k = if k = 0 then 1 else 0 := by
  unfold weightCount totalWeight
  by_cases hk : k = 0
  · subst hk
    simp
  · simp [hk, Ne.symm hk]

theorem weightCount_succ (n : ℕ) (k : ℤ) :
    weightCount (n + 1) k = weightCount n (k + 1) + weightCount n k + weightCount n (k - 1) := by
  classical
  let e : (Fin (n + 1) → Fin 3) ≃ Fin 3 × (Fin n → Fin 3) :=
    { toFun := fun m => (m 0, Fin.tail m)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun m => by funext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.tail]
      right_inv := fun ⟨a, t⟩ => by ext <;> simp [Fin.tail] }
  have htot (a : Fin 3) (t : Fin n → Fin 3) :
      totalWeight (Fin.cons a t) = weightInt a + totalWeight t := by
    unfold totalWeight
    rw [Fin.sum_univ_succ]
    simp
  have hcard : weightCount (n + 1) k =
      ((Finset.univ : Finset (Fin 3 × (Fin n → Fin 3))).filter fun p =>
        weightInt p.1 + totalWeight p.2 = k).card := by
    unfold weightCount
    refine Finset.card_bij (fun m _ => e m) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      have h1 : Fin.cons (m 0) (Fin.tail m) = m := e.left_inv m
      change weightInt (m 0) + totalWeight (Fin.tail m) = k
      rw [← htot, h1]
      exact hm
    · intro m₁ _ m₂ _ h; exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [e, htot] using hp
  rw [hcard]
  let S (a : Fin 3) : Finset (Fin 3 × (Fin n → Fin 3)) :=
    Finset.univ.filter fun p => p.1 = a ∧ weightInt a + totalWeight p.2 = k
  have hunion : (Finset.univ.filter fun p : Fin 3 × (Fin n → Fin 3) =>
      weightInt p.1 + totalWeight p.2 = k) = S 0 ∪ S 1 ∪ S 2 := by
    ext ⟨a, t⟩
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases a <;> simp
  have hd01 : Disjoint (S 0) (S 1) := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by simp [h0.1] at h1
  have hd02 : Disjoint (S 0) (S 2) := Finset.disjoint_filter.mpr fun _ _ h0 h2 => by simp [h0.1] at h2
  have hd12 : Disjoint (S 1) (S 2) := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1.1] at h2
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
    Finset.card_union_of_disjoint hd01]
  have hSa (a : Fin 3) : (S a).card = weightCount n (k - weightInt a) := by
    unfold weightCount
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      omega
    · intro ⟨a₁, t₁⟩ h₁ ⟨a₂, t₂⟩ h₂ ht
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext (h₁.1.trans h₂.1.symm) ht
    · intro t ht
      refine ⟨(a, t), ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      omega
  rw [hSa 0, hSa 1, hSa 2]
  simp [weightInt]

private theorem weightCount_eval :
    (weightCount 0 0 - weightCount 0 1 = 1) ∧
    (weightCount 2 0 - weightCount 2 1 = 1) ∧
    (weightCount 4 0 - weightCount 4 1 = 3) ∧
    (weightCount 6 0 - weightCount 6 1 = 15) := by
  simp only [weightCount_succ, weightCount_zero]
  norm_num

/-- Weight subspace `M_k = ker(L_2 - k I)`. -/
def weightSpace (n : ℕ) (k : ℤ) : Submodule ℂ (SpinTensor n) :=
  LinearMap.ker (genL (n := n) 2 - (k : ℂ) • LinearMap.id)

theorem mem_weightSpace_iff {n : ℕ} {k : ℤ} {v : SpinTensor n} :
    v ∈ weightSpace n k ↔ genL 2 v = (k : ℂ) • v := by
  simp [weightSpace, sub_eq_zero]

theorem finrank_weightSpace (n : ℕ) (k : ℤ) :
    Module.finrank ℂ (weightSpace n k) = weightCount n k := by
  let S : Finset (Fin n → Fin 3) := Finset.univ.filter fun m => totalWeight m = k
  let D : Submodule ℂ (SpinTensor n) := LinearMap.ker (diagWeight n - (k : ℂ) • LinearMap.id)
  have hD_mem (v : SpinTensor n) : v ∈ D ↔ ∀ m : Fin n → Fin 3, totalWeight m ≠ k → v m = 0 := by
    simp only [D, LinearMap.mem_ker, LinearMap.sub_apply, diagWeight, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply]
    constructor
    · intro hv m hmk
      have hm := congrFun hv m
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hm
      have hne : ((totalWeight m : ℂ) - (k : ℂ)) ≠ 0 := by
        intro h0
        exact hmk (Int.cast_injective (sub_eq_zero.mp h0))
      have hfac : ((totalWeight m : ℂ) - (k : ℂ)) * v m = 0 := by linear_combination hm
      exact (mul_eq_zero.mp hfac).resolve_left hne
    · intro hv
      funext m
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      by_cases hmk : totalWeight m = k
      · rw [hmk, sub_self]
      · rw [hv m hmk, mul_zero, mul_zero, sub_self]
  have hD_rank : Module.finrank ℂ D = weightCount n k := by
    let e : D ≃ₗ[ℂ] (S → ℂ) :=
      { toFun := fun v m => v.1 m.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨fun m => if hm : m ∈ S then f ⟨m, hm⟩ else 0, by
          rw [hD_mem]
          intro m hmk
          have hnot : m ∉ S := by simp [S, hmk]
          simp [hnot]⟩
        left_inv := fun v => by
          apply Subtype.ext
          funext m
          by_cases hm : m ∈ S
          · simp [hm]
          · have hmk : totalWeight m ≠ k := by simpa [S] using hm
            simp [hm, (hD_mem v.1).mp v.2 m hmk]
        right_inv := fun f => by
          funext ⟨m, hm⟩
          simp [hm] }
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    rfl
  have hmap : D.map (eigEquiv2 n).toLinearMap = weightSpace n k := by
    ext u
    simp only [Submodule.mem_map, D, weightSpace, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hcomp := congrArg (fun f : SpinTensor n →ₗ[ℂ] SpinTensor n => f v) (genL2_comp_eigEquiv2 n)
      simp only [LinearMap.comp_apply] at hcomp
      rw [hcomp, hv, map_smul]
    · intro hu
      refine ⟨(eigEquiv2 n).symm u, ?_, (eigEquiv2 n).apply_symm_apply u⟩
      apply (eigEquiv2 n).injective
      have hcomp := congrArg (fun f : SpinTensor n →ₗ[ℂ] SpinTensor n => f ((eigEquiv2 n).symm u))
        (genL2_comp_eigEquiv2 n)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at hcomp
      rw [← hcomp, hu, map_smul]
      simp
  have hfin : Module.finrank ℂ (D.map (eigEquiv2 n).toLinearMap) = Module.finrank ℂ D :=
    LinearEquiv.finrank_eq ((eigEquiv2 n).submoduleMap D).symm
  rw [← hmap, hfin, hD_rank]

/-! ### Raising and lowering operators: `finrank (invSpace n) = weightCount n 0 - weightCount n 1` -/

/-- Raising operator `E = L_0 + i L_1`. -/
def opE (n : ℕ) : SpinTensor n →ₗ[ℂ] SpinTensor n := genL 0 + I • genL 1

/-- Lowering operator `F = L_0 - i L_1`. -/
def opF (n : ℕ) : SpinTensor n →ₗ[ℂ] SpinTensor n := genL 0 - I • genL 1

theorem spinInner_opE {n : ℕ} (u v : SpinTensor n) :
    spinInner u (opE n v) = spinInner (opF n u) v := by
  simp only [opE, opF, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    spinInner_add_right, spinInner_sub_left, spinInner_smul_right, spinInner_smul_left,
    spinInner_genL, Complex.star_def, Complex.conj_I]
  ring

theorem spinInner_opF {n : ℕ} (u v : SpinTensor n) :
    spinInner u (opF n v) = spinInner (opE n u) v := by
  rw [← spinInner_conj_symm, ← spinInner_opE, spinInner_conj_symm]

theorem opE_comm_opF (n : ℕ) :
    opE n ∘ₗ opF n - opF n ∘ₗ opE n = (2 : ℂ) • genL 2 := by
  refine LinearMap.ext fun v => funext fun w => ?_
  have h01 := congrFun (congrArg (fun f : SpinTensor n →ₗ[ℂ] SpinTensor n => f v) (genL_comm_01 (n := n))) w
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at h01
  simp only [opE, opF, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, map_sub, map_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination -(2 * I) * h01 - 2 * Complex.I_sq * (genL 2 v w)

theorem genL2_comm_opE (n : ℕ) :
    genL (n := n) 2 ∘ₗ opE n - opE n ∘ₗ genL 2 = opE n := by
  refine LinearMap.ext fun v => funext fun w => ?_
  have h12 := congrFun (congrArg (fun f : SpinTensor n →ₗ[ℂ] SpinTensor n => f v) (genL_comm_12 (n := n))) w
  have h20 := congrFun (congrArg (fun f : SpinTensor n →ₗ[ℂ] SpinTensor n => f v) (genL_comm_20 (n := n))) w
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at h12 h20
  simp only [opE, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination h20 - I * h12 - Complex.I_sq * (genL 0 v w)

theorem genL2_comm_opF (n : ℕ) :
    genL (n := n) 2 ∘ₗ opF n - opF n ∘ₗ genL 2 = -opF n := by
  refine LinearMap.ext fun v => funext fun w => ?_
  have h12 := congrFun (congrArg (fun f : SpinTensor n →ₗ[ℂ] SpinTensor n => f v) (genL_comm_12 (n := n))) w
  have h20 := congrFun (congrArg (fun f : SpinTensor n →ₗ[ℂ] SpinTensor n => f v) (genL_comm_20 (n := n))) w
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at h12 h20
  simp only [opF, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, map_sub, map_smul, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination h20 + I * h12 + Complex.I_sq * (genL 0 v w)

theorem opE_mem_weightSpace {n : ℕ} {k : ℤ} {v : SpinTensor n} (hv : v ∈ weightSpace n k) :
    opE n v ∈ weightSpace n (k + 1) := by
  rw [mem_weightSpace_iff] at hv ⊢
  have h := congrArg (fun f : SpinTensor n →ₗ[ℂ] SpinTensor n => f v) (genL2_comm_opE n)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h
  rw [hv, map_smul] at h
  have h1 : genL 2 (opE n v) = (k : ℂ) • opE n v + opE n v := eq_add_of_sub_eq' h
  rw [h1, Int.cast_add, Int.cast_one, add_smul, one_smul]

theorem opF_mem_weightSpace {n : ℕ} {k : ℤ} {v : SpinTensor n} (hv : v ∈ weightSpace n k) :
    opF n v ∈ weightSpace n (k - 1) := by
  rw [mem_weightSpace_iff] at hv ⊢
  have h := congrArg (fun f : SpinTensor n →ₗ[ℂ] SpinTensor n => f v) (genL2_comm_opF n)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at h
  rw [hv, map_smul] at h
  have h1 : genL 2 (opF n v) = (k : ℂ) • opF n v - opF n v := by
    have := eq_add_of_sub_eq h
    simpa [sub_eq_add_neg, add_comm] using this
  rw [h1, Int.cast_sub, Int.cast_one, sub_smul, one_smul]

theorem spinInner_opF_self {n : ℕ} {k : ℤ} {v : SpinTensor n} (hv : v ∈ weightSpace n k) :
    spinInner (opF n v) (opF n v) = spinInner (opE n v) (opE n v) + (2 * k : ℂ) * spinInner v v := by
  rw [mem_weightSpace_iff] at hv
  have hcomm := congrArg (fun f : SpinTensor n →ₗ[ℂ] SpinTensor n => f v) (opE_comm_opF n)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hcomm
  have hEF : opE n (opF n v) = opF n (opE n v) + (2 : ℂ) • ((k : ℂ) • v) := by
    rw [← hv]
    have h1 := eq_add_of_sub_eq hcomm
    simpa [add_comm] using h1
  calc spinInner (opF n v) (opF n v)
      = spinInner v (opE n (opF n v)) := (spinInner_opE v (opF n v)).symm
    _ = spinInner v (opF n (opE n v)) + spinInner v ((2 : ℂ) • ((k : ℂ) • v)) := by
        rw [hEF, spinInner_add_right]
    _ = spinInner (opE n v) (opE n v) + (2 * k : ℂ) * spinInner v v := by
        rw [spinInner_opF, spinInner_smul_right, spinInner_smul_right]
        ring

theorem opF_injective_on_weightSpace_one (n : ℕ) {v : SpinTensor n}
    (hv : v ∈ weightSpace n 1) (hFv : opF n v = 0) : v = 0 := by
  have h := spinInner_opF_self hv
  rw [hFv, spinInner_zero_left] at h
  have hre := congrArg Complex.re h
  simp only [Complex.zero_re, Complex.add_re, Int.cast_one, mul_one, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre
  have hE0 := spinInner_self_re_nonneg (opE n v)
  have hv0 := spinInner_self_re_nonneg v
  have hv_re : (spinInner v v).re = 0 := by linarith
  have hv_im : (spinInner v v).im = 0 := by
    unfold spinInner
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [Complex.mul_im]; ring
  exact spinInner_self_eq_zero.mp (Complex.ext hv_re hv_im)

/-- Exact dimension formula for the `so(3)`-invariant subspace of `(ℂ^3)^{⊗ n}`. -/
theorem finrank_invSpace (n : ℕ) :
    Module.finrank ℂ (invSpace n) = weightCount n 0 - weightCount n 1 := by
  let E01 : weightSpace n 0 →ₗ[ℂ] weightSpace n 1 :=
    { toFun := fun v => ⟨opE n v.1, by simpa using opE_mem_weightSpace v.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  have hsurj : Function.Surjective E01 := by
    let R : Submodule ℂ (SpinTensor n) := (LinearMap.range E01).map (weightSpace n 1).subtype
    have hRle : R ≤ weightSpace n 1 := by
      intro x hx
      rcases hx with ⟨y, _, rfl⟩
      exact y.2
    have hR_eq : R = weightSpace n 1 := by
      apply le_antisymm hRle
      intro u hu
      have hdecomp : u ∈ R ⊔ spinOrtho R := by rw [sup_spinOrtho_eq_top]; trivial
      rcases Submodule.mem_sup.mp hdecomp with ⟨r, hr, o, ho, rfl⟩
      have ho1 : o ∈ weightSpace n 1 := by
        have := Submodule.sub_mem (weightSpace n 1) hu (hRle hr)
        simpa using this
      have hFo0 : opF n o = 0 := by
        have hFo_mem : opF n o ∈ weightSpace n 0 := by simpa using opF_mem_weightSpace ho1
        have hEo_mem : opE n (opF n o) ∈ R := by
          refine ⟨⟨opE n (opF n o), by simpa using opE_mem_weightSpace hFo_mem⟩,
            ⟨⟨opF n o, hFo_mem⟩, rfl⟩, rfl⟩
        have h0 := ho (opE n (opF n o)) hEo_mem
        rw [← spinInner_conj_symm, spinInner_opE] at h0
        have h1 : spinInner (opF n o) (opF n o) = 0 := star_eq_zero.mp h0
        exact spinInner_self_eq_zero.mp h1
      have ho0 : o = 0 := opF_injective_on_weightSpace_one n ho1 hFo0
      simpa [ho0] using hr
    intro y
    have hy : y.1 ∈ R := hR_eq.symm ▸ y.2
    rcases hy with ⟨z, ⟨x, hxz⟩, hzy⟩
    refine ⟨x, Subtype.ext ?_⟩
    have hxz' : (E01 x).1 = z.1 := congrArg Subtype.val hxz
    exact hxz'.trans hzy
  have hker_eq : (LinearMap.ker E01).map (weightSpace n 0).subtype = invSpace n := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, mem_invSpace_iff]
    constructor
    · rintro ⟨⟨x, hx0⟩, hEx, rfl⟩
      have hEx' : opE n x = 0 := congrArg Subtype.val hEx
      have hFx' : opF n x = 0 := by
        have h := spinInner_opF_self hx0
        rw [hEx', spinInner_zero_left] at h
        simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at h
        exact spinInner_self_eq_zero.mp h
      have h2 : genL 2 x = 0 := by simpa [mem_weightSpace_iff] using hx0
      have h0 : genL 0 x = 0 := by
        have hsum : opE n x + opF n x = (2 : ℂ) • genL 0 x := by
          simp only [opE, opF, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
          ext w; simp; ring
        rw [hEx', hFx', add_zero] at hsum
        exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) (by simpa using hsum.symm)
      have h1 : genL 1 x = 0 := by
        have hdiff : opE n x - opF n x = (2 * I) • genL 1 x := by
          simp only [opE, opF, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
          ext w; simp; ring
        rw [hEx', hFx', sub_self] at hdiff
        have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
        exact smul_right_injective _ h2I (by simpa using hdiff.symm)
      exact ⟨h0, h1, h2⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨v, by rw [mem_weightSpace_iff]; simp [h2]⟩, ?_, rfl⟩
      apply Subtype.ext
      simp [E01, opE, h0, h1]
  have hrank := LinearMap.finrank_range_add_finrank_ker E01
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrank
  have hker_rank : Module.finrank ℂ (LinearMap.ker E01) = Module.finrank ℂ (invSpace n) := by
    rw [← hker_eq, Submodule.finrank_map_subtype_eq]
  rw [hker_rank, finrank_weightSpace, finrank_weightSpace] at hrank
  omega

/-! ### Odd words vanish modulo `commSpace` -/

/-- Rotation by `π` about the `z`-axis: `diag(-1, -1, 1)`. -/
def zFlip : Matrix (Fin 3) (Fin 3) ℂ := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]

/-- Rotation by `π` about the `x`-axis: `diag(1, -1, -1)`. -/
def xFlip : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]

theorem zFlip_mul_eigMat2 (i j : Fin 3) :
    (zFlip * eigMat2) i j = eigMat2 i j * (if j = 1 then (1 : ℂ) else -1) := by
  fin_cases i <;> fin_cases j <;>
    simp [zFlip, eigMat2, Matrix.mul_apply, Fin.sum_univ_three]

/-- Diagonalizing matrix for `genMat 0` with eigenvalues `-1, 0, +1` on columns `0, 1, 2`. -/
def eigMat0 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 1; -I, 0, I]

noncomputable def eigMat0Inv : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1 / 2, I / 2; 1, 0, 0; 0, 1 / 2, -I / 2]

theorem eigMat0_mul_inv : eigMat0 * eigMat0Inv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [eigMat0, eigMat0Inv, Matrix.mul_apply, Fin.sum_univ_three]; try ring_nf; try norm_num)

theorem eigMat0Inv_mul : eigMat0Inv * eigMat0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [eigMat0, eigMat0Inv, Matrix.mul_apply, Fin.sum_univ_three]; try ring_nf; try norm_num)

theorem genMat0_mul_eigMat0 (i j : Fin 3) :
    (genMat 0 * eigMat0) i j = eigMat0 i j * (weightInt j : ℂ) := by
  fin_cases i <;> fin_cases j <;>
    simp [genMat, eigMat0, weightInt, Matrix.mul_apply, Fin.sum_univ_three]

theorem xFlip_mul_eigMat0 (i j : Fin 3) :
    (xFlip * eigMat0) i j = eigMat0 i j * (if j = 1 then (1 : ℂ) else -1) := by
  fin_cases i <;> fin_cases j <;>
    simp [xFlip, eigMat0, Matrix.mul_apply, Fin.sum_univ_three]

private theorem prod_neg_one_eq_one_of_totalWeight_zero {n : ℕ} (m : Fin n → Fin 3)
    (hm : totalWeight m = 0) :
    (∏ k : Fin n, if m k = 1 then (1 : ℂ) else -1) = 1 := by
  have hparity : Even (Finset.univ.filter fun k : Fin n => m k ≠ 1).card := by
    let s0 := Finset.univ.filter fun k : Fin n => m k = 0
    let s2 := Finset.univ.filter fun k : Fin n => m k = 2
    have hdisj : Disjoint s0 s2 := Finset.disjoint_filter.mpr fun _ _ h0 h2 => by simp [h0] at h2
    have hunion : Finset.univ.filter (fun k : Fin n => m k ≠ 1) = s0 ∪ s2 := by
      ext k
      simp only [s0, s2, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      generalize m k = a
      fin_cases a <;> simp
    have hsum : totalWeight m = (s2.card : ℤ) - (s0.card : ℤ) := by
      unfold totalWeight
      have h1 : ∀ k : Fin n, weightInt (m k) =
          (if m k = 2 then (1 : ℤ) else 0) - (if m k = 0 then (1 : ℤ) else 0) := by
        intro k
        generalize m k = a
        fin_cases a <;> decide
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_boole]
      rfl
    have hcard_eq : s0.card = s2.card := by omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
    exact ⟨s2.card, rfl⟩
  have hprod : (∏ k : Fin n, if m k = 1 then (1 : ℂ) else -1) =
      (-1 : ℂ) ^ (Finset.univ.filter fun k : Fin n => m k ≠ 1).card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin n => m k ≠ 1)]
    have h1 : (∏ k ∈ Finset.univ.filter (fun k : Fin n => m k ≠ 1),
        if m k = 1 then (1 : ℂ) else -1) =
        (-1 : ℂ) ^ (Finset.univ.filter fun k : Fin n => m k ≠ 1).card := by
      rw [Finset.prod_congr rfl fun k hk => ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_filter.mp hk).2]
      exact Finset.prod_const _
    have h2 : (∏ k ∈ Finset.univ.filter (fun k : Fin n => ¬ m k ≠ 1),
        if m k = 1 then (1 : ℂ) else -1) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hk1 : m k = 1 := not_not.mp (Finset.mem_filter.mp hk).2
      simp [hk1]
    rw [h1, h2, mul_one]
  rw [hprod]
  exact hparity.neg_one_pow

private theorem tensorAct_flip_eq_self_of_ker {n : ℕ}
    (c : Fin 3) (F M Minv : Matrix (Fin 3) (Fin 3) ℂ)
    (hMM : M * Minv = 1) (hMinvM : Minv * M = 1)
    (hGM : ∀ i j, (genMat c * M) i j = M i j * (weightInt j : ℂ))
    (hFM : ∀ i j, (F * M) i j = M i j * (if j = 1 then (1 : ℂ) else -1))
    {v : SpinTensor n} (hv : genL c v = 0) :
    tensorAct F v = v := by
  let u : SpinTensor n := tensorAct Minv v
  have hvu : tensorAct M u = v := by
    change (tensorAct M ∘ₗ tensorAct Minv) v = v
    rw [tensorAct_comp, hMM, tensorAct_one]
    rfl
  have hgu : genL c (tensorAct M u) = tensorAct M (diagWeight n u) :=
    congrArg (fun f : SpinTensor n →ₗ[ℂ] SpinTensor n => f u) (genL_comp_tensorAct c M hGM)
  have hdiag0 : diagWeight n u = 0 := by
    have h0 : tensorAct M (diagWeight n u) = 0 := by rw [← hgu, hvu, hv]
    have h1 := congrArg (tensorAct Minv) h0
    change (tensorAct Minv ∘ₗ tensorAct M) (diagWeight n u) = tensorAct Minv 0 at h1
    rw [tensorAct_comp, hMinvM, tensorAct_one, map_zero] at h1
    exact h1
  have hu0 : ∀ m : Fin n → Fin 3, totalWeight m ≠ 0 → u m = 0 := by
    intro m hm
    have h0 := congrFun hdiag0 m
    simp only [diagWeight, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    have hne : (totalWeight m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    exact (mul_eq_zero.mp h0).resolve_left hne
  rw [← hvu]
  change (tensorAct F ∘ₗ tensorAct M) u = tensorAct M u
  rw [tensorAct_comp]
  funext w
  simp only [tensorAct, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : totalWeight m = 0
  · have hprod : (∏ k : Fin n, (F * M) (w k) (m k)) =
        (∏ k : Fin n, M (w k) (m k)) * (∏ k : Fin n, if m k = 1 then (1 : ℂ) else -1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => hFM (w k) (m k)
    rw [hprod, prod_neg_one_eq_one_of_totalWeight_zero m hm, mul_one]
  · simp [hu0 m hm]

private theorem spinInner_tensorAct_diag {n : ℕ} (d : Fin 3 → ℂ) (hd : ∀ a, star (d a) = d a)
    (u v : SpinTensor n) :
    spinInner u (tensorAct (Matrix.diagonal d) v) = spinInner (tensorAct (Matrix.diagonal d) u) v := by
  have hdiag : ∀ x : SpinTensor n, ∀ w,
      tensorAct (Matrix.diagonal d) x w = (∏ k : Fin n, d (w k)) * x w := by
    intro x w
    simp only [tensorAct, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single w]
    · simp [Matrix.diagonal]
    · intro t _ ht
      have hex : ∃ k, w k ≠ t k := by
        by_contra hall; push Not at hall; exact ht (funext hall).symm
      rcases hex with ⟨k, hk⟩
      have h0 : (∏ j : Fin n, Matrix.diagonal d (w j) (t j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Matrix.diagonal, hk])
      rw [h0, zero_mul]
    · intro hw; exact (hw (Finset.mem_univ w)).elim
  unfold spinInner
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hdiag v w, hdiag u w, star_mul', star_prod]
  have hst : (∏ k : Fin n, star (d (w k))) = ∏ k : Fin n, d (w k) :=
    Finset.prod_congr rfl fun k _ => hd (w k)
  rw [hst]
  ring

private theorem zFlip_eq_diagonal : zFlip = Matrix.diagonal ![-1, -1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [zFlip, Matrix.diagonal]

private theorem xFlip_eq_diagonal : xFlip = Matrix.diagonal ![1, -1, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [xFlip, Matrix.diagonal]

/-- If `w` has an odd number of sites with axis `0` or `1`, then `basisVec w ∈ commSpace n`. -/
theorem basisVec_mem_commSpace_of_odd_xy {n : ℕ} (w : Fin n → Fin 3)
    (hodd : Odd (Finset.univ.filter fun k : Fin n => w k = 0 ∨ w k = 1).card) :
    basisVec w ∈ commSpace n := by
  have hsub := sub_mem_commSpace_of_spinInner_invSpace (u := (0 : SpinTensor n)) (v := basisVec w)
  simpa only [sub_zero] using hsub fun x hx => by
    rw [spinInner_zero_right]
    have hx2 : genL 2 x = 0 := (mem_invSpace_iff.mp hx).2.2
    have hfix : tensorAct zFlip x = x :=
      tensorAct_flip_eq_self_of_ker 2 zFlip eigMat2 eigMat2Inv eigMat2_mul_inv eigMat2Inv_mul
        genMat2_mul_eigMat2 zFlip_mul_eigMat2 hx2
    have hbw : tensorAct zFlip (basisVec w) = -basisVec w := by
      rw [zFlip_eq_diagonal]
      funext u
      simp only [tensorAct, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, basisVec]
      rw [Finset.sum_eq_single w]
      · by_cases huw : u = w
        · subst huw
          rw [if_pos rfl, mul_one]
          have hprod : (∏ k : Fin n, Matrix.diagonal (![-1, -1, 1] : Fin 3 → ℂ) (u k) (u k)) =
              (-1 : ℂ) ^ (Finset.univ.filter fun k : Fin n => u k = 0 ∨ u k = 1).card := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin n => u k = 0 ∨ u k = 1)]
            have h1 : (∏ k ∈ Finset.univ.filter (fun k : Fin n => u k = 0 ∨ u k = 1),
                Matrix.diagonal (![-1, -1, 1] : Fin 3 → ℂ) (u k) (u k)) =
                (-1 : ℂ) ^ (Finset.univ.filter fun k : Fin n => u k = 0 ∨ u k = 1).card := by
              rw [Finset.prod_congr rfl (g := fun _ => (-1 : ℂ)) fun k hk => by
                rcases (Finset.mem_filter.mp hk).2 with h0 | h1
                · simp [Matrix.diagonal, h0]
                · simp [Matrix.diagonal, h1]]
              exact Finset.prod_const _
            have h2 : (∏ k ∈ Finset.univ.filter (fun k : Fin n => ¬ (u k = 0 ∨ u k = 1)),
                Matrix.diagonal (![-1, -1, 1] : Fin 3 → ℂ) (u k) (u k)) = 1 := by
              refine Finset.prod_eq_one fun k hk => ?_
              have hnot := (Finset.mem_filter.mp hk).2
              have h2k : u k = 2 := by
                generalize u k = a at hnot ⊢
                fin_cases a <;> simp_all
              simp [Matrix.diagonal, h2k]
            rw [h1, h2, mul_one]
          rw [hprod, hodd.neg_one_pow]
        · rw [if_neg huw, neg_zero]
          have hex : ∃ k, u k ≠ w k := by
            by_contra hall; push Not at hall; exact huw (funext hall)
          rcases hex with ⟨k, hk⟩
          have h0 : (∏ j : Fin n, Matrix.diagonal (![-1, -1, 1] : Fin 3 → ℂ) (u j) (w j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Matrix.diagonal, hk])
          rw [h0, zero_mul]
      · intro t _ ht; simp [ht]
      · intro hw; exact (hw (Finset.mem_univ w)).elim
    have hinner : spinInner x (basisVec w) = -spinInner x (basisVec w) := by
      calc spinInner x (basisVec w)
          = spinInner (tensorAct zFlip x) (basisVec w) := by rw [hfix]
        _ = spinInner x (tensorAct zFlip (basisVec w)) := by
            rw [zFlip_eq_diagonal, spinInner_tensorAct_diag]
            intro a; fin_cases a <;> simp
        _ = spinInner x (-basisVec w) := by rw [hbw]
        _ = -spinInner x (basisVec w) := by
            simpa using spinInner_smul_right (-1 : ℂ) x (basisVec w)
    exact complex_eq_zero_of_eq_neg hinner

/-- If `w` has an odd number of sites with axis `1` or `2`, then `basisVec w ∈ commSpace n`. -/
theorem basisVec_mem_commSpace_of_odd_yz {n : ℕ} (w : Fin n → Fin 3)
    (hodd : Odd (Finset.univ.filter fun k : Fin n => w k = 1 ∨ w k = 2).card) :
    basisVec w ∈ commSpace n := by
  have hsub := sub_mem_commSpace_of_spinInner_invSpace (u := (0 : SpinTensor n)) (v := basisVec w)
  simpa only [sub_zero] using hsub fun x hx => by
    rw [spinInner_zero_right]
    have hx0 : genL 0 x = 0 := (mem_invSpace_iff.mp hx).1
    have hfix : tensorAct xFlip x = x :=
      tensorAct_flip_eq_self_of_ker 0 xFlip eigMat0 eigMat0Inv eigMat0_mul_inv eigMat0Inv_mul
        genMat0_mul_eigMat0 xFlip_mul_eigMat0 hx0
    have hbw : tensorAct xFlip (basisVec w) = -basisVec w := by
      rw [xFlip_eq_diagonal]
      funext u
      simp only [tensorAct, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, basisVec]
      rw [Finset.sum_eq_single w]
      · by_cases huw : u = w
        · subst huw
          rw [if_pos rfl, mul_one]
          have hprod : (∏ k : Fin n, Matrix.diagonal (![1, -1, -1] : Fin 3 → ℂ) (u k) (u k)) =
              (-1 : ℂ) ^ (Finset.univ.filter fun k : Fin n => u k = 1 ∨ u k = 2).card := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin n => u k = 1 ∨ u k = 2)]
            have h1 : (∏ k ∈ Finset.univ.filter (fun k : Fin n => u k = 1 ∨ u k = 2),
                Matrix.diagonal (![1, -1, -1] : Fin 3 → ℂ) (u k) (u k)) =
                (-1 : ℂ) ^ (Finset.univ.filter fun k : Fin n => u k = 1 ∨ u k = 2).card := by
              rw [Finset.prod_congr rfl (g := fun _ => (-1 : ℂ)) fun k hk => by
                rcases (Finset.mem_filter.mp hk).2 with h1 | h2
                · simp [Matrix.diagonal, h1]
                · simp [Matrix.diagonal, h2]]
              exact Finset.prod_const _
            have h2 : (∏ k ∈ Finset.univ.filter (fun k : Fin n => ¬ (u k = 1 ∨ u k = 2)),
                Matrix.diagonal (![1, -1, -1] : Fin 3 → ℂ) (u k) (u k)) = 1 := by
              refine Finset.prod_eq_one fun k hk => ?_
              have hnot := (Finset.mem_filter.mp hk).2
              have h0k : u k = 0 := by
                generalize u k = a at hnot ⊢
                fin_cases a <;> simp_all
              simp [Matrix.diagonal, h0k]
            rw [h1, h2, mul_one]
          rw [hprod, hodd.neg_one_pow]
        · rw [if_neg huw, neg_zero]
          have hex : ∃ k, u k ≠ w k := by
            by_contra hall; push Not at hall; exact huw (funext hall)
          rcases hex with ⟨k, hk⟩
          have h0 : (∏ j : Fin n, Matrix.diagonal (![1, -1, -1] : Fin 3 → ℂ) (u j) (w j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Matrix.diagonal, hk])
          rw [h0, zero_mul]
      · intro t _ ht; simp [ht]
      · intro hw; exact (hw (Finset.mem_univ w)).elim
    have hinner : spinInner x (basisVec w) = -spinInner x (basisVec w) := by
      calc spinInner x (basisVec w)
          = spinInner (tensorAct xFlip x) (basisVec w) := by rw [hfix]
        _ = spinInner x (tensorAct xFlip (basisVec w)) := by
            rw [xFlip_eq_diagonal, spinInner_tensorAct_diag]
            intro a; fin_cases a <;> simp
        _ = spinInner x (-basisVec w) := by rw [hbw]
        _ = -spinInner x (basisVec w) := by
            simpa using spinInner_smul_right (-1 : ℂ) x (basisVec w)
    exact complex_eq_zero_of_eq_neg hinner

/-- For odd `n`, any word with an even number of `σ^y` factors lies in `commSpace n`. -/
theorem basisVec_mem_commSpace_of_odd_even_y {n : ℕ} (hn : Odd n) (w : Fin n → Fin 3)
    (hy : Even (Finset.univ.filter fun k : Fin n => w k = 1).card) :
    basisVec w ∈ commSpace n := by
  let s0 := Finset.univ.filter fun k : Fin n => w k = 0
  let s1 := Finset.univ.filter fun k : Fin n => w k = 1
  let s2 := Finset.univ.filter fun k : Fin n => w k = 2
  have h01 : Disjoint s0 s1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by simp [h0] at h1
  have h12 : Disjoint s1 s2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
  have h02 : Disjoint s0 s2 := Finset.disjoint_filter.mpr fun _ _ h0 h2 => by simp [h0] at h2
  have hcard : s0.card + s1.card + s2.card = n := by
    have hunion : s0 ∪ s1 ∪ s2 = Finset.univ := by
      ext k
      simp only [s0, s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      generalize w k = a; fin_cases a <;> simp
    have hdisj : Disjoint (s0 ∪ s1) s2 := Finset.disjoint_union_left.mpr ⟨h02, h12⟩
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint h01, Finset.card_univ,
      Fintype.card_fin] at hc
    exact hc
  have hxy : (Finset.univ.filter fun k : Fin n => w k = 0 ∨ w k = 1).card = s0.card + s1.card := by
    have heq : (Finset.univ.filter fun k : Fin n => w k = 0 ∨ w k = 1) = s0 ∪ s1 := by
      ext k; simp [s0, s1]
    rw [heq, Finset.card_union_of_disjoint h01]
  have hyz : (Finset.univ.filter fun k : Fin n => w k = 1 ∨ w k = 2).card = s1.card + s2.card := by
    have heq : (Finset.univ.filter fun k : Fin n => w k = 1 ∨ w k = 2) = s1 ∪ s2 := by
      ext k; simp [s1, s2]
    rw [heq, Finset.card_union_of_disjoint h12]
  set c0 := s0.card
  set c1 := s1.card
  set c2 := s2.card
  rcases Nat.even_or_odd c0 with h0e | h0o
  · apply basisVec_mem_commSpace_of_odd_yz w
    rw [hyz]
    rcases hn with ⟨m, hm⟩
    rcases h0e with ⟨a, ha⟩
    exact ⟨m - a, by omega⟩
  · apply basisVec_mem_commSpace_of_odd_xy w
    rw [hxy]
    rcases hy with ⟨b, hb⟩
    rcases h0o with ⟨a, ha⟩
    exact ⟨a + b, by omega⟩

/-! ### Fixed-point-free involutions (pairings) and the basis of `invSpace n` for `n = 0, 2, 4, 6` -/

/-- A pairing of `Fin n`, represented as a fixed-point-free involution. -/
abbrev FPFInv (n : ℕ) := { p : Fin n → Fin n // (∀ i, p (p i) = i) ∧ (∀ i, p i ≠ i) }

/-- The pairing invariant vector `D_p = ∑_{w fits p} e_w`. -/
def pairingVec {n : ℕ} (p : FPFInv n) : SpinTensor n :=
  fun w => if ∀ i, w (p.1 i) = w i then 1 else 0

theorem pairingVec_mem_invSpace {n : ℕ} (p : FPFInv n) : pairingVec p ∈ invSpace n := by
  rw [mem_invSpace_iff]
  have hgen (c : Fin 3) : genL c (pairingVec p) = 0 := by
    funext w
    simp only [genL, LinearMap.sum_apply, Finset.sum_apply, siteAct, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.zero_apply]
    have hterm (k : Fin n) :
        (∑ a : Fin 3, genMat c (w k) a * pairingVec p (Function.update w k a)) =
          if ∀ j : Fin n, j ≠ k → j ≠ p.1 k → w (p.1 j) = w j then genMat c (w k) (w (p.1 k)) else 0 := by
      have hfit (a : Fin 3) :
          (∀ i : Fin n, Function.update w k a (p.1 i) = Function.update w k a i) ↔
            (∀ j : Fin n, j ≠ k → j ≠ p.1 k → w (p.1 j) = w j) ∧ a = w (p.1 k) := by
        constructor
        · intro h
          refine ⟨fun j hjk hjpc => ?_, ?_⟩
          · have h1 := h j
            have hjp : p.1 j ≠ k := fun heq => hjpc (by rw [← heq, p.2.1 j])
            rw [Function.update_of_ne hjp, Function.update_of_ne hjk] at h1
            exact h1
          · have h1 := h k
            rw [Function.update_of_ne (p.2.2 k), Function.update_self] at h1
            exact h1.symm
        · rintro ⟨hrest, rfl⟩ i
          by_cases hik : i = k
          · subst hik
            rw [Function.update_of_ne (p.2.2 i), Function.update_self]
          · by_cases hip : i = p.1 k
            · subst hip
              rw [p.2.1 k, Function.update_self, Function.update_of_ne (p.2.2 k)]
            · have hpi : p.1 i ≠ k := fun heq => hip (by rw [← heq, p.2.1 i])
              rw [Function.update_of_ne hpi, Function.update_of_ne hik]
              exact hrest i hik hip
      by_cases hcond : ∀ j : Fin n, j ≠ k → j ≠ p.1 k → w (p.1 j) = w j
      · rw [if_pos hcond, Finset.sum_eq_single (w (p.1 k))]
        · simp [pairingVec, (hfit _).mpr ⟨hcond, rfl⟩]
        · intro a _ ha
          have hnot : ¬ (∀ i : Fin n, Function.update w k a (p.1 i) = Function.update w k a i) :=
            fun h => ha ((hfit a).mp h).2
          simp [pairingVec, hnot]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [if_neg hcond]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hnot : ¬ (∀ i : Fin n, Function.update w k a (p.1 i) = Function.update w k a i) :=
          fun h => hcond ((hfit a).mp h).1
        simp [pairingVec, hnot]
    simp_rw [hterm]
    let f : Fin n → ℂ := fun k =>
      if ∀ j : Fin n, j ≠ k → j ≠ p.1 k → w (p.1 j) = w j then genMat c (w k) (w (p.1 k)) else 0
    have hneg : ∀ k : Fin n, f (p.1 k) = -f k := by
      intro k
      have hiff : (∀ j : Fin n, j ≠ p.1 k → j ≠ k → w (p.1 j) = w j) ↔
          (∀ j : Fin n, j ≠ k → j ≠ p.1 k → w (p.1 j) = w j) :=
        ⟨fun h j h1 h2 => h j h2 h1, fun h j h1 h2 => h j h2 h1⟩
      dsimp only [f]
      rw [p.2.1 k]
      by_cases hcond : ∀ j : Fin n, j ≠ k → j ≠ p.1 k → w (p.1 j) = w j
      · rw [if_pos (hiff.mpr hcond), if_pos hcond]
        have htr := congrFun (congrFun (genMat_transpose c) (w k)) (w (p.1 k))
        simpa [Matrix.transpose_apply] using htr
      · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond, neg_zero]
    let e : Fin n ≃ Fin n := ⟨p.1, p.1, p.2.1, p.2.1⟩
    have hsum : ∑ k : Fin n, f k = ∑ k : Fin n, f (p.1 k) := (e.sum_comp f).symm
    have hsum2 : ∑ k : Fin n, f k = -(∑ k : Fin n, f k) := by
      calc ∑ k : Fin n, f k = ∑ k : Fin n, f (p.1 k) := hsum
        _ = ∑ k : Fin n, (-f k) := Finset.sum_congr rfl fun k _ => hneg k
        _ = -(∑ k : Fin n, f k) := Finset.sum_neg_distrib f
    exact complex_eq_zero_of_eq_neg hsum2
  exact ⟨hgen 0, hgen 1, hgen 2⟩

/-- Conjugating a pairing by a permutation `σ : Equiv.Perm (Fin n)`. -/
def conjFPFInv {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : FPFInv n) : FPFInv n :=
  ⟨fun i => σ (p.1 (σ.symm i)),
    fun i => by simp [p.2.1],
    fun i h => p.2.2 (σ.symm i) (σ.injective (by simpa using h))⟩

/-- Permutation action on `SpinTensor n`: `(permTensor σ v) w = v (w ∘ σ)`. -/
def permTensor {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : SpinTensor n) : SpinTensor n :=
  fun w => v (w ∘ σ)

theorem permTensor_pairingVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : FPFInv n) :
    permTensor σ (pairingVec p) = pairingVec (conjFPFInv σ p) := by
  funext w
  simp only [permTensor, pairingVec, conjFPFInv, Function.comp_apply]
  congr 1
  refine propext ⟨fun h i => ?_, fun h i => ?_⟩
  · have hi := h (σ.symm i)
    simpa [Equiv.apply_symm_apply] using hi
  · have hi := h (σ i)
    simpa [Equiv.symm_apply_apply] using hi

/-- Explicit rational inverse Gram matrix entries `M⁻¹_{pq}` for `n = 0, 2, 4, 6`. -/
def gramInvCoeff : (n : ℕ) → FPFInv n → FPFInv n → ℚ
  | 0, _, _ => 1
  | 2, _, _ => 1 / 3
  | 4, p, q => if p = q then 2 / 15 else -1 / 30
  | 6, p, q => if p = q then 8 / 105 else if ∃ i, p.1 i = q.1 i then -1 / 42 else 1 / 105
  | _, _, _ => 0

theorem gramInvCoeff_conj {n : ℕ} (σ : Equiv.Perm (Fin n)) (p q : FPFInv n) :
    gramInvCoeff n (conjFPFInv σ p) (conjFPFInv σ q) = gramInvCoeff n p q := by
  have heq : conjFPFInv σ p = conjFPFInv σ q ↔ p = q := by
    constructor
    · intro h
      apply Subtype.ext
      funext i
      have hi := congrFun (congrArg Subtype.val h) (σ i)
      simp only [conjFPFInv, Equiv.symm_apply_apply] at hi
      exact σ.injective hi
    · rintro rfl; rfl
  have hex : (∃ i, (conjFPFInv σ p).1 i = (conjFPFInv σ q).1 i) ↔ ∃ i, p.1 i = q.1 i := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨σ.symm i, σ.injective hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨σ i, by simp [conjFPFInv, hi]⟩
  match n with
  | 0 => rfl
  | 2 => rfl
  | 4 => simp [gramInvCoeff, heq]
  | 6 => simp [gramInvCoeff, heq, hex]
  | 1 | 3 | 5 | (_ + 7) => rfl

/-- The dual basis element `Φ(q) = ∑_p (M⁻¹)_{pq} D_p` in `invSpace n`. -/
noncomputable def phiVec {n : ℕ} (q : FPFInv n) : SpinTensor n :=
  ∑ p : FPFInv n, ((gramInvCoeff n p q : ℚ) : ℂ) • pairingVec p

theorem phiVec_mem_invSpace {n : ℕ} (q : FPFInv n) : phiVec q ∈ invSpace n :=
  Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (pairingVec_mem_invSpace p)

theorem permTensor_phiVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : FPFInv n) :
    permTensor σ (phiVec q) = phiVec (conjFPFInv σ q) := by
  let e : FPFInv n ≃ FPFInv n :=
    { toFun := conjFPFInv σ.symm
      invFun := conjFPFInv σ
      left_inv := fun p => Subtype.ext (funext fun i => by simp [conjFPFInv])
      right_inv := fun p => Subtype.ext (funext fun i => by simp [conjFPFInv]) }
  funext w
  simp only [permTensor, phiVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : gramInvCoeff n (conjFPFInv σ.symm p) q = gramInvCoeff n p (conjFPFInv σ q) := by
    have h := gramInvCoeff_conj σ (conjFPFInv σ.symm p) q
    have hp : conjFPFInv σ (conjFPFInv σ.symm p) = p := Subtype.ext (funext fun i => by simp [conjFPFInv])
    rw [hp] at h
    exact h.symm
  have h2 := congrFun (permTensor_pairingVec σ (conjFPFInv σ.symm p)) w
  have hp : conjFPFInv σ (conjFPFInv σ.symm p) = p := Subtype.ext (funext fun i => by simp [conjFPFInv])
  simp only [permTensor, hp] at h2
  change ((gramInvCoeff n (conjFPFInv σ.symm p) q : ℚ) : ℂ) * pairingVec (conjFPFInv σ.symm p) (w ∘ σ) =
    ((gramInvCoeff n p (conjFPFInv σ q) : ℚ) : ℂ) * pairingVec p w
  rw [h1, h2]

/-- Inner product `⟨D_p, D_q⟩` equals the number of axis assignments fitting both `p` and `q`. -/
theorem spinInner_pairingVec {n : ℕ} (p q : FPFInv n) :
    spinInner (pairingVec p) (pairingVec q) =
      ((Finset.univ.filter fun w : Fin n → Fin 3 =>
        (∀ i, w (p.1 i) = w i) ∧ (∀ i, w (q.1 i) = w i)).card : ℂ) := by
  unfold spinInner pairingVec
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hp : ∀ i, w (p.1 i) = w i <;> by_cases hq : ∀ i, w (q.1 i) = w i <;> simp [hp, hq]

/-! ### Explicit enumerations of `FPFInv n` and Gram identities for `n = 0, 2, 4, 6` -/

private theorem card_and_inv_0 :
    (Fintype.card (FPFInv 0) = 1) ∧
    (∀ r q : FPFInv 0,
      ∑ p : FPFInv 0,
        ((Finset.univ.filter fun w : Fin 0 → Fin 3 =>
          (∀ i, w (r.1 i) = w i) ∧ (∀ i, w (p.1 i) = w i)).card : ℚ) *
          gramInvCoeff 0 p q = if r = q then 1 else 0) := by
  let p0 : FPFInv 0 := ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have huniq : ∀ p : FPFInv 0, p = p0 := fun p => Subtype.ext (funext fun i => Fin.elim0 i)
  let e0 : Fin 1 ≃ FPFInv 0 :=
    { toFun := fun _ => p0, invFun := fun _ => 0,
      left_inv := fun i => Subsingleton.elim _ _, right_inv := fun p => (huniq p).symm }
  refine ⟨by rw [← Fintype.card_congr e0, Fintype.card_fin], fun r q => ?_⟩
  rw [huniq r, huniq q, ← e0.sum_comp]
  simp [e0, p0, gramInvCoeff]

private theorem card_and_inv_2 :
    (Fintype.card (FPFInv 2) = 1) ∧
    (∀ r q : FPFInv 2,
      ∑ p : FPFInv 2,
        ((Finset.univ.filter fun w : Fin 2 → Fin 3 =>
          (∀ i, w (r.1 i) = w i) ∧ (∀ i, w (p.1 i) = w i)).card : ℚ) *
          gramInvCoeff 2 p q = if r = q then 1 else 0) := by
  let p2 : FPFInv 2 := ⟨![1, 0], by decide, by decide⟩
  have huniq : ∀ p : FPFInv 2, p = p2 := fun ⟨p, _, hne⟩ => by
    apply Subtype.ext; funext i
    fin_cases i
    · have h0 := hne 0; generalize ha : p 0 = a at h0 ⊢; fin_cases a <;> simp_all [p2]
    · have h1 := hne 1; generalize ha : p 1 = a at h1 ⊢; fin_cases a <;> simp_all [p2]
  let e2 : Fin 1 ≃ FPFInv 2 :=
    { toFun := fun _ => p2, invFun := fun _ => 0,
      left_inv := fun i => Subsingleton.elim _ _, right_inv := fun p => (huniq p).symm }
  refine ⟨by rw [← Fintype.card_congr e2, Fintype.card_fin], fun r q => ?_⟩
  rw [huniq r, huniq q, ← e2.sum_comp]
  have hcard3 : (Finset.univ.filter fun w : Fin 2 → Fin 3 =>
      (∀ i, w (p2.1 i) = w i) ∧ (∀ i, w (p2.1 i) = w i)).card = 3 := by
    let ew : { w : Fin 2 → Fin 3 // (∀ i, w (p2.1 i) = w i) ∧ (∀ i, w (p2.1 i) = w i) } ≃ Fin 3 :=
      { toFun := fun w => w.1 0
        invFun := fun c => ⟨fun _ => c, ⟨fun _ => rfl, fun _ => rfl⟩⟩
        left_inv := fun ⟨w, hw, _⟩ => Subtype.ext (funext fun i => by
          fin_cases i
          · rfl
          · exact (hw 0).symm)
        right_inv := fun _ => rfl }
    have := Fintype.card_congr ew
    simpa [Fintype.card_subtype] using this
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, e2, Equiv.coe_fn_mk,
    hcard3, gramInvCoeff, ↓reduceIte]
  norm_num

private theorem card_and_inv_4 :
    (Fintype.card (FPFInv 4) = 3) ∧
    (∀ r q : FPFInv 4,
      ∑ p : FPFInv 4,
        ((Finset.univ.filter fun w : Fin 4 → Fin 3 =>
          (∀ i, w (r.1 i) = w i) ∧ (∀ i, w (p.1 i) = w i)).card : ℚ) *
          gramInvCoeff 4 p q = if r = q then 1 else 0) := by
  let f4 : Fin 3 → FPFInv 4
    | 0 => ⟨![1, 0, 3, 2], by decide, by decide⟩
    | 1 => ⟨![2, 3, 0, 1], by decide, by decide⟩
    | 2 => ⟨![3, 2, 1, 0], by decide, by decide⟩
  let g4 : FPFInv 4 → Fin 3 := fun p =>
    if p.1 0 = 1 then 0 else if p.1 0 = 2 then 1 else 2
  have hfg : ∀ p : FPFInv 4, f4 (g4 p) = p := by
    rintro ⟨p, hinv, hne⟩
    have hp0 : p 0 = 1 ∨ p 0 = 2 ∨ p 0 = 3 := by
      have h0 := hne 0; generalize p 0 = a at h0 ⊢; fin_cases a <;> simp_all
    rcases hp0 with h0 | h0 | h0
    · have hp1 : p 1 = 0 := by rw [← h0, hinv 0]
      have hp2 : p 2 = 3 := by
        have h2a := hne 2
        have h2b : p 2 ≠ 0 := fun h => by have := congrArg p h; rw [hinv 2, h0] at this; exact absurd this (by decide)
        have h2c : p 2 ≠ 1 := fun h => by have := congrArg p h; rw [hinv 2, hp1] at this; exact absurd this (by decide)
        generalize p 2 = a at h2a h2b h2c ⊢; fin_cases a <;> simp_all
      have hp3 : p 3 = 2 := by rw [← hp2, hinv 2]
      apply Subtype.ext; funext i; fin_cases i <;> simp [f4, g4, h0, hp1, hp2, hp3]
    · have hp2 : p 2 = 0 := by rw [← h0, hinv 0]
      have hp1 : p 1 = 3 := by
        have h1a := hne 1
        have h1b : p 1 ≠ 0 := fun h => by have := congrArg p h; rw [hinv 1, h0] at this; exact absurd this (by decide)
        have h1c : p 1 ≠ 2 := fun h => by have := congrArg p h; rw [hinv 1, hp2] at this; exact absurd this (by decide)
        generalize p 1 = a at h1a h1b h1c ⊢; fin_cases a <;> simp_all
      have hp3 : p 3 = 1 := by rw [← hp1, hinv 1]
      apply Subtype.ext; funext i; fin_cases i <;> simp [f4, g4, h0, hp1, hp2, hp3]
    · have hp3 : p 3 = 0 := by rw [← h0, hinv 0]
      have hp1 : p 1 = 2 := by
        have h1a := hne 1
        have h1b : p 1 ≠ 0 := fun h => by have := congrArg p h; rw [hinv 1, h0] at this; exact absurd this (by decide)
        have h1c : p 1 ≠ 3 := fun h => by have := congrArg p h; rw [hinv 1, hp3] at this; exact absurd this (by decide)
        generalize p 1 = a at h1a h1b h1c ⊢; fin_cases a <;> simp_all
      have hp2 : p 2 = 1 := by rw [← hp1, hinv 1]
      apply Subtype.ext; funext i; fin_cases i <;> simp [f4, g4, h0, hp1, hp2, hp3]
  let e4 : Fin 3 ≃ FPFInv 4 :=
    { toFun := f4, invFun := g4,
      left_inv := fun i => by fin_cases i <;> rfl, right_inv := hfg }
  have hcard4 (a b : Fin 3) :
      (Finset.univ.filter fun w : Fin 4 → Fin 3 =>
        (∀ i, w ((f4 a).1 i) = w i) ∧ (∀ i, w ((f4 b).1 i) = w i)).card =
        if a = b then 9 else 3 := by
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl]
      fin_cases a
      · let ew : { w : Fin 4 → Fin 3 // (∀ i, w ((f4 0).1 i) = w i) ∧ (∀ i, w ((f4 0).1 i) = w i) } ≃ Fin 3 × Fin 3 :=
          { toFun := fun w => (w.1 0, w.1 2)
            invFun := fun p => ⟨![p.1, p.1, p.2, p.2], ⟨fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩⟩
            left_inv := fun ⟨w, hw, _⟩ => Subtype.ext (funext fun i => by
              fin_cases i
              · rfl
              · exact (hw 0).symm
              · rfl
              · exact (hw 2).symm)
            right_inv := fun _ => rfl }
        simpa [Fintype.card_subtype] using Fintype.card_congr ew
      · let ew : { w : Fin 4 → Fin 3 // (∀ i, w ((f4 1).1 i) = w i) ∧ (∀ i, w ((f4 1).1 i) = w i) } ≃ Fin 3 × Fin 3 :=
          { toFun := fun w => (w.1 0, w.1 1)
            invFun := fun p => ⟨![p.1, p.2, p.1, p.2], ⟨fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩⟩
            left_inv := fun ⟨w, hw, _⟩ => Subtype.ext (funext fun i => by
              fin_cases i
              · rfl
              · rfl
              · exact (hw 0).symm
              · exact (hw 1).symm)
            right_inv := fun _ => rfl }
        simpa [Fintype.card_subtype] using Fintype.card_congr ew
      · let ew : { w : Fin 4 → Fin 3 // (∀ i, w ((f4 2).1 i) = w i) ∧ (∀ i, w ((f4 2).1 i) = w i) } ≃ Fin 3 × Fin 3 :=
          { toFun := fun w => (w.1 0, w.1 1)
            invFun := fun p => ⟨![p.1, p.2, p.2, p.1], ⟨fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩⟩
            left_inv := fun ⟨w, hw, _⟩ => Subtype.ext (funext fun i => by
              fin_cases i
              · rfl
              · rfl
              · exact (hw 1).symm
              · exact (hw 0).symm)
            right_inv := fun _ => rfl }
        simpa [Fintype.card_subtype] using Fintype.card_congr ew
    · rw [if_neg hab]
      have hconst (w : Fin 4 → Fin 3) (ha : ∀ i, w ((f4 a).1 i) = w i)
          (hb : ∀ i, w ((f4 b).1 i) = w i) (i : Fin 4) : w i = w 0 := by
        have hstep : w 1 = w 0 ∧ w 2 = w 0 ∧ w 3 = w 0 := by
          have ha0 := ha 0; have ha1 := ha 1; have ha2 := ha 2
          have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2
          fin_cases a <;> fin_cases b <;> try exact (hab rfl).elim
          · dsimp [f4] at ha0 ha1 ha2 hb0 hb1 hb2
            exact ⟨ha0, hb0, ha2.trans hb0⟩
          · dsimp [f4] at ha0 ha1 ha2 hb0 hb1 hb2
            exact ⟨ha0, hb1.trans ha0, hb0⟩
          · dsimp [f4] at ha0 ha1 ha2 hb0 hb1 hb2
            exact ⟨hb0, ha0, hb2.trans ha0⟩
          · dsimp [f4] at ha0 ha1 ha2 hb0 hb1 hb2
            exact ⟨ha1.symm.trans hb0, ha0, hb0⟩
          · dsimp [f4] at ha0 ha1 ha2 hb0 hb1 hb2
            exact ⟨hb0, ha1.trans hb0, ha0⟩
          · dsimp [f4] at ha0 ha1 ha2 hb0 hb1 hb2
            exact ⟨hb1.symm.trans ha0, hb0, ha0⟩
        fin_cases i
        · rfl
        · exact hstep.1
        · exact hstep.2.1
        · exact hstep.2.2
      let ew : { w : Fin 4 → Fin 3 // (∀ i, w ((f4 a).1 i) = w i) ∧ (∀ i, w ((f4 b).1 i) = w i) } ≃ Fin 3 :=
        { toFun := fun w => w.1 0
          invFun := fun c => ⟨fun _ => c, ⟨fun _ => rfl, fun _ => rfl⟩⟩
          left_inv := fun ⟨w, ha, hb⟩ => Subtype.ext (funext fun i => (hconst w ha hb i).symm)
          right_inv := fun _ => rfl }
      simpa [Fintype.card_subtype] using Fintype.card_congr ew
  refine ⟨by rw [← Fintype.card_congr e4, Fintype.card_fin], fun r q => ?_⟩
  rcases e4.surjective r with ⟨ir, rfl⟩
  rcases e4.surjective q with ⟨iq, rfl⟩
  rw [← e4.sum_comp]
  have hterm (k : Fin 3) :
      ((Finset.univ.filter fun w : Fin 4 → Fin 3 =>
        (∀ i, w ((e4 ir).1 i) = w i) ∧ (∀ i, w ((e4 k).1 i) = w i)).card : ℚ) *
        gramInvCoeff 4 (e4 k) (e4 iq) =
        (if ir = k then (9 : ℚ) else 3) * (if k = iq then 2 / 15 else -1 / 30) := by
    have hc := hcard4 ir k
    change (((Finset.univ.filter fun w : Fin 4 → Fin 3 =>
      (∀ i, w ((f4 ir).1 i) = w i) ∧ (∀ i, w ((f4 k).1 i) = w i)).card : ℚ)) *
      (if e4 k = e4 iq then 2 / 15 else -1 / 30) = _
    rw [hc]
    by_cases hk : k = iq
    · subst hk; simp only [↓reduceIte]; split_ifs <;> norm_num
    · have hk' : e4 k ≠ e4 iq := fun h => hk (e4.injective h)
      simp only [hk, hk', ↓reduceIte]; split_ifs <;> norm_num
  simp_rw [hterm, e4.injective.eq_iff]
  fin_cases ir <;> fin_cases iq <;> norm_num [Fin.sum_univ_three]

/-- Analytical Gram formula for `n = 6`. -/
private theorem card_fit_both_6 (r p : FPFInv 6) :
    (Finset.univ.filter fun w : Fin 6 → Fin 3 =>
      (∀ i, w (r.1 i) = w i) ∧ (∀ i, w (p.1 i) = w i)).card =
      if r = p then 27 else if ∃ i, r.1 i = p.1 i then 9 else 3 := by
  by_cases hrp : r = p
  · subst hrp
    rw [if_pos rfl]
    let reps : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 => i < r.1 i
    have hcard_reps : reps.card = 3 := by
      have hdisj : Disjoint reps (Finset.univ.filter fun i : Fin 6 => r.1 i < i) :=
        Finset.disjoint_filter.mpr fun i _ h1 h2 => lt_asymm h1 h2
      have hunion : reps ∪ (Finset.univ.filter fun i : Fin 6 => r.1 i < i) = Finset.univ := by
        ext i
        simp only [reps, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_gt_of_ne (r.2.2 i).symm
      have hbij : (Finset.univ.filter fun i : Fin 6 => r.1 i < i).card = reps.card := by
        refine Finset.card_bij (fun i _ => r.1 i) ?_ ?_ ?_
        · intro i hi
          simp only [reps, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rwa [r.2.1 i]
        · intro i _ j _ hij
          have := congrArg r.1 hij
          rwa [r.2.1 i, r.2.1 j] at this
        · intro j hj
          refine ⟨r.1 j, ?_, r.2.1 j⟩
          simp only [reps, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rwa [r.2.1 j]
      have htot := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, hbij, Finset.card_univ, Fintype.card_fin] at htot
      omega
    let e : { w : Fin 6 → Fin 3 // (∀ i, w (r.1 i) = w i) ∧ (∀ i, w (r.1 i) = w i) } ≃ (reps → Fin 3) :=
      { toFun := fun w i => w.1 i.1
        invFun := fun f => ⟨fun i =>
          if hi : i ∈ reps then f ⟨i, hi⟩
          else f ⟨r.1 i, by
            simp only [reps, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            rw [r.2.1 i]
            exact lt_of_le_of_ne (not_lt.mp hi) (r.2.2 i)⟩, by
          constructor <;> (
            intro i
            by_cases hi : i ∈ reps
            · have hnot : r.1 i ∉ reps := by
                simp only [reps, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                rw [r.2.1 i]
                exact not_lt.mpr hi.le
              simp [hi, hnot, r.2.1 i]
            · have hri : r.1 i ∈ reps := by
                simp only [reps, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                rw [r.2.1 i]
                exact lt_of_le_of_ne (not_lt.mp hi) (r.2.2 i)
              simp [hi, hri])⟩
        left_inv := fun ⟨w, hw, _⟩ => by
          apply Subtype.ext
          funext i
          by_cases hi : i ∈ reps
          · simp [hi]
          · simp [hi, hw i]
        right_inv := fun f => by
          funext ⟨i, hi⟩
          simp [hi] }
    have h1 := Fintype.card_congr e
    rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hcard_reps] at h1
    exact h1
  · rw [if_neg hrp]
    by_cases hshare : ∃ i, r.1 i = p.1 i
    · rw [if_pos hshare]
      rcases hshare with ⟨a, ha⟩
      have hconn : ∀ w : Fin 6 → Fin 3, (∀ i, w (r.1 i) = w i) → (∀ i, w (p.1 i) = w i) →
          ∀ x y : Fin 6, x ≠ a → x ≠ r.1 a → y ≠ a → y ≠ r.1 a → w x = w y := by
        intro w hwr hwp x y hxa hxra hya hyra
        have hex : ∃ u : Fin 6, r.1 u ≠ p.1 u := by
          by_contra hall
          push Not at hall
          exact hrp (Subtype.ext (funext hall))
        rcases hex with ⟨u, hu⟩
        have hua : u ≠ a := fun h => hu (h ▸ ha)
        have hura : u ≠ r.1 a := fun h => by
          apply hu
          rw [h, r.2.1 a, ha, p.2.1 a]
        have hru_ne_a : r.1 u ≠ a := fun h => hura (by rw [← h, r.2.1 u])
        have hru_ne_ra : r.1 u ≠ r.1 a := fun h => hua (by have := congrArg r.1 h; rwa [r.2.1 u, r.2.1 a] at this)
        have hpu_ne_a : p.1 u ≠ a := fun h => hura (by rw [ha, ← h, p.2.1 u])
        have hpu_ne_ra : p.1 u ≠ r.1 a := fun h => hua (by rw [ha] at h; have := congrArg p.1 h; rwa [p.2.1 u, p.2.1 a] at this)
        have hrpu_ne_a : r.1 (p.1 u) ≠ a := fun h => hpu_ne_ra (by rw [← h, r.2.1])
        have hrpu_ne_ra : r.1 (p.1 u) ≠ r.1 a := fun h => hpu_ne_a (by have := congrArg r.1 h; rwa [r.2.1, r.2.1] at this)
        have hdistinct : ({a, r.1 a, u, r.1 u, p.1 u, r.1 (p.1 u)} : Finset (Fin 6)) = Finset.univ := by
          apply Finset.eq_univ_of_card
          have h1 : r.1 (p.1 u) ≠ p.1 u := r.2.2 (p.1 u)
          have h2 : r.1 (p.1 u) ≠ r.1 u := fun h => by
            have := congrArg r.1 h; rw [r.2.1, r.2.1] at this; exact p.2.2 u this
          have h3 : r.1 (p.1 u) ≠ u := fun h => by
            have := congrArg r.1 h; rw [r.2.1] at this; exact hu this.symm
          have h4 : p.1 u ≠ r.1 u := hu.symm
          have h5 : p.1 u ≠ u := p.2.2 u
          have h6 : r.1 u ≠ u := r.2.2 u
          have h7 : r.1 a ≠ a := r.2.2 a
          simp [Finset.card_insert_of_notMem, h7.symm, hua.symm, hura.symm, hru_ne_a.symm, hru_ne_ra.symm,
            hpu_ne_a.symm, hpu_ne_ra.symm, hrpu_ne_a.symm, hrpu_ne_ra.symm, h1.symm, h2.symm, h3.symm,
            h4.symm, h5.symm, h6.symm]
        have hmem (z : Fin 6) (hz1 : z ≠ a) (hz2 : z ≠ r.1 a) : w z = w u := by
          have hz : z ∈ ({a, r.1 a, u, r.1 u, p.1 u, r.1 (p.1 u)} : Finset (Fin 6)) := by
            rw [hdistinct]; exact Finset.mem_univ z
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hz1 rfl).elim
          · exact (hz2 rfl).elim
          · rfl
          · exact hwr u
          · exact hwp u
          · rw [hwr (p.1 u), hwp u]
        rw [hmem x hxa hxra, hmem y hya hyra]
      have hex_b : ∃ b : Fin 6, b ≠ a ∧ b ≠ r.1 a := by
        have hcard : ({a, r.1 a} : Finset (Fin 6)).card ≤ 2 := Finset.card_le_two
        have hne : (Finset.univ \ ({a, r.1 a} : Finset (Fin 6))).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        rcases hne with ⟨b, hb⟩
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hb
        exact ⟨b, hb⟩
      rcases hex_b with ⟨b, hba, hbra⟩
      let e : { w : Fin 6 → Fin 3 // (∀ i, w (r.1 i) = w i) ∧ (∀ i, w (p.1 i) = w i) } ≃ (Fin 3 × Fin 3) :=
        { toFun := fun w => (w.1 a, w.1 b)
          invFun := fun cd => ⟨fun i => if i = a ∨ i = r.1 a then cd.1 else cd.2, by
            constructor
            · intro i
              by_cases hi : i = a ∨ i = r.1 a
              · rcases hi with rfl | rfl
                · simp
                · simp [r.2.1 a]
              · push Not at hi
                have hri : ¬ (r.1 i = a ∨ r.1 i = r.1 a) := by
                  rintro (h1 | h2)
                  · exact hi.2 (by rw [← h1, r.2.1 i])
                  · exact hi.1 (by have := congrArg r.1 h2; rwa [r.2.1 i, r.2.1 a] at this)
                simp [hi.1, hi.2, hri]
            · intro i
              by_cases hi : i = a ∨ i = r.1 a
              · rcases hi with rfl | rfl
                · simp [← ha]
                · simp [ha, p.2.1 a]
              · push Not at hi
                have hpi : ¬ (p.1 i = a ∨ p.1 i = r.1 a) := by
                  rintro (h1 | h2)
                  · exact hi.2 (by rw [ha, ← h1, p.2.1 i])
                  · exact hi.1 (by rw [ha] at h2; have := congrArg p.1 h2; rwa [p.2.1 i, p.2.1 a] at this)
                simp [hi.1, hi.2, hpi]⟩
          left_inv := fun ⟨w, hwr, hwp⟩ => by
            apply Subtype.ext
            funext i
            by_cases hi : i = a ∨ i = r.1 a
            · rcases hi with rfl | rfl
              · simp
              · simp [hwr a]
            · push Not at hi
              simp only [ite_eq_right_iff.mpr fun h => absurd h (not_or.mpr hi)]
              exact (hconn w hwr hwp i b hi.1 hi.2 hba hbra).symm
          right_inv := fun ⟨c, d⟩ => by
            simp [hba, hbra] }
      have h1 := Fintype.card_congr e
      rw [Fintype.card_subtype, Fintype.card_prod, Fintype.card_fin] at h1
      exact h1
    · rw [if_neg hshare]
      push Not at hshare
      have hall : ∀ w : Fin 6 → Fin 3, (∀ i, w (r.1 i) = w i) → (∀ i, w (p.1 i) = w i) →
          ∀ x : Fin 6, w x = w 0 := by
        intro w hwr hwp x
        let x0 : Fin 6 := 0
        let x1 : Fin 6 := r.1 x0
        let x2 : Fin 6 := p.1 x1
        let x3 : Fin 6 := r.1 x2
        let x4 : Fin 6 := p.1 x3
        let x5 : Fin 6 := r.1 x4
        have h01 : x1 ≠ x0 := r.2.2 x0
        have h12 : x2 ≠ x1 := p.2.2 x1
        have h02 : x2 ≠ x0 := fun h => hshare x1 (by rw [r.2.1 x0]; exact h.symm)
        have h23 : x3 ≠ x2 := r.2.2 x2
        have h13 : x3 ≠ x1 := fun h => h02 (by have := congrArg r.1 h; rwa [r.2.1 x2, r.2.1 x0] at this)
        have h03 : x3 ≠ x0 := fun h => h12 (by have := congrArg r.1 h; rwa [r.2.1 x2] at this)
        have h04 : x4 ≠ x0 := by
          intro h40
          have hclosed_r : ∀ z ∈ ({x0, x1, x2, x3} : Finset (Fin 6)), r.1 z ∈ ({x0, x1, x2, x3} : Finset (Fin 6)) := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (r.2.1 x0)
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact Or.inr (Or.inr (Or.inl (r.2.1 x2)))
          have hclosed_p : ∀ z ∈ ({x0, x1, x2, x3} : Finset (Fin 6)), p.1 z ∈ ({x0, x1, x2, x3} : Finset (Fin 6)) := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inr (Or.inr (by rw [← h40, p.2.1 x3])))
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl (p.2.1 x1))
            · exact Or.inl h40
          have hcard4 : ({x0, x1, x2, x3} : Finset (Fin 6)).card = 4 := by
            simp [Finset.card_insert_of_notMem, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
          let rest := Finset.univ \ ({x0, x1, x2, x3} : Finset (Fin 6))
          have hcard_rest : rest.card = 2 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard4]
          rcases Finset.card_eq_two.mp hcard_rest with ⟨u, v, huv, hrest_eq⟩
          have hu_mem : u ∈ rest := by rw [hrest_eq]; simp
          have hru_mem : r.1 u ∈ rest := by
            simp only [rest, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu_mem ⊢
            intro hmem
            have := hclosed_r (r.1 u) hmem
            rw [r.2.1 u] at this
            exact hu_mem this
          have hpu_mem : p.1 u ∈ rest := by
            simp only [rest, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu_mem ⊢
            intro hmem
            have := hclosed_p (p.1 u) hmem
            rw [p.2.1 u] at this
            exact hu_mem this
          rw [hrest_eq] at hru_mem hpu_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hru_mem hpu_mem
          have hru_eq : r.1 u = v := hru_mem.resolve_left (r.2.2 u)
          have hpu_eq : p.1 u = v := hpu_mem.resolve_left (p.2.2 u)
          exact hshare u (hru_eq.trans hpu_eq.symm)
        have h14 : x4 ≠ x1 := fun h => h23 (by have := congrArg p.1 h; rwa [p.2.1 x3] at this)
        have h24 : x4 ≠ x2 := fun h => h13 (by have := congrArg p.1 h; rwa [p.2.1 x3, p.2.1 x1] at this)
        have h34 : x4 ≠ x3 := p.2.2 x3
        have h45 : x5 ≠ x4 := r.2.2 x4
        have h35 : x5 ≠ x3 := fun h => h24 (by have := congrArg r.1 h; rwa [r.2.1 x4, r.2.1 x2] at this)
        have h25 : x5 ≠ x2 := fun h => h34 (by have := congrArg r.1 h; rwa [r.2.1 x4] at this)
        have h15 : x5 ≠ x1 := fun h => h04 (by have := congrArg r.1 h; rwa [r.2.1 x4, r.2.1 x0] at this)
        have h05 : x5 ≠ x0 := fun h => h14 (by have := congrArg r.1 h; rwa [r.2.1 x4] at this)
        have huniv : ({x0, x1, x2, x3, x4, x5} : Finset (Fin 6)) = Finset.univ := by
          apply Finset.eq_univ_of_card
          simp [Finset.card_insert_of_notMem, h01.symm, h02.symm, h03.symm, h04.symm, h05.symm,
            h12.symm, h13.symm, h14.symm, h15.symm, h23.symm, h24.symm, h25.symm,
            h34.symm, h35.symm, h45.symm]
        have hx : x ∈ ({x0, x1, x2, x3, x4, x5} : Finset (Fin 6)) := by
          rw [huniv]; exact Finset.mem_univ x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact hwr x0
        · rw [hwp x1, hwr x0]
        · rw [hwr x2, hwp x1, hwr x0]
        · rw [hwp x3, hwr x2, hwp x1, hwr x0]
        · rw [hwr x4, hwp x3, hwr x2, hwp x1, hwr x0]
      let e : { w : Fin 6 → Fin 3 // (∀ i, w (r.1 i) = w i) ∧ (∀ i, w (p.1 i) = w i) } ≃ Fin 3 :=
        { toFun := fun w => w.1 0
          invFun := fun c => ⟨fun _ => c, ⟨fun _ => rfl, fun _ => rfl⟩⟩
          left_inv := fun ⟨w, hwr, hwp⟩ => Subtype.ext (funext fun x => (hall w hwr hwp x).symm)
          right_inv := fun _ => rfl }
      have h1 := Fintype.card_congr e
      rw [Fintype.card_subtype, Fintype.card_fin] at h1
      exact h1

/-- The 15 fixed-point-free involutions on `Fin 6`, indexed by `Fin 15`. -/
private def fpf6Table : Fin 15 → (Fin 6 → Fin 6)
  | 0  => ![1, 0, 3, 2, 5, 4]
  | 1  => ![1, 0, 4, 5, 2, 3]
  | 2  => ![1, 0, 5, 4, 3, 2]
  | 3  => ![2, 3, 0, 1, 5, 4]
  | 4  => ![2, 4, 0, 5, 1, 3]
  | 5  => ![2, 5, 0, 4, 3, 1]
  | 6  => ![3, 2, 1, 0, 5, 4]
  | 7  => ![3, 4, 5, 0, 1, 2]
  | 8  => ![3, 5, 4, 0, 2, 1]
  | 9  => ![4, 2, 1, 5, 0, 3]
  | 10 => ![4, 3, 5, 1, 0, 2]
  | 11 => ![4, 5, 3, 2, 0, 1]
  | 12 => ![5, 2, 1, 4, 3, 0]
  | 13 => ![5, 3, 4, 1, 2, 0]
  | 14 => ![5, 4, 3, 2, 1, 0]

private theorem fpf6Table_valid (k : Fin 15) :
    (∀ i, fpf6Table k (fpf6Table k i) = i) ∧ (∀ i, fpf6Table k i ≠ i) := by
  fin_cases k <;> decide

private def fpf6Code (p : FPFInv 6) : Fin 15 :=
  match p.1 0, p.1 (if p.1 0 = 1 then 2 else 1) with
  | 1, 3 => 0  | 1, 4 => 1  | 1, _ => 2
  | 2, 3 => 3  | 2, 4 => 4  | 2, _ => 5
  | 3, 2 => 6  | 3, 4 => 7  | 3, _ => 8
  | 4, 2 => 9  | 4, 3 => 10 | 4, _ => 11
  | _, 2 => 12 | _, 3 => 13 | _, _ => 14

/-- Any fixed-point-free involution on `Fin 6` is uniquely determined by `p 0` and `p b` (where `b` is
the least index outside `{0, p 0}`). -/
private theorem fpf6_eq_of_two (p q : FPFInv 6) (h0 : p.1 0 = q.1 0)
    (hb : p.1 (if p.1 0 = 1 then 2 else 1) = q.1 (if p.1 0 = 1 then 2 else 1)) : p = q := by
  let a := p.1 0
  let b : Fin 6 := if a = 1 then 2 else 1
  have ha0 : a ≠ 0 := p.2.2 0
  have hb0 : b ≠ 0 := by dsimp [b]; split_ifs <;> decide
  have hba : b ≠ a := by
    dsimp [b]; split_ifs with h
    · rw [h]; decide
    · exact Ne.symm h
  let c := p.1 b
  have hpa : p.1 a = 0 := p.2.1 0
  have hqa : q.1 a = 0 := by dsimp only [a]; rw [h0, q.2.1 0]
  have hpc : p.1 c = b := p.2.1 b
  have hqc : q.1 c = b := by dsimp only [c, b, a]; rw [hb, q.2.1]
  have hc0 : c ≠ 0 := fun h => hba (by rw [← hpc, h])
  have hca : c ≠ a := fun h => hb0 (by have := congrArg p.1 h; rwa [p.2.1 b, p.2.1 0] at this)
  have hcb : c ≠ b := p.2.2 b
  let S : Finset (Fin 6) := {0, a, b, c}
  have hcardS : S.card = 4 := by
    simp [S, Finset.card_insert_of_notMem, ha0.symm, hb0.symm, hc0.symm, hba.symm, hca.symm, hcb.symm]
  have hcardR : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcardS]
  rcases Finset.card_eq_two.mp hcardR with ⟨d, e, hde, hR⟩
  have hclosed (f : FPFInv 6) (hf0 : f.1 0 = a) (hfa : f.1 a = 0) (hfb : f.1 b = c) (hfc : f.1 c = b)
      (z : Fin 6) (hz : z ∈ Finset.univ \ S) : f.1 z ∈ Finset.univ \ S := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hz ⊢
    intro hmem
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
    apply hz
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    rcases hmem with h1 | h1 | h1 | h1
    · exact Or.inr (Or.inl (by rw [← hf0, ← h1, f.2.1 z]))
    · exact Or.inl (by rw [← hfa, ← h1, f.2.1 z])
    · exact Or.inr (Or.inr (Or.inr (by rw [← hfb, ← h1, f.2.1 z])))
    · exact Or.inr (Or.inr (Or.inl (by rw [← hfc, ← h1, f.2.1 z])))
  have hpd : p.1 d = e := by
    have hmem := hclosed p rfl hpa rfl hpc d (by rw [hR]; simp)
    rw [hR] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left (p.2.2 d)
  have hqd : q.1 d = e := by
    have hmem := hclosed q h0.symm hqa hb.symm hqc d (by rw [hR]; simp)
    rw [hR] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left (q.2.2 d)
  have hpe : p.1 e = d := by rw [← hpd, p.2.1 d]
  have hqe : q.1 e = d := by rw [← hqd, q.2.1 d]
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ S
  · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact h0
    · rw [hpa, hqa]
    · exact hb
    · rw [hpc, hqc]
  · have hiR : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hR] at hiR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiR
    rcases hiR with rfl | rfl
    · rw [hpd, hqd]
    · rw [hpe, hqe]

private def gramVal6 (r p : FPFInv 6) : ℚ :=
  if r = p then 27 else if ∃ i, r.1 i = p.1 i then 9 else 3

private def gramVal6Code (a b : Fin 15) : ℚ :=
  if a = b then 27 else if ∃ i : Fin 6, fpf6Table a i = fpf6Table b i then 9 else 3

private def gramInvCode (a b : Fin 15) : ℚ :=
  if a = b then 8 / 105 else if ∃ i : Fin 6, fpf6Table a i = fpf6Table b i then -1 / 42 else 1 / 105

private def gramVal6Int (a b : Fin 15) : ℤ :=
  if a = b then 27 else if ∃ i : Fin 6, fpf6Table a i = fpf6Table b i then 9 else 3

private def gramInvInt (a b : Fin 15) : ℤ :=
  if a = b then 16 else if ∃ i : Fin 6, fpf6Table a i = fpf6Table b i then -5 else 2

private theorem fpf6_mul_inv_int :
    ∀ a b : Fin 15, ∑ k : Fin 15, gramVal6Int a k * gramInvInt k b = if a = b then 210 else 0 := by
  decide

private theorem fpf6_mul_inv_code (a b : Fin 15) :
    ∑ k : Fin 15, gramVal6Code a k * gramInvCode k b = if a = b then 1 else 0 := by
  have hterm (k : Fin 15) :
      gramVal6Code a k * gramInvCode k b = ((gramVal6Int a k * gramInvInt k b : ℤ) : ℚ) / 210 := by
    unfold gramVal6Code gramInvCode gramVal6Int gramInvInt
    split_ifs <;> norm_num
  simp_rw [hterm, ← Finset.sum_div, ← Int.cast_sum, fpf6_mul_inv_int a b]
  split_ifs <;> norm_num

private theorem card_and_inv_6 :
    (Fintype.card (FPFInv 6) = 15) ∧
    (∀ r q : FPFInv 6,
      ∑ p : FPFInv 6, gramVal6 r p * gramInvCoeff 6 p q = if r = q then 1 else 0) := by
  let f15 : Fin 15 → FPFInv 6 := fun k => ⟨fpf6Table k, fpf6Table_valid k⟩
  have hleft : ∀ k : Fin 15, fpf6Code (f15 k) = k := by decide
  have h0eq : ∀ p : FPFInv 6, fpf6Table (fpf6Code p) 0 = p.1 0 := by
    intro p
    have h0 : p.1 0 ≠ 0 := p.2.2 0
    unfold fpf6Code
    generalize p.1 0 = a at h0 ⊢
    generalize p.1 (if a = 1 then 2 else 1) = b
    fin_cases a <;> try exact (h0 rfl).elim
    all_goals fin_cases b <;> decide
  have hright : ∀ p : FPFInv 6, f15 (fpf6Code p) = p := by
    intro p
    apply fpf6_eq_of_two
    · exact h0eq p
    · have h0 : p.1 0 ≠ 0 := p.2.2 0
      let b0 : Fin 6 := if p.1 0 = 1 then 2 else 1
      have hne1 : p.1 b0 ≠ b0 := p.2.2 b0
      have hne2 : p.1 b0 ≠ 0 := fun h => by
        have hb0_ne : b0 ≠ p.1 0 := by
          dsimp [b0]; split_ifs with h1
          · rw [h1]; decide
          · exact fun heq => h1 heq.symm
        exact hb0_ne (by rw [← h, p.2.1 b0])
      have hne3 : p.1 b0 ≠ p.1 0 := fun h => by
        have hb0_0 : b0 ≠ 0 := by dsimp [b0]; split_ifs <;> decide
        have := congrArg p.1 h; rw [p.2.1 b0, p.2.1 0] at this; exact hb0_0 this
      change fpf6Table (fpf6Code p) (if fpf6Table (fpf6Code p) 0 = 1 then 2 else 1) =
        p.1 (if fpf6Table (fpf6Code p) 0 = 1 then 2 else 1)
      rw [h0eq p]
      dsimp only [b0] at hne1 hne2 hne3
      unfold fpf6Code
      generalize p.1 0 = a at h0 hne1 hne2 hne3 ⊢
      generalize p.1 (if a = 1 then 2 else 1) = b at hne1 hne2 hne3 ⊢
      fin_cases a <;> try exact (h0 rfl).elim
      all_goals
        fin_cases b <;> simp_all [fpf6Table]
  let e15 : Fin 15 ≃ FPFInv 6 :=
    { toFun := f15, invFun := fpf6Code, left_inv := hleft, right_inv := hright }
  refine ⟨by rw [← Fintype.card_congr e15, Fintype.card_fin], fun r q => ?_⟩
  rcases e15.surjective r with ⟨ir, rfl⟩
  rcases e15.surjective q with ⟨iq, rfl⟩
  rw [← e15.sum_comp]
  have h1 (a b : Fin 15) : gramVal6 (e15 a) (e15 b) = gramVal6Code a b := by
    unfold gramVal6 gramVal6Code
    by_cases hab : a = b
    · subst hab; simp
    · have hab' : e15 a ≠ e15 b := fun h => hab (e15.injective h)
      rw [if_neg hab', if_neg hab]; rfl
  have h2 (a b : Fin 15) : gramInvCoeff 6 (e15 a) (e15 b) = gramInvCode a b := by
    by_cases hab : a = b
    · subst hab; simp [gramInvCoeff, gramInvCode]
    · have hab' : e15 a ≠ e15 b := fun h => hab (e15.injective h)
      change (if e15 a = e15 b then (8 / 105 : ℚ) else if ∃ i, (e15 a).1 i = (e15 b).1 i then -1 / 42 else 1 / 105) =
        if a = b then 8 / 105 else if ∃ i, fpf6Table a i = fpf6Table b i then -1 / 42 else 1 / 105
      rw [if_neg hab', if_neg hab]; rfl
  simp_rw [h1, h2, e15.injective.eq_iff]
  exact fpf6_mul_inv_code ir iq

/-- Exact biorthogonality `⟨D_r, Φ(q)⟩ = δ_{rq}` for `n = 0, 2, 4, 6`. -/
theorem spinInner_pairingVec_phiVec {n : ℕ} (hn : n = 0 ∨ n = 2 ∨ n = 4 ∨ n = 6) (r q : FPFInv n) :
    spinInner (pairingVec r) (phiVec q) = if r = q then 1 else 0 := by
  unfold phiVec
  rw [spinInner_sum_right]
  have hcast : ∀ p : FPFInv n,
      spinInner (pairingVec r) (((gramInvCoeff n p q : ℚ) : ℂ) • pairingVec p) =
        ((((Finset.univ.filter fun w : Fin n → Fin 3 =>
          (∀ i, w (r.1 i) = w i) ∧ (∀ i, w (p.1 i) = w i)).card : ℚ) * gramInvCoeff n p q : ℚ) : ℂ) := by
    intro p
    rw [spinInner_smul_right, spinInner_pairingVec]
    push_cast
    ring
  simp_rw [hcast, ← Rat.cast_sum]
  rcases hn with rfl | rfl | rfl | rfl
  · rw [card_and_inv_0.2 r q]; split_ifs <;> simp
  · rw [card_and_inv_2.2 r q]; split_ifs <;> simp
  · rw [card_and_inv_4.2 r q]; split_ifs <;> simp
  · have h6 : ∀ p : FPFInv 6,
        ((Finset.univ.filter fun w : Fin 6 → Fin 3 =>
          (∀ i, w (r.1 i) = w i) ∧ (∀ i, w (p.1 i) = w i)).card : ℚ) = gramVal6 r p := by
      intro p
      rw [card_fit_both_6 r p]
      unfold gramVal6
      split_ifs <;> norm_num
    simp_rw [h6, card_and_inv_6.2 r q]
    split_ifs <;> simp

/-- For `n = 0, 2, 4, 6`, the pairing vectors `D_p` span `invSpace n`. -/
theorem span_pairingVec_eq_invSpace {n : ℕ} (hn : n = 0 ∨ n = 2 ∨ n = 4 ∨ n = 6) :
    Submodule.span ℂ (Set.range (pairingVec (n := n))) = invSpace n := by
  have hle : Submodule.span ℂ (Set.range (pairingVec (n := n))) ≤ invSpace n :=
    Submodule.span_le.mpr (by rintro _ ⟨p, rfl⟩; exact pairingVec_mem_invSpace p)
  have hlin : LinearIndependent ℂ (pairingVec (n := n)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    have h0 : spinInner (∑ p : FPFInv n, c p • pairingVec p) (phiVec q) = 0 := by
      rw [hc, spinInner_zero_left]
    rw [spinInner_sum_left] at h0
    simp_rw [spinInner_smul_left, spinInner_pairingVec_phiVec hn] at h0
    simpa using star_eq_zero.mp (by simpa using h0)
  have hrank_span : Module.finrank ℂ (Submodule.span ℂ (Set.range (pairingVec (n := n)))) =
      Fintype.card (FPFInv n) := by
    rw [finrank_span_eq_card hlin]
  have hrank_eq : Fintype.card (FPFInv n) = Module.finrank ℂ (invSpace n) := by
    rw [finrank_invSpace]
    rcases hn with rfl | rfl | rfl | rfl
    · rw [card_and_inv_0.1, weightCount_eval.1]
    · rw [card_and_inv_2.1, weightCount_eval.2.1]
    · rw [card_and_inv_4.1, weightCount_eval.2.2.1]
    · rw [card_and_inv_6.1, weightCount_eval.2.2.2]
  exact Submodule.eq_of_le_of_finrank_eq hle (hrank_span.trans hrank_eq)

/-- **Main projection formula for even `n ≤ 6`**: every basis word `e_w` equals the sum of
`Φ(q)` over all pairings `q` fitting `w`, modulo the commutator subspace `commSpace n`. -/
theorem basisVec_sub_sum_phiVec_mem_commSpace {n : ℕ} (hn : n = 0 ∨ n = 2 ∨ n = 4 ∨ n = 6)
    (w : Fin n → Fin 3) :
    basisVec w - ∑ q ∈ Finset.univ.filter (fun q : FPFInv n => ∀ i, w (q.1 i) = w i), phiVec q ∈
      commSpace n := by
  apply sub_mem_commSpace_of_spinInner_invSpace
  intro x hx
  rw [← span_pairingVec_eq_invSpace hn] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨r, rfl⟩
    rw [spinInner_basisVec_right, spinInner_sum_right]
    simp_rw [spinInner_pairingVec_phiVec hn r]
    by_cases hr : ∀ i, w (r.1 i) = w i
    · have hmem : r ∈ Finset.univ.filter (fun q : FPFInv n => ∀ i, w (q.1 i) = w i) := by
        simp [hr]
      simp [pairingVec, hr, hmem]
    · have hnot : r ∉ Finset.univ.filter (fun q : FPFInv n => ∀ i, w (q.1 i) = w i) := by
        simp [hr]
      simp [pairingVec, hr, hnot]
  · simp [spinInner_zero_left]
  · intro u v _ _ hu hv
    rw [spinInner_add_left, spinInner_add_left, hu, hv]
  · intro z u _ hu
    rw [spinInner_smul_left, spinInner_smul_left, hu]

end SpinInvariants

end J1J2NeelLRO
