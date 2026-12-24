-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Signs.Frame
import all J1J2NeelLRO.Signs.Frame

/-!
# Locality, signs and norms of the operators of the frame
-/

public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace J1J2NeelLRO

private theorem l2_opNorm_le_of_dotProduct_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : n → ℝ, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ C ^ 2 * (v ⬝ᵥ v)) : ‖A‖ ≤ C := by
  have hsq : ∀ x : n → ℝ, x ⬝ᵥ x = ∑ i, ‖x i‖ ^ 2 := fun x => Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h1 := h x.ofLp
  rw [hsq, hsq] at h1
  exact h1

private theorem dotProduct_mulVec_le_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (v : n → ℝ) : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ ‖A‖ ^ 2 * (v ⬝ᵥ v) := by
  have hsq : ∀ x : n → ℝ, x ⬝ᵥ x = ∑ i, ‖x i‖ ^ 2 := fun x => Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  rw [hsq, hsq]
  exact h

private theorem tendsto_exp_partial_sum {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Filter.Tendsto (fun N : ℕ => ∑ k ∈ range N, (k.factorial : ℝ)⁻¹ • A ^ k)
      Filter.atTop (nhds (NormedSpace.exp A)) := by
  exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).tendsto_sum_nat

private theorem hasDerivAt_exp_smul_real {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) (A * NormedSpace.exp (s • A)) s := by
  exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s

private theorem abs_entry_le_norm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (i j : n) : |A i j| ≤ ‖A‖ := by
  have h1 := dotProduct_mulVec_le_l2_opNorm A (Pi.single j (1 : ℝ))
  have he : (Pi.single j (1 : ℝ) : n → ℝ) ⬝ᵥ Pi.single j 1 = 1 := by
    simp only [dotProduct]
    rw [Fintype.sum_eq_single j (fun k hk => by simp [Pi.single_apply, hk])]
    simp [Pi.single_apply]
  have hAi : (A *ᵥ Pi.single j (1 : ℝ)) i = A i j := by
    simp only [mulVec, dotProduct]
    rw [Fintype.sum_eq_single j (fun k hk => by simp [Pi.single_apply, hk])]
    simp [Pi.single_apply]
  have hle : (A i j) ^ 2 ≤ (A *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ (A *ᵥ Pi.single j (1 : ℝ)) := by
    rw [← hAi, dotProduct, sq]
    exact Finset.single_le_sum
      (f := fun k => (A *ᵥ Pi.single j (1 : ℝ)) k * (A *ᵥ Pi.single j (1 : ℝ)) k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  have hsq_le : |A i j| ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [sq_abs]
    rw [he, mul_one] at h1
    exact hle.trans h1
  by_contra hlt
  push_neg at hlt
  nlinarith [abs_nonneg (A i j), norm_nonneg A]

private theorem continuous_matrix_entry {n : Type*} [Fintype n] [DecidableEq n] (i j : n) :
    Continuous (fun A : Matrix n n ℝ => A i j) := by
  rw [Metric.continuous_iff]
  intro A ε hε
  refine ⟨ε, hε, fun B hB => ?_⟩
  rw [dist_eq_norm] at hB
  rw [Real.dist_eq]
  calc |B i j - A i j| = |(B - A) i j| := by simp [Matrix.sub_apply]
    _ ≤ ‖B - A‖ := abs_entry_le_norm (B - A) i j
    _ < ε := hB

private def entryCLM {n : Type*} [Fintype n] [DecidableEq n] (i j : n) : Matrix n n ℝ →L[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_matrix_entry i j

private theorem norm_one_le_one {n : Type*} [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
  refine l2_opNorm_le_of_dotProduct_le zero_le_one fun v => ?_
  simp [Matrix.one_mulVec]

private theorem hasDerivAt_finset_sum {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℝ → ℝ) (f' : α → ℝ) (x : ℝ)
    (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun r => ∑ i ∈ s, f i r) (∑ i ∈ s, f' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem mat_pow_nonneg {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : n) : 0 ≤ (A ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ => mul_nonneg (ih i m) (hA m j)

private theorem swap_swap_apply {α : Type*} [DecidableEq α] (a b x : α) :
    Equiv.swap a b (Equiv.swap a b x) = x := by
  by_cases h1 : x = a
  · subst h1; simp
  · by_cases h2 : x = b
    · subst h2; simp
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- A matrix that is dominated entry by entry has a smaller operator norm. -/
theorem norm_le_of_abs_le {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ} (h : ∀ i j, |A i j| ≤ B i j) : ‖A‖ ≤ ‖B‖ := by
  refine l2_opNorm_le_of_dotProduct_le (norm_nonneg B) fun v => ?_
  let w : n → ℝ := fun j => |v j|
  have hw : w ⬝ᵥ w = v ⬝ᵥ v := by
    simp only [dotProduct, w]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sq, ← sq, sq_abs]
  have hcoord : ∀ i, |(A *ᵥ v) i| ≤ (B *ᵥ w) i := fun i => by
    calc |(A *ᵥ v) i| = |∑ j, A i j * v j| := by simp [mulVec, dotProduct]
      _ ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |A i j| * |v j| := by simp [abs_mul]
      _ ≤ ∑ j, B i j * w j := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (h i j) (abs_nonneg (v j))
      _ = (B *ᵥ w) i := by simp [mulVec, dotProduct]
  calc (A *ᵥ v) ⬝ᵥ (A *ᵥ v)
      = ∑ i, |(A *ᵥ v) i| * |(A *ᵥ v) i| := by
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sq, ← sq, sq_abs]
    _ ≤ ∑ i, (B *ᵥ w) i * (B *ᵥ w) i := Finset.sum_le_sum fun i _ =>
        mul_le_mul (hcoord i) (hcoord i) (abs_nonneg _) (le_trans (abs_nonneg _) (hcoord i))
    _ = (B *ᵥ w) ⬝ᵥ (B *ᵥ w) := rfl
    _ ≤ ‖B‖ ^ 2 * (w ⬝ᵥ w) := dotProduct_mulVec_le_l2_opNorm B w
    _ = ‖B‖ ^ 2 * (v ⬝ᵥ v) := by rw [hw]

/-- For a symmetric matrix with `A ≤ λ` and `t ≥ 0` the norm of `e^(tA)` is at most `e^(tλ)`. -/
theorem norm_exp_le {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) {lam t : ℝ} (ht : 0 ≤ t)
    (h : ∀ v : n → ℝ, v ⬝ᵥ A *ᵥ v ≤ lam * (v ⬝ᵥ v)) : ‖NormedSpace.exp (t • A)‖ ≤ Real.exp (t * lam) := by
  have _ := hA
  refine l2_opNorm_le_of_dotProduct_le (Real.exp_nonneg (t * lam)) fun v => ?_
  let u : ℝ → n → ℝ := fun s => NormedSpace.exp (s • A) *ᵥ v
  let q : ℝ → ℝ := fun s => u s ⬝ᵥ u s
  let g : ℝ → ℝ := fun s => Real.exp (-2 * lam * s) * q s
  have hentry : ∀ s i j, HasDerivAt (fun r => NormedSpace.exp (r • A) i j)
      ((A * NormedSpace.exp (s • A)) i j) s := fun s i j =>
    (entryCLM i j).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_real A s)
  have hu : ∀ s i, HasDerivAt (fun r => u r i) ((A *ᵥ u s) i) s := fun s i => by
    have h1 : HasDerivAt (fun r => ∑ j, NormedSpace.exp (r • A) i j * v j)
        (∑ j, (A * NormedSpace.exp (s • A)) i j * v j) s :=
      hasDerivAt_finset_sum Finset.univ (fun j r => NormedSpace.exp (r • A) i j * v j)
        (fun j => (A * NormedSpace.exp (s • A)) i j * v j) s
        (fun j _ => (hentry s i j).mul_const (v j))
    have h2 : ∑ j, (A * NormedSpace.exp (s • A)) i j * v j = (A *ᵥ u s) i := by
      change ((A * NormedSpace.exp (s • A)) *ᵥ v) i = (A *ᵥ (NormedSpace.exp (s • A) *ᵥ v)) i
      rw [Matrix.mulVec_mulVec]
    rw [h2] at h1
    exact h1
  have hq : ∀ s, HasDerivAt q (2 * (u s ⬝ᵥ A *ᵥ u s)) s := fun s => by
    have h1 : HasDerivAt (fun r => ∑ i, u r i * u r i)
        (∑ i, ((A *ᵥ u s) i * u s i + u s i * (A *ᵥ u s) i)) s :=
      hasDerivAt_finset_sum Finset.univ (fun i r => u r i * u r i)
        (fun i => (A *ᵥ u s) i * u s i + u s i * (A *ᵥ u s) i) s
        (fun i _ => (hu s i).mul (hu s i))
    have h2 : ∑ i, ((A *ᵥ u s) i * u s i + u s i * (A *ᵥ u s) i) = 2 * (u s ⬝ᵥ A *ᵥ u s) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h2] at h1
    exact h1
  have hg : ∀ s, HasDerivAt g
      (2 * Real.exp (-2 * lam * s) * (u s ⬝ᵥ A *ᵥ u s - lam * (u s ⬝ᵥ u s))) s := fun s => by
    have hexp : HasDerivAt (fun r => Real.exp (-2 * lam * r))
        (Real.exp (-2 * lam * s) * ((-2 * lam) * 1)) s :=
      ((hasDerivAt_id s).const_mul (-2 * lam)).exp
    have hmul := hexp.mul (hq s)
    convert hmul using 1
    dsimp only [q]
    ring
  have hanti : Antitone g := antitone_of_deriv_nonpos
    (fun s => (hg s).differentiableAt)
    (fun s => by
      rw [(hg s).deriv]
      have hle : u s ⬝ᵥ A *ᵥ u s - lam * (u s ⬝ᵥ u s) ≤ 0 := sub_nonpos.mpr (h (u s))
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle)
  have hg0 : g 0 = v ⬝ᵥ v := by
    simp only [g, q, u, mul_zero, Real.exp_zero, one_mul, zero_smul, NormedSpace.exp_zero,
      Matrix.one_mulVec]
  have hgt : Real.exp (-2 * lam * t) * (u t ⬝ᵥ u t) ≤ v ⬝ᵥ v := by
    have h1 := hanti ht
    rw [hg0] at h1
    exact h1
  have hmul_pos := mul_le_mul_of_nonneg_left hgt (Real.exp_nonneg (2 * lam * t))
  have hcancel : Real.exp (2 * lam * t) * (Real.exp (-2 * lam * t) * (u t ⬝ᵥ u t)) = u t ⬝ᵥ u t := by
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : 2 * lam * t + -2 * lam * t = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  have hsq : Real.exp (2 * lam * t) = Real.exp (t * lam) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hcancel, hsq] at hmul_pos
  exact hmul_pos

theorem exp_nonneg_entries {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (i j : n) :
    0 ≤ NormedSpace.exp A i j := by
  have htend : Filter.Tendsto (fun N : ℕ => (∑ k ∈ range N, (k.factorial : ℝ)⁻¹ • A ^ k) i j)
      Filter.atTop (nhds (NormedSpace.exp A i j)) :=
    ((continuous_matrix_entry i j).tendsto (NormedSpace.exp A)).comp (tendsto_exp_partial_sum A)
  refine ge_of_tendsto' htend fun N => ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (mat_pow_nonneg hA k i j)

namespace Frame
variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {𝓕 : Frame V E ι}

theorem IsLocal.commute {S S' : Finset V} (h : Disjoint S S') {A B : ROp V} (hA : IsLocal S A) (hB : IsLocal S' B) : A * B = B * A := by
  ext x y
  simp only [Matrix.mul_apply]
  let z₁ : Conf V := fun v => if v ∈ S then y v else x v
  let z₂ : Conf V := fun v => if v ∈ S' then y v else x v
  have h1 : ∑ z, A x z * B z y = A x z₁ * B z₁ y := by
    refine Fintype.sum_eq_single z₁ fun z hz => ?_
    have hex : ∃ v, z v ≠ z₁ v := by
      by_contra hall
      push_neg at hall
      exact hz (funext hall)
    obtain ⟨v, hv⟩ := hex
    by_cases hvS : v ∈ S
    · have hvS' : v ∉ S' := Finset.disjoint_left.mp h hvS
      have hzy : z v ≠ y v := by simpa [z₁, hvS] using hv
      rw [hB.1 z y ⟨v, hvS', hzy⟩, mul_zero]
    · have hxz : x v ≠ z v := by simpa [z₁, hvS] using hv.symm
      rw [hA.1 x z ⟨v, hvS, hxz⟩, zero_mul]
  have h2 : ∑ z, B x z * A z y = B x z₂ * A z₂ y := by
    refine Fintype.sum_eq_single z₂ fun z hz => ?_
    have hex : ∃ v, z v ≠ z₂ v := by
      by_contra hall
      push_neg at hall
      exact hz (funext hall)
    obtain ⟨v, hv⟩ := hex
    by_cases hvS' : v ∈ S'
    · have hvS : v ∉ S := Finset.disjoint_right.mp h hvS'
      have hzy : z v ≠ y v := by simpa [z₂, hvS'] using hv
      rw [hA.1 z y ⟨v, hvS, hzy⟩, mul_zero]
    · have hxz : x v ≠ z v := by simpa [z₂, hvS'] using hv.symm
      rw [hB.1 x z ⟨v, hvS', hxz⟩, zero_mul]
  rw [h1, h2]
  by_cases hxy : ∀ v, v ∉ S → v ∉ S' → x v = y v
  · have hAeq : A x z₁ = A z₂ y := by
      refine hA.2 x z₁ z₂ y (fun v hv => by simp [z₁, hv]) (fun v hv => ?_) (fun v hv => ?_)
      · by_cases hv' : v ∈ S'
        · simp [z₂, hv']
        · simp [z₂, hv', hxy v hv hv']
      · have hv' : v ∉ S' := Finset.disjoint_left.mp h hv
        simp [z₁, z₂, hv, hv']
    have hBeq : B z₁ y = B x z₂ := by
      refine hB.2 z₁ y x z₂ (fun v hv' => ?_) (fun v hv' => by simp [z₂, hv']) (fun v hv' => ?_)
      · by_cases hv : v ∈ S
        · simp [z₁, hv]
        · simp [z₁, hv, hxy v hv hv']
      · have hv : v ∉ S := Finset.disjoint_right.mp h hv'
        simp [z₁, z₂, hv, hv']
    rw [hAeq, hBeq, mul_comm]
  · push_neg at hxy
    obtain ⟨v, hvS, hvS', hne⟩ := hxy
    have hB0 : B z₁ y = 0 := hB.1 z₁ y ⟨v, hvS', by simpa [z₁, hvS] using hne⟩
    have hA0 : A z₂ y = 0 := hA.1 z₂ y ⟨v, hvS, by simpa [z₂, hvS'] using hne⟩
    rw [hB0, hA0, mul_zero, mul_zero]

theorem IsLocal.mul {S : Finset V} {A B : ROp V} (hA : IsLocal S A) (hB : IsLocal S B) : IsLocal S (A * B) := by
  refine ⟨fun x y ⟨v, hv, hne⟩ => ?_, fun x y x' y' hxy hx'y' hS => ?_⟩
  · simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hxz : x v = z v
    · have hzy : z v ≠ y v := by rwa [← hxz]
      rw [hB.1 z y ⟨v, hv, hzy⟩, mul_zero]
    · rw [hA.1 x z ⟨v, hv, hxz⟩, zero_mul]
  · simp only [Matrix.mul_apply]
    let e : Conf V ≃ Conf V :=
      { toFun := fun z v => if v ∈ S then z v else Bool.xor (z v) (Bool.xor (x v) (x' v))
        invFun := fun z v => if v ∈ S then z v else Bool.xor (z v) (Bool.xor (x v) (x' v))
        left_inv := fun z => funext fun v => by
          by_cases hv : v ∈ S
          · simp [hv]
          · simp only [if_neg hv]
            cases z v <;> cases x v <;> cases x' v <;> rfl
        right_inv := fun z => funext fun v => by
          by_cases hv : v ∈ S
          · simp [hv]
          · simp only [if_neg hv]
            cases z v <;> cases x v <;> cases x' v <;> rfl }
    refine Fintype.sum_equiv e (fun z => A x z * B z y) (fun z => A x' z * B z y') fun z => ?_
    by_cases hz : ∀ v, v ∉ S → z v = x v
    · have hez : ∀ v, v ∉ S → e z v = x' v := fun v hv => by
        simp only [e, Equiv.coe_fn_mk, if_neg hv, hz v hv]
        cases x v <;> cases x' v <;> rfl
      have hAeq : A x z = A x' (e z) :=
        hA.2 x z x' (e z) (fun v hv => (hz v hv).symm) (fun v hv => (hez v hv).symm)
          (fun v hv => ⟨(hS v hv).1, by simp [e, hv]⟩)
      have hBeq : B z y = B (e z) y' :=
        hB.2 z y (e z) y' (fun v hv => (hz v hv).trans (hxy v hv))
          (fun v hv => (hez v hv).trans (hx'y' v hv))
          (fun v hv => ⟨by simp [e, hv], (hS v hv).2⟩)
      rw [hAeq, hBeq]
    · push_neg at hz
      obtain ⟨v, hv, hne⟩ := hz
      have hAxz : A x z = 0 := hA.1 x z ⟨v, hv, hne.symm⟩
      have hne' : x' v ≠ e z v := by
        have hval : e z v = Bool.xor (z v) (Bool.xor (x v) (x' v)) := by
          simp only [e, Equiv.coe_fn_mk, if_neg hv]
        rw [hval]
        cases hzv : z v <;> cases hxv : x v <;> cases hx'v : x' v <;> simp_all
      have hAx'z : A x' (e z) = 0 := hA.1 x' (e z) ⟨v, hv, hne'⟩
      rw [hAxz, hAx'z, zero_mul, zero_mul]

theorem IsLocal.add {S : Finset V} {A B : ROp V} (hA : IsLocal S A) (hB : IsLocal S B) : IsLocal S (A + B) :=
  ⟨fun x y h => by simp [Matrix.add_apply, hA.1 x y h, hB.1 x y h],
   fun x y x' y' h1 h2 h3 => by simp [Matrix.add_apply, hA.2 x y x' y' h1 h2 h3, hB.2 x y x' y' h1 h2 h3]⟩

theorem IsLocal.smul {S : Finset V} {A : ROp V} (hA : IsLocal S A) (c : ℝ) : IsLocal S (c • A) :=
  ⟨fun x y h => by simp [Matrix.smul_apply, hA.1 x y h],
   fun x y x' y' h1 h2 h3 => by simp [Matrix.smul_apply, hA.2 x y x' y' h1 h2 h3]⟩

theorem IsLocal.one (S : Finset V) : IsLocal S (1 : ROp V) := by
  refine ⟨fun x y ⟨v, _, hne⟩ => ?_, fun x y x' y' hxy hx'y' hS => ?_⟩
  · simp only [Matrix.one_apply]
    rw [if_neg]
    intro h
    exact hne (congrFun h v)
  · simp only [Matrix.one_apply]
    apply if_congr _ rfl rfl
    constructor <;> intro h <;> ext v <;> by_cases hv : v ∈ S
    · rw [← (hS v hv).1, ← (hS v hv).2, h]
    · exact hx'y' v hv
    · rw [(hS v hv).1, (hS v hv).2, h]
    · exact hxy v hv

theorem IsLocal.mono {S S' : Finset V} (h : S ⊆ S') {A : ROp V} (hA : IsLocal S A) : IsLocal S' A := by
  refine ⟨fun x y ⟨v, hv, hne⟩ => hA.1 x y ⟨v, fun hvS => hv (h hvS), hne⟩, fun x y x' y' hxy hx'y' hS' => ?_⟩
  by_cases hxyS : ∀ v, v ∉ S → x v = y v
  · have hx'y'S : ∀ v, v ∉ S → x' v = y' v := fun v hv => by
      by_cases hv' : v ∈ S'
      · rw [← (hS' v hv').1, ← (hS' v hv').2, hxyS v hv]
      · exact hx'y' v hv'
    exact hA.2 x y x' y' hxyS hx'y'S fun v hv => hS' v (h hv)
  · push_neg at hxyS
    obtain ⟨v, hvS, hne⟩ := hxyS
    have hv' : v ∈ S' := by
      by_contra hnot
      exact hne (hxy v hnot)
    have hne' : x' v ≠ y' v := by
      rw [← (hS' v hv').1, ← (hS' v hv').2]
      exact hne
    rw [hA.1 x y ⟨v, hvS, hne⟩, hA.1 x' y' ⟨v, hvS, hne'⟩]

theorem IsLocal.sum {κ : Type*} {S : Finset V} (s : Finset κ) {A : κ → ROp V} (hA : ∀ k ∈ s, IsLocal S (A k)) :
    IsLocal S (∑ k ∈ s, A k) :=
  ⟨fun x y h => by
      simp only [Matrix.sum_apply]
      exact Finset.sum_eq_zero fun k hk => (hA k hk).1 x y h,
   fun x y x' y' h1 h2 h3 => by
      simp only [Matrix.sum_apply]
      exact Finset.sum_congr rfl fun k hk => (hA k hk).2 x y x' y' h1 h2 h3⟩

private theorem IsLocal.zero (S : Finset V) : IsLocal S (0 : ROp V) :=
  ⟨by simp, by simp⟩

private theorem IsLocal.sub {S : Finset V} {A B : ROp V} (hA : IsLocal S A) (hB : IsLocal S B) :
    IsLocal S (A - B) :=
  ⟨fun x y h => by simp [Matrix.sub_apply, hA.1 x y h, hB.1 x y h],
   fun x y x' y' h1 h2 h3 => by simp [Matrix.sub_apply, hA.2 x y x' y' h1 h2 h3, hB.2 x y x' y' h1 h2 h3]⟩

private theorem IsLocal.list_prod {S : Finset V} {l : List (ROp V)} (hl : ∀ A ∈ l, IsLocal S A) :
    IsLocal S l.prod := by
  induction l with
  | nil =>
    rw [List.prod_nil]
    exact IsLocal.one S
  | cons A t ih =>
    rw [List.prod_cons]
    exact (hl A List.mem_cons_self).mul (ih fun B hB => hl B (List.mem_cons_of_mem A hB))

theorem bond_isLocal (hF : 𝓕.IsGood) {S : Finset V} {e : E} (he : e ∈ 𝓕.inside S) : IsLocal S (𝓕.bond e) := by
  have _ := hF
  simp only [inside, mem_filter, mem_univ, true_and] at he
  obtain ⟨hfst, hsnd⟩ := he
  refine ⟨fun x y ⟨v, hv, hne⟩ => ?_, fun x y x' y' hxy hx'y' hS => ?_⟩
  · simp only [bond]
    rw [if_neg]
    rintro ⟨_, rfl | rfl⟩
    · exact hne rfl
    · have h1 : v ≠ 𝓕.fst e := fun h => hv (h ▸ hfst)
      have h2 : v ≠ 𝓕.snd e := fun h => hv (h ▸ hsnd)
      exact hne (by simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2])
  · simp only [bond]
    apply if_congr _ rfl rfl
    have hne_iff : (x (𝓕.fst e) ≠ x (𝓕.snd e)) ↔ (x' (𝓕.fst e) ≠ x' (𝓕.snd e)) := by
      rw [(hS _ hfst).1, (hS _ hsnd).1]
    have heq_iff : (y = x) ↔ (y' = x') := by
      constructor <;> intro h <;> ext v <;> by_cases hv : v ∈ S
      · rw [← (hS v hv).2, ← (hS v hv).1, h]
      · exact (hx'y' v hv).symm
      · rw [(hS v hv).2, (hS v hv).1, h]
      · exact (hxy v hv).symm
    have hswap_mem : ∀ v ∈ S, Equiv.swap (𝓕.fst e) (𝓕.snd e) v ∈ S := fun v hv => by
      by_cases h1 : v = 𝓕.fst e
      · subst h1; simpa using hsnd
      · by_cases h2 : v = 𝓕.snd e
        · subst h2; simpa using hfst
        · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hv
    have hswap_iff : (y = x ∘ Equiv.swap (𝓕.fst e) (𝓕.snd e)) ↔ (y' = x' ∘ Equiv.swap (𝓕.fst e) (𝓕.snd e)) := by
      constructor <;> intro h <;> ext v <;> by_cases hv : v ∈ S
      · have hsv := hswap_mem v hv
        rw [← (hS v hv).2, Function.comp_apply, ← (hS _ hsv).1]
        exact congrFun h v
      · have h1 : v ≠ 𝓕.fst e := fun heq => hv (heq ▸ hfst)
        have h2 : v ≠ 𝓕.snd e := fun heq => hv (heq ▸ hsnd)
        simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact (hx'y' v hv).symm
      · have hsv := hswap_mem v hv
        rw [(hS v hv).2, Function.comp_apply, (hS _ hsv).1]
        exact congrFun h v
      · have h1 : v ≠ 𝓕.fst e := fun heq => hv (heq ▸ hfst)
        have h2 : v ≠ 𝓕.snd e := fun heq => hv (heq ▸ hsnd)
        simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact (hxy v hv).symm
    tauto

theorem flipR_isLocal (hF : 𝓕.IsGood) (i : ι) : IsLocal (𝓕.core i) (𝓕.flipR i) := by
  refine ⟨fun x y ⟨v, hv, hne⟩ => ?_, fun x y x' y' hxy hx'y' hS => ?_⟩
  · simp only [flipR]
    rw [if_neg]
    rintro ⟨rfl, _⟩
    exact hne (hF.flip_outside i x v hv).symm
  · simp only [flipR]
    apply if_congr _ rfl rfl
    have hfc : ∀ v ∈ 𝓕.core i, 𝓕.flip i x v = 𝓕.flip i x' v :=
      hF.flip_congr i x x' fun v hv => (hS v hv).1
    have h1 : (y = 𝓕.flip i x) ↔ (y' = 𝓕.flip i x') := by
      constructor <;> intro h <;> ext v <;> by_cases hv : v ∈ 𝓕.core i
      · rw [← (hS v hv).2, ← hfc v hv, h]
      · rw [← hx'y' v hv, hF.flip_outside i x' v hv]
      · rw [(hS v hv).2, hfc v hv, h]
      · rw [← hxy v hv, hF.flip_outside i x v hv]
    have h2 : (𝓕.flip i x = x) ↔ (𝓕.flip i x' = x') := by
      constructor <;> intro h <;> ext v <;> by_cases hv : v ∈ 𝓕.core i
      · rw [← hfc v hv, ← (hS v hv).1, h]
      · exact hF.flip_outside i x' v hv
      · rw [hfc v hv, (hS v hv).1, h]
      · exact hF.flip_outside i x v hv
    tauto

theorem actR_isLocal (hF : 𝓕.IsGood) (i : ι) : IsLocal (𝓕.core i) (𝓕.actR i) := by
  refine ⟨fun x y ⟨v, _, hne⟩ => ?_, fun x y x' y' hxy hx'y' hS => ?_⟩
  · simp only [actR]
    rw [if_neg]
    rintro ⟨rfl, _⟩
    exact hne rfl
  · simp only [actR]
    apply if_congr _ rfl rfl
    have hfc : ∀ v ∈ 𝓕.core i, 𝓕.flip i x v = 𝓕.flip i x' v :=
      hF.flip_congr i x x' fun v hv => (hS v hv).1
    have h1 : (y = x) ↔ (y' = x') := by
      constructor <;> intro h <;> ext v <;> by_cases hv : v ∈ 𝓕.core i
      · rw [← (hS v hv).2, ← (hS v hv).1, h]
      · exact (hx'y' v hv).symm
      · rw [(hS v hv).2, (hS v hv).1, h]
      · exact (hxy v hv).symm
    have h2 : (𝓕.flip i x = x) ↔ (𝓕.flip i x' = x') := by
      constructor <;> intro h <;> ext v <;> by_cases hv : v ∈ 𝓕.core i
      · rw [← hfc v hv, ← (hS v hv).1, h]
      · exact hF.flip_outside i x' v hv
      · rw [hfc v hv, (hS v hv).1, h]
      · exact hF.flip_outside i x v hv
    tauto

theorem pulse_isLocal (hF : 𝓕.IsGood) (κ a : ℝ) {J : Finset ι} {S : Finset V} (h : ∀ i ∈ J, 𝓕.core i ⊆ S) : IsLocal S (𝓕.pulse κ a J) := by
  unfold pulse
  refine IsLocal.list_prod fun A hA => ?_
  rcases List.mem_map.mp hA with ⟨i, hi, rfl⟩
  have hiJ : i ∈ J := by simpa using hi
  exact ((IsLocal.one S).add (((actR_isLocal hF i).mono (h i hiJ)).smul κ)).add
    (((flipR_isLocal hF i).mono (h i hiJ)).smul a)

theorem clusterCoeff_isLocal (hF : 𝓕.IsGood) (r : ι) (S : Finset V) (M : ℕ) : IsLocal S (𝓕.clusterCoeff r S M) := by
  unfold clusterCoeff
  refine (IsLocal.sum Finset.univ fun w _ => ?_).smul _
  split_ifs with hw
  · unfold wordProd
    refine IsLocal.list_prod fun A hA => ?_
    rw [List.mem_ofFn] at hA
    obtain ⟨k, rfl⟩ := hA
    exact bond_isLocal hF (hw.1 k)
  · exact IsLocal.zero S

theorem clusterExp_isLocal (hF : 𝓕.IsGood) (t : ℝ) (r : ι) (S : Finset V) : IsLocal S (𝓕.clusterExp t r S) := by
  refine ⟨fun x y h => ?_, fun x y x' y' h1 h2 h3 => ?_⟩
  · simp only [clusterExp]
    have h0 : (fun M : ℕ => t ^ M * 𝓕.clusterCoeff r S M x y) = fun _ => 0 :=
      funext fun M => by rw [(clusterCoeff_isLocal hF r S M).1 x y h, mul_zero]
    rw [h0, tsum_zero]
  · simp only [clusterExp]
    congr 1
    ext M
    rw [(clusterCoeff_isLocal hF r S M).2 x y x' y' h1 h2 h3]

theorem clusterLong_isLocal (hF : 𝓕.IsGood) (t : ℝ) (R : ℕ) (r : ι) (S : Finset V) : IsLocal S (𝓕.clusterLong t R r S) := by
  unfold clusterLong clusterShort
  exact (clusterExp_isLocal hF t r S).sub
    (IsLocal.sum (range R) fun M _ => (clusterCoeff_isLocal hF r S M).smul (t ^ M))

/-- A bond projector is a symmetric projection with nonnegative entries. -/
theorem bond_nonneg (e : E) (x y : Conf V) : 0 ≤ 𝓕.bond e x y := by
  unfold bond
  split_ifs <;> norm_num

theorem bond_isHermitian (hF : 𝓕.IsGood) (e : E) : (𝓕.bond e).IsHermitian := by
  have _ := hF
  ext x y
  simp only [conjTranspose_apply, star_trivial, bond]
  apply if_congr _ rfl rfl
  have hinv : ∀ u : Conf V,
      (u ∘ Equiv.swap (𝓕.fst e) (𝓕.snd e)) ∘ Equiv.swap (𝓕.fst e) (𝓕.snd e) = u := fun u => by
    ext v
    exact congrArg u (swap_swap_apply (𝓕.fst e) (𝓕.snd e) v)
  constructor
  · rintro ⟨hne, rfl | rfl⟩
    · exact ⟨hne, Or.inl rfl⟩
    · refine ⟨?_, Or.inr (hinv y).symm⟩
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hne.symm
  · rintro ⟨hne, rfl | rfl⟩
    · exact ⟨hne, Or.inl rfl⟩
    · refine ⟨?_, Or.inr (hinv x).symm⟩
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hne.symm

theorem bond_mul_self (hF : 𝓕.IsGood) (e : E) : 𝓕.bond e * 𝓕.bond e = 𝓕.bond e := by
  have _ := hF
  ext x y
  simp only [Matrix.mul_apply]
  by_cases hne : x (𝓕.fst e) ≠ x (𝓕.snd e)
  · let σ := Equiv.swap (𝓕.fst e) (𝓕.snd e)
    let x' : Conf V := x ∘ σ
    have hx'ne : x ≠ x' := by
      intro heq
      apply hne
      have h1 := congrFun heq (𝓕.fst e)
      simpa [x', σ, Function.comp_apply] using h1
    have hx'inv : x' ∘ σ = x := by
      ext v
      exact congrArg x (swap_swap_apply (𝓕.fst e) (𝓕.snd e) v)
    have hx'opp : x' (𝓕.fst e) ≠ x' (𝓕.snd e) := by
      simp only [x', σ, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hne.symm
    have hsum : ∑ z, 𝓕.bond e x z * 𝓕.bond e z y =
        ∑ z ∈ ({x, x'} : Finset (Conf V)), 𝓕.bond e x z * 𝓕.bond e z y := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      have h0 : 𝓕.bond e x z = 0 := by
        simp only [bond]
        rw [if_neg]
        rintro ⟨_, hzx | hzx'⟩
        · exact hz.1 hzx
        · exact hz.2 hzx'
      rw [h0, zero_mul]
    rw [hsum, Finset.sum_pair hx'ne]
    have hxx : 𝓕.bond e x x = 1 / 2 := by simp [bond, hne]
    have hxx' : 𝓕.bond e x x' = 1 / 2 := by simp [bond, hne, x', σ]
    have hx'y : 𝓕.bond e x' y = 𝓕.bond e x y := by
      simp only [bond]
      apply if_congr _ rfl rfl
      constructor
      · rintro ⟨_, rfl | rfl⟩
        · exact ⟨hne, Or.inr rfl⟩
        · exact ⟨hne, Or.inl hx'inv⟩
      · rintro ⟨_, rfl | rfl⟩
        · exact ⟨hx'opp, Or.inr hx'inv.symm⟩
        · exact ⟨hx'opp, Or.inl rfl⟩
    rw [hxx, hxx', hx'y]
    ring
  · have h0 : ∀ z, 𝓕.bond e x z = 0 := fun z => by simp [bond, hne]
    simp [h0]

theorem bond_quadratic_nonneg (hF : 𝓕.IsGood) (e : E) (v : Conf V → ℝ) : 0 ≤ v ⬝ᵥ 𝓕.bond e *ᵥ v := by
  have hT : (𝓕.bond e)ᵀ = 𝓕.bond e := by
    ext x y
    simpa [conjTranspose_apply] using congr_fun (congr_fun (bond_isHermitian hF e) x) y
  have hEq : v ⬝ᵥ 𝓕.bond e *ᵥ v = (𝓕.bond e *ᵥ v) ⬝ᵥ (𝓕.bond e *ᵥ v) := by
    calc v ⬝ᵥ 𝓕.bond e *ᵥ v
        = v ⬝ᵥ ((𝓕.bond e * 𝓕.bond e) *ᵥ v) := by rw [bond_mul_self hF e]
      _ = v ⬝ᵥ ((𝓕.bond e)ᵀ *ᵥ (𝓕.bond e *ᵥ v)) := by rw [hT, mulVec_mulVec]
      _ = (v ᵥ* (𝓕.bond e)ᵀ) ⬝ᵥ (𝓕.bond e *ᵥ v) := dotProduct_mulVec v (𝓕.bond e)ᵀ (𝓕.bond e *ᵥ v)
      _ = (𝓕.bond e *ᵥ v) ⬝ᵥ (𝓕.bond e *ᵥ v) := by rw [vecMul_transpose]
  rw [hEq, dotProduct]
  exact Finset.sum_nonneg fun x _ => mul_self_nonneg _

theorem norm_bond_le (hF : 𝓕.IsGood) (e : E) : ‖𝓕.bond e‖ ≤ 1 := by
  refine l2_opNorm_le_of_dotProduct_le zero_le_one fun v => ?_
  have hT : (𝓕.bond e)ᵀ = 𝓕.bond e := by
    ext x y
    simpa [conjTranspose_apply] using congr_fun (congr_fun (bond_isHermitian hF e) x) y
  have hB : (𝓕.bond e *ᵥ v) ⬝ᵥ (𝓕.bond e *ᵥ v) = v ⬝ᵥ 𝓕.bond e *ᵥ v := by
    calc (𝓕.bond e *ᵥ v) ⬝ᵥ (𝓕.bond e *ᵥ v)
        = (v ᵥ* (𝓕.bond e)ᵀ) ⬝ᵥ (𝓕.bond e *ᵥ v) := by rw [vecMul_transpose]
      _ = v ⬝ᵥ ((𝓕.bond e)ᵀ *ᵥ (𝓕.bond e *ᵥ v)) := (dotProduct_mulVec v (𝓕.bond e)ᵀ (𝓕.bond e *ᵥ v)).symm
      _ = v ⬝ᵥ ((𝓕.bond e * 𝓕.bond e) *ᵥ v) := by rw [mulVec_mulVec, hT]
      _ = v ⬝ᵥ 𝓕.bond e *ᵥ v := by rw [bond_mul_self hF e]
  have hsub_nonneg : 0 ≤ ((1 - 𝓕.bond e) *ᵥ v) ⬝ᵥ ((1 - 𝓕.bond e) *ᵥ v) :=
    Finset.sum_nonneg fun x _ => mul_self_nonneg _
  have hexpand : ((1 - 𝓕.bond e) *ᵥ v) ⬝ᵥ ((1 - 𝓕.bond e) *ᵥ v) =
      v ⬝ᵥ v - (𝓕.bond e *ᵥ v) ⬝ᵥ (𝓕.bond e *ᵥ v) := by
    rw [sub_mulVec, one_mulVec, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      dotProduct_comm (𝓕.bond e *ᵥ v) v, hB]
    ring
  linarith

private theorem mat_mul_nonneg {A B : ROp V} (hA : ∀ x y, 0 ≤ A x y) (hB : ∀ x y, 0 ≤ B x y)
    (x y : Conf V) : 0 ≤ (A * B) x y := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_nonneg fun z _ => mul_nonneg (hA x z) (hB z y)

private theorem mat_list_prod_nonneg {l : List (ROp V)} (hl : ∀ A ∈ l, ∀ x y, 0 ≤ A x y)
    (x y : Conf V) : 0 ≤ l.prod x y := by
  induction l generalizing x y with
  | nil =>
    simp only [List.prod_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | cons A t ih =>
    rw [List.prod_cons]
    exact mat_mul_nonneg (hl A List.mem_cons_self)
      (ih fun B hB => hl B (List.mem_cons_of_mem A hB)) x y

theorem wordProd_nonneg {M : ℕ} (w : Fin M → E) (x y : Conf V) : 0 ≤ 𝓕.wordProd w x y := by
  unfold wordProd
  exact mat_list_prod_nonneg
    (fun A hA => by rw [List.mem_ofFn] at hA; obtain ⟨k, rfl⟩ := hA; exact bond_nonneg (w k)) x y

private theorem norm_list_prod_le_one {l : List (ROp V)} (hl : ∀ A ∈ l, ‖A‖ ≤ 1) : ‖l.prod‖ ≤ 1 := by
  induction l with
  | nil =>
    rw [List.prod_nil]
    exact norm_one_le_one
  | cons A t ih =>
    rw [List.prod_cons]
    have hA : ‖A‖ ≤ 1 := hl A List.mem_cons_self
    have ht : ‖t.prod‖ ≤ 1 := ih fun B hB => hl B (List.mem_cons_of_mem A hB)
    calc ‖A * t.prod‖ ≤ ‖A‖ * ‖t.prod‖ := norm_mul_le A t.prod
      _ ≤ 1 * 1 := mul_le_mul hA ht (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem norm_wordProd_le (hF : 𝓕.IsGood) {M : ℕ} (w : Fin M → E) : ‖𝓕.wordProd w‖ ≤ 1 := by
  unfold wordProd
  exact norm_list_prod_le_one fun A hA => by
    rw [List.mem_ofFn] at hA
    obtain ⟨k, rfl⟩ := hA
    exact norm_bond_le hF (w k)

theorem clusterCoeff_nonneg (r : ι) (S : Finset V) (M : ℕ) (x y : Conf V) : 0 ≤ 𝓕.clusterCoeff r S M x y := by
  simp only [clusterCoeff, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => ?_)
  split_ifs
  · exact wordProd_nonneg w x y
  · simp

private theorem bond_row_sum_le_one (e : E) (x : Conf V) : ∑ y, 𝓕.bond e x y ≤ 1 := by
  by_cases hne : x (𝓕.fst e) ≠ x (𝓕.snd e)
  · let σ := Equiv.swap (𝓕.fst e) (𝓕.snd e)
    let x' : Conf V := x ∘ σ
    have hx'ne : x ≠ x' := by
      intro heq
      apply hne
      have h1 := congrFun heq (𝓕.fst e)
      simpa [x', σ, Function.comp_apply] using h1
    have hsum : ∑ y, 𝓕.bond e x y = ∑ y ∈ ({x, x'} : Finset (Conf V)), 𝓕.bond e x y := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      simp only [bond]
      rw [if_neg]
      rintro ⟨_, h1 | h2⟩
      · exact hy.1 h1
      · exact hy.2 h2
    rw [hsum, Finset.sum_pair hx'ne]
    have hxx : 𝓕.bond e x x = 1 / 2 := by simp [bond, hne]
    have hxx' : 𝓕.bond e x x' = 1 / 2 := by simp [bond, hne, x', σ]
    rw [hxx, hxx']
    norm_num
  · have h0 : ∀ y, 𝓕.bond e x y = 0 := fun y => by simp [bond, hne]
    simp [h0]

private theorem list_prod_row_sum_le_one {l : List (ROp V)}
    (hnonneg : ∀ A ∈ l, ∀ x y, 0 ≤ A x y)
    (hrow : ∀ A ∈ l, ∀ x, ∑ y, A x y ≤ 1) :
    ∀ x, ∑ y, l.prod x y ≤ 1 := by
  induction l with
  | nil =>
    intro x
    simp only [List.prod_nil, Matrix.one_apply]
    rw [Fintype.sum_eq_single x (fun y hy => if_neg (Ne.symm hy))]
    simp
  | cons A t ih =>
    intro x
    have hAn : ∀ u v, 0 ≤ A u v := hnonneg A List.mem_cons_self
    have hAr : ∀ u, ∑ v, A u v ≤ 1 := hrow A List.mem_cons_self
    have htr : ∀ u, ∑ v, t.prod u v ≤ 1 :=
      ih (fun B hB => hnonneg B (List.mem_cons_of_mem A hB))
         (fun B hB => hrow B (List.mem_cons_of_mem A hB))
    simp only [List.prod_cons, Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ z, ∑ y, A x z * t.prod z y
        = ∑ z, A x z * ∑ y, t.prod z y :=
          Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ z, A x z * 1 := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (htr z) (hAn x z)
      _ = ∑ z, A x z := by simp
      _ ≤ 1 := hAr x

private theorem wordProd_le_one {M : ℕ} (w : Fin M → E) (x y : Conf V) : 𝓕.wordProd w x y ≤ 1 := by
  have hrow : ∑ z, 𝓕.wordProd w x z ≤ 1 := by
    unfold wordProd
    exact list_prod_row_sum_le_one
      (fun A hA => by rw [List.mem_ofFn] at hA; obtain ⟨k, rfl⟩ := hA; exact bond_nonneg (w k))
      (fun A hA => by rw [List.mem_ofFn] at hA; obtain ⟨k, rfl⟩ := hA; exact bond_row_sum_le_one (w k))
      x
  exact (Finset.single_le_sum (fun z _ => wordProd_nonneg w x z) (Finset.mem_univ y)).trans hrow

theorem clusterCoeff_le (hF : 𝓕.IsGood) (r : ι) (S : Finset V) (M : ℕ) (x y : Conf V) :
    𝓕.clusterCoeff r S M x y ≤ (Fintype.card E : ℝ) ^ M / M.factorial := by
  have _ := hF
  simp only [clusterCoeff, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, one_div]
  rw [inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  trans (∑ _w : Fin M → E, (1 : ℝ))
  · refine Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · exact wordProd_le_one w x y
    · simp
  · simp [Fintype.card_fun, Fintype.card_fin]

theorem summable_cluster (hF : 𝓕.IsGood) (t : ℝ) (r : ι) (S : Finset V) (x y : Conf V) :
    Summable fun M : ℕ => t ^ M * 𝓕.clusterCoeff r S M x y := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun M => ?_)
    (Real.summable_pow_div_factorial (|t| * Fintype.card E))
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (clusterCoeff_nonneg r S M x y)]
  calc |t| ^ M * 𝓕.clusterCoeff r S M x y
      ≤ |t| ^ M * ((Fintype.card E : ℝ) ^ M / M.factorial) :=
        mul_le_mul_of_nonneg_left (clusterCoeff_le hF r S M x y) (pow_nonneg (abs_nonneg t) M)
    _ = (|t| * Fintype.card E) ^ M / M.factorial := by rw [mul_pow]; ring

theorem clusterExp_nonneg {t : ℝ} (ht : 0 ≤ t) (r : ι) (S : Finset V) (x y : Conf V) : 0 ≤ 𝓕.clusterExp t r S x y :=
  tsum_nonneg fun M => mul_nonneg (pow_nonneg ht M) (clusterCoeff_nonneg r S M x y)

private theorem clusterLong_eq_tsum_aux (hF : 𝓕.IsGood) (t : ℝ) (R : ℕ) (r : ι) (S : Finset V) (x y : Conf V) :
    𝓕.clusterLong t R r S x y = ∑' M : ℕ, t ^ (M + R) * 𝓕.clusterCoeff r S (M + R) x y := by
  simp only [clusterLong, clusterExp, clusterShort, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hs := (summable_cluster hF t r S x y).sum_add_tsum_nat_add R
  linarith

theorem clusterLong_nonneg (hF : 𝓕.IsGood) {t : ℝ} (ht : 0 ≤ t) (R : ℕ) (r : ι) (S : Finset V) (x y : Conf V) :
    0 ≤ 𝓕.clusterLong t R r S x y := by
  rw [clusterLong_eq_tsum_aux hF t R r S x y]
  exact tsum_nonneg fun M => mul_nonneg (pow_nonneg ht _) (clusterCoeff_nonneg r S _ x y)

theorem clusterLong_eq_tsum (hF : 𝓕.IsGood) (t : ℝ) (R : ℕ) (r : ι) (S : Finset V) (x y : Conf V) :
    𝓕.clusterLong t R r S x y = ∑' M : ℕ, t ^ (M + R) * 𝓕.clusterCoeff r S (M + R) x y :=
  clusterLong_eq_tsum_aux hF t R r S x y

private theorem pulseFactor_isLocal (hF : 𝓕.IsGood) (κ a : ℝ) (i : ι) :
    IsLocal (𝓕.core i) (1 + κ • 𝓕.actR i + a • 𝓕.flipR i) :=
  ((IsLocal.one (𝓕.core i)).add ((actR_isLocal hF i).smul κ)).add ((flipR_isLocal hF i).smul a)

private theorem pulseFactor_commute (hF : 𝓕.IsGood) (κ a : ℝ) (i j : ι) :
    Commute (1 + κ • 𝓕.actR i + a • 𝓕.flipR i) (1 + κ • 𝓕.actR j + a • 𝓕.flipR j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · exact IsLocal.commute (hF.disjoint i j hij) (pulseFactor_isLocal hF κ a i) (pulseFactor_isLocal hF κ a j)

private theorem pulseFactor_pairwise_commute (hF : 𝓕.IsGood) (κ a : ℝ) (l : List ι) :
    (l.map fun i => 1 + κ • 𝓕.actR i + a • 𝓕.flipR i).Pairwise Commute := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons i t ih =>
    simp only [List.map_cons, List.pairwise_cons]
    refine ⟨fun B hB => ?_, ih⟩
    rcases List.mem_map.mp hB with ⟨j, _, rfl⟩
    exact pulseFactor_commute hF κ a i j

/-- The product of the pulses does not depend on the order. -/
theorem pulse_insert (hF : 𝓕.IsGood) (κ a : ℝ) {J : Finset ι} {i : ι} (hi : i ∉ J) :
    𝓕.pulse κ a (insert i J) = (1 + κ • 𝓕.actR i + a • 𝓕.flipR i) * 𝓕.pulse κ a J := by
  let f : ι → ROp V := fun j => 1 + κ • 𝓕.actR j + a • 𝓕.flipR j
  have hnd1 : ((insert i J).sort (· ≤ ·)).Nodup := by simp
  have hnd2 : (i :: J.sort (· ≤ ·)).Nodup := by simp [hi]
  have hperm : List.Perm ((insert i J).sort (· ≤ ·)) (i :: J.sort (· ≤ ·)) := by
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro x
    simp
  have hprod := (hperm.map f).prod_eq' (pulseFactor_pairwise_commute hF κ a ((insert i J).sort (· ≤ ·)))
  simpa only [pulse, f, List.map_cons, List.prod_cons] using hprod

theorem pulse_union (hF : 𝓕.IsGood) (κ a : ℝ) {J J' : Finset ι} (h : Disjoint J J') :
    𝓕.pulse κ a (J ∪ J') = 𝓕.pulse κ a J * 𝓕.pulse κ a J' := by
  induction J using Finset.induction_on with
  | empty =>
    have hp : 𝓕.pulse κ a ∅ = 1 := by simp [pulse]
    rw [Finset.empty_union, hp, one_mul]
  | insert i s hi ih =>
    have hi' : i ∉ J' := Finset.disjoint_left.mp h (Finset.mem_insert_self i s)
    have hdisj : Disjoint s J' := Finset.disjoint_left.mpr fun j hj =>
      Finset.disjoint_left.mp h (Finset.mem_insert_of_mem hj)
    have hi_u : i ∉ s ∪ J' := by simp [hi, hi']
    rw [Finset.insert_union, pulse_insert hF κ a hi_u, pulse_insert hF κ a hi, ih hdisj, mul_assoc]

theorem pulse_nonneg {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (J : Finset ι) (x y : Conf V) : 0 ≤ 𝓕.pulse κ a J x y := by
  unfold pulse
  refine mat_list_prod_nonneg (fun A hA u v => ?_) x y
  rcases List.mem_map.mp hA with ⟨i, _, rfl⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : 0 ≤ (1 : ROp V) u v := by simp only [Matrix.one_apply]; split_ifs <;> norm_num
  have h2 : 0 ≤ 𝓕.actR i u v := by simp only [actR]; split_ifs <;> norm_num
  have h3 : 0 ≤ 𝓕.flipR i u v := by simp only [flipR]; split_ifs <;> norm_num
  exact add_nonneg (add_nonneg h1 (mul_nonneg hκ h2)) (mul_nonneg ha h3)

private theorem abs_mat_mul_le {A B A' B' : ROp V}
    (hA : ∀ x y, |A x y| ≤ A' x y) (hB : ∀ x y, |B x y| ≤ B' x y) (x y : Conf V) :
    |(A * B) x y| ≤ (A' * B') x y := by
  calc |(A * B) x y|
      = |∑ z, A x z * B z y| := by simp [Matrix.mul_apply]
    _ ≤ ∑ z, |A x z * B z y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z, |A x z| * |B z y| := by simp [abs_mul]
    _ ≤ ∑ z, A' x z * B' z y := Finset.sum_le_sum fun z _ =>
        mul_le_mul (hA x z) (hB z y) (abs_nonneg _) (le_trans (abs_nonneg _) (hA x z))
    _ = (A' * B') x y := by simp [Matrix.mul_apply]

private theorem abs_list_prod_le (l : List ι) (f g : ι → ROp V)
    (h : ∀ i ∈ l, ∀ x y, |f i x y| ≤ g i x y) (x y : Conf V) :
    |(l.map f).prod x y| ≤ (l.map g).prod x y := by
  induction l generalizing x y with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | cons i t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact abs_mat_mul_le (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem i hj)) x y

theorem abs_pulse_neg_le {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (J : Finset ι) (x y : Conf V) :
    |𝓕.pulse κ (-a) J x y| ≤ 𝓕.pulse κ a J x y := by
  unfold pulse
  refine abs_list_prod_le (J.sort (· ≤ ·))
    (fun i => 1 + κ • 𝓕.actR i + (-a) • 𝓕.flipR i)
    (fun i => 1 + κ • 𝓕.actR i + a • 𝓕.flipR i) (fun i _ u v => ?_) x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : 0 ≤ (1 : ROp V) u v := by simp only [Matrix.one_apply]; split_ifs <;> norm_num
  have h2 : 0 ≤ 𝓕.actR i u v := by simp only [actR]; split_ifs <;> norm_num
  have h3 : 0 ≤ 𝓕.flipR i u v := by simp only [flipR]; split_ifs <;> norm_num
  calc |(1 : ROp V) u v + κ * 𝓕.actR i u v + (-a) * 𝓕.flipR i u v|
      ≤ |(1 : ROp V) u v + κ * 𝓕.actR i u v| + |(-a) * 𝓕.flipR i u v| := abs_add_le _ _
    _ = ((1 : ROp V) u v + κ * 𝓕.actR i u v) + |-a| * |𝓕.flipR i u v| := by
        rw [abs_of_nonneg (add_nonneg h1 (mul_nonneg hκ h2)), abs_mul]
    _ = (1 : ROp V) u v + κ * 𝓕.actR i u v + a * 𝓕.flipR i u v := by
        rw [abs_neg, abs_of_nonneg ha, abs_of_nonneg h3]

private theorem norm_flipR_le (hF : 𝓕.IsGood) (i : ι) : ‖𝓕.flipR i‖ ≤ 1 := by
  refine l2_opNorm_le_of_dotProduct_le zero_le_one fun v => ?_
  rw [one_pow, one_mul]
  have hmul : ∀ x, (𝓕.flipR i *ᵥ v) x = if 𝓕.flip i x ≠ x then v (𝓕.flip i x) else 0 := fun x => by
    simp only [mulVec, dotProduct, flipR]
    by_cases hne : 𝓕.flip i x ≠ x
    · rw [if_pos hne, Fintype.sum_eq_single (𝓕.flip i x)]
      · simp [hne]
      · intro y hy; simp [hy]
    · rw [if_neg hne]
      exact Finset.sum_eq_zero fun y _ => by simp [hne]
  have hle : (𝓕.flipR i *ᵥ v) ⬝ᵥ (𝓕.flipR i *ᵥ v) ≤ ∑ x : Conf V, v (𝓕.flip i x) * v (𝓕.flip i x) := by
    simp only [dotProduct]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hmul x]
    split_ifs
    · exact le_rfl
    · simp [mul_self_nonneg]
  have heq : ∑ x : Conf V, v (𝓕.flip i x) * v (𝓕.flip i x) = v ⬝ᵥ v := by
    let e : Conf V ≃ Conf V := ⟨𝓕.flip i, 𝓕.flip i, hF.flip_flip i, hF.flip_flip i⟩
    exact Fintype.sum_equiv e (fun x => v (𝓕.flip i x) * v (𝓕.flip i x)) (fun x => v x * v x)
      (fun _ => rfl)
  linarith

private theorem norm_actR_le (i : ι) : ‖𝓕.actR i‖ ≤ 1 := by
  refine l2_opNorm_le_of_dotProduct_le zero_le_one fun v => ?_
  rw [one_pow, one_mul]
  have hmul : ∀ x, (𝓕.actR i *ᵥ v) x = if 𝓕.flip i x ≠ x then v x else 0 := fun x => by
    simp only [mulVec, dotProduct, actR]
    by_cases hne : 𝓕.flip i x ≠ x
    · rw [if_pos hne, Fintype.sum_eq_single x]
      · simp [hne]
      · intro y hy; simp [hy]
    · rw [if_neg hne]
      exact Finset.sum_eq_zero fun y _ => by simp [hne]
  simp only [dotProduct]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [hmul x]
  split_ifs
  · exact le_rfl
  · simp [mul_self_nonneg]

/-- `‖∏ (1 + κ P_i + a X_i) - 1‖ ≤ (1 + κ + a)^k - 1`. -/
theorem norm_pulse_sub_one_le (hF : 𝓕.IsGood) {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (J : Finset ι) :
    ‖𝓕.pulse κ a J - 1‖ ≤ (1 + κ + a) ^ J.card - 1 := by
  induction J using Finset.induction_on with
  | empty =>
    have hp : 𝓕.pulse κ a ∅ = 1 := by simp [pulse]
    simp [hp]
  | insert i s hi ih =>
    have hcard : (insert i s).card = s.card + 1 := by simp [hi]
    rw [pulse_insert hF κ a hi, hcard]
    set E := κ • 𝓕.actR i + a • 𝓕.flipR i
    set P := 𝓕.pulse κ a s
    have hE : ‖E‖ ≤ κ + a := by
      calc ‖E‖ ≤ ‖κ • 𝓕.actR i‖ + ‖a • 𝓕.flipR i‖ := norm_add_le _ _
        _ = |κ| * ‖𝓕.actR i‖ + |a| * ‖𝓕.flipR i‖ := by simp [norm_smul]
        _ = κ * ‖𝓕.actR i‖ + a * ‖𝓕.flipR i‖ := by rw [abs_of_nonneg hκ, abs_of_nonneg ha]
        _ ≤ κ * 1 + a * 1 := add_le_add (mul_le_mul_of_nonneg_left (norm_actR_le i) hκ)
            (mul_le_mul_of_nonneg_left (norm_flipR_le hF i) ha)
        _ = κ + a := by ring
    have hdecomp : (1 + κ • 𝓕.actR i + a • 𝓕.flipR i) * P - 1 = (P - 1) + E * (P - 1) + E := by
      have h1 : 1 + κ • 𝓕.actR i + a • 𝓕.flipR i = 1 + E := add_assoc _ _ _
      rw [h1]
      simp only [add_mul, one_mul, mul_sub, mul_one]
      abel
    have hnorm : ‖(1 + κ • 𝓕.actR i + a • 𝓕.flipR i) * P - 1‖ ≤
        (1 + ‖E‖) * ‖P - 1‖ + ‖E‖ := by
      rw [hdecomp]
      calc ‖(P - 1) + E * (P - 1) + E‖
          ≤ ‖(P - 1) + E * (P - 1)‖ + ‖E‖ := norm_add_le _ _
        _ ≤ ‖P - 1‖ + ‖E * (P - 1)‖ + ‖E‖ := by linarith [norm_add_le (P - 1) (E * (P - 1))]
        _ ≤ ‖P - 1‖ + ‖E‖ * ‖P - 1‖ + ‖E‖ := by linarith [norm_mul_le E (P - 1)]
        _ = (1 + ‖E‖) * ‖P - 1‖ + ‖E‖ := by ring
    have hpow_ge : 1 ≤ (1 + κ + a) ^ s.card := by
      have aux : ∀ m : ℕ, 1 ≤ (1 + κ + a) ^ m := fun m => by
        induction m with
        | zero => simp
        | succ k ihk => rw [pow_succ]; nlinarith
      exact aux s.card
    have h1 : (1 + ‖E‖) * ‖P - 1‖ ≤ (1 + κ + a) * ((1 + κ + a) ^ s.card - 1) :=
      mul_le_mul (by linarith) ih (norm_nonneg _) (by linarith)
    have h2 : (1 + κ + a) * ((1 + κ + a) ^ s.card - 1) + (κ + a) = (1 + κ + a) ^ (s.card + 1) - 1 := by
      rw [pow_succ']
      ring
    linarith

end Frame

end J1J2NeelLRO
