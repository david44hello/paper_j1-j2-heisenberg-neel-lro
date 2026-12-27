-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Defs
public import J1J2NeelLRO.Spin.Algebra
public import J1J2NeelLRO.Spin.Ground

/-!
# A symmetric operator is nonnegative if it is nonnegative in the lowest sector
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_op_apply {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Op V) (x y : Conf V) :
    (∑ i ∈ s, f i) x y = ∑ i ∈ s, f i x y := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Matrix.zero_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_apply, ih]

private lemma mulVec_mulVec_eq (A B : Op V) (v : Conf V → ℂ) :
    A *ᵥ (B *ᵥ v) = (A * B) *ᵥ v := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring

private lemma add_mulVec_eq (A B : Op V) (v : Conf V → ℂ) :
    (A + B) *ᵥ v = A *ᵥ v + B *ᵥ v := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
    Pi.add_apply]

private lemma sub_mulVec_eq (A B : Op V) (v : Conf V → ℂ) :
    (A - B) *ᵥ v = A *ᵥ v - B *ᵥ v := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
    Pi.sub_apply]

private lemma smul_mulVec_eq (c : ℂ) (A : Op V) (v : Conf V → ℂ) :
    (c • A) *ᵥ v = c • (A *ᵥ v) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

private lemma dotProduct_sub_eq (u v w : Conf V → ℂ) :
    u ⬝ᵥ (v - w) = u ⬝ᵥ v - u ⬝ᵥ w := by
  simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma dotProduct_smul_eq (c : ℂ) (u v : Conf V → ℂ) :
    u ⬝ᵥ (c • v) = c * (u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

private lemma pauli_two (s t : Bool) :
    pauli 2 s t = if s = t then (if s then 1 else -1) else 0 := rfl

private lemma spin_two_apply (i : V) (x y : Conf V) :
    spin 2 i x y = if x = y then (if x i = true then (1 : ℂ) else 0) - 1 / 2 else 0 := by
  by_cases hxy : x = y
  · subst hxy
    cases hxi : x i <;> simp [spin, siteOp, pauli_two, hxi] <;> ring
  · have hnot : ¬((∀ j, j ≠ i → x j = y j) ∧ x i = y i) := by
      intro ⟨h1, h2⟩
      apply hxy
      funext j
      by_cases hji : j = i
      · subst hji; exact h2
      · exact h1 j hji
    simp only [spin, Matrix.smul_apply, smul_eq_mul, siteOp, pauli_two, hxy, ↓reduceIte]
    by_cases h1 : ∀ j, j ≠ i → x j = y j
    · have h2 : x i ≠ y i := fun h => hnot ⟨h1, h⟩
      simp [h1, h2]
    · simp [h1]

/-- The `z`-component of the total spin is diagonal in the configuration basis, with entry `(up spins) - |V|/2`. -/
theorem totalSpin_two_apply (x y : Conf V) :
    totalSpin 2 x y = if x = y then ((upCount x : ℂ) - (Fintype.card V : ℂ) / 2) else 0 := by
  rw [totalSpin, sum_op_apply]
  by_cases hxy : x = y
  · subst hxy
    have hsum : (∑ i : V, spin 2 i x x) =
        ∑ i : V, ((if x i = true then (1 : ℂ) else 0) - 1 / 2) :=
      Finset.sum_congr rfl fun i _ => by rw [spin_two_apply, if_pos rfl]
    rw [if_pos rfl, hsum]
    simp only [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, upCount]
    ring
  · simp only [spin_two_apply, if_neg hxy, Finset.sum_const_zero]

/-- Each component of the total spin is Hermitian. -/
theorem totalSpin_isHermitian (a : Fin 3) : (totalSpin (V := V) a).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext x y
  rw [Matrix.conjTranspose_apply, totalSpin, sum_op_apply, sum_op_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.conjTranspose_apply]
  exact congr_fun (congr_fun (spin_isHermitian a i).eq x) y

private lemma totalSpin_two_mulVec (v : Conf V → ℂ) (x : Conf V) :
    (totalSpin 2 *ᵥ v) x = ((upCount x : ℂ) - (Fintype.card V : ℂ) / 2) * v x := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
  · simp [totalSpin_two_apply]
  · intro y _ hyx
    have hxy : x ≠ y := hyx.symm
    simp [totalSpin_two_apply, hxy]
  · simp

private lemma totalSpin_two_mulVec_of_sector {k : ℕ} {v : Conf V → ℂ}
    (hv : ∀ x, v x ≠ 0 → upCount x = k) :
    totalSpin 2 *ᵥ v = ((k : ℂ) - (Fintype.card V : ℂ) / 2) • v := by
  funext x
  rw [totalSpin_two_mulVec, Pi.smul_apply, smul_eq_mul]
  by_cases hxv : v x = 0
  · simp [hxv]
  · rw [hv x hxv]

private lemma eq_zero_of_commute_totalSpin_two {K : Op V} (hc2 : totalSpin 2 * K = K * totalSpin 2)
    {x y : Conf V} (hxy : upCount x ≠ upCount y) : K x y = 0 := by
  have h1 : (totalSpin (V := V) 2 * K : Op V) x y =
      ((upCount x : ℂ) - (Fintype.card V : ℂ) / 2) * K x y := by
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp [totalSpin_two_apply]
    · intro z _ hzx
      have hxz : x ≠ z := hzx.symm
      simp [totalSpin_two_apply, hxz]
    · simp
  have h2 : (K * totalSpin (V := V) 2 : Op V) x y =
      K x y * ((upCount y : ℂ) - (Fintype.card V : ℂ) / 2) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp [totalSpin_two_apply]
    · intro z _ hzy
      simp [totalSpin_two_apply, hzy]
    · simp
  have h3 : ((upCount x : ℂ) - (upCount y : ℂ)) * K x y = 0 := by
    have heq := congr_fun (congr_fun hc2 x) y
    rw [h1, h2] at heq
    linear_combination heq
  rcases mul_eq_zero.mp h3 with hdiff | hKxy
  · exfalso
    exact hxy (Nat.cast_injective (sub_eq_zero.mp hdiff))
  · exact hKxy

private def projSector (k : ℕ) (v : Conf V → ℂ) : Conf V → ℂ :=
  fun x => if upCount x = k then v x else 0

private lemma mulVec_projSector {K : Op V} (hc2 : totalSpin 2 * K = K * totalSpin 2)
    (k : ℕ) (v : Conf V → ℂ) : K *ᵥ projSector k v = projSector k (K *ᵥ v) := by
  funext x
  by_cases hx : upCount x = k
  · simp only [projSector, hx, ↓reduceIte, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : upCount y = k
    · simp [hy]
    · have hxy : upCount x ≠ upCount y := by omega
      simp [hy, eq_zero_of_commute_totalSpin_two hc2 hxy]
  · simp only [projSector, hx, ↓reduceIte, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : upCount y = k
    · have hxy : upCount x ≠ upCount y := by omega
      simp [hy, eq_zero_of_commute_totalSpin_two hc2 hxy]
    · simp [hy]

private lemma projSector_mem_groundSpace {K : Op V} (hc2 : totalSpin 2 * K = K * totalSpin 2)
    (k : ℕ) {v : Conf V → ℂ} (hv : v ∈ groundSpace K) : projSector k v ∈ groundSpace K := by
  change K *ᵥ projSector k v = (groundEnergy K : ℂ) • projSector k v
  rw [mulVec_projSector hc2]
  have hv' : K *ᵥ v = (groundEnergy K : ℂ) • v := hv
  rw [hv']
  funext x
  by_cases hx : upCount x = k <;> simp [projSector, hx]

private noncomputable def spinPlus : Op V := totalSpin 0 + I • totalSpin 1

private noncomputable def spinMinus : Op V := totalSpin 0 - I • totalSpin 1

private lemma spinPlus_conjTranspose : (spinPlus (V := V))ᴴ = spinMinus := by
  simp only [spinPlus, spinMinus, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    (totalSpin_isHermitian 0).eq, (totalSpin_isHermitian 1).eq, Complex.star_def, Complex.conj_I,
    neg_smul, sub_eq_add_neg]

private lemma spinMinus_conjTranspose : (spinMinus (V := V))ᴴ = spinPlus := by
  simp only [spinPlus, spinMinus, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    (totalSpin_isHermitian 0).eq, (totalSpin_isHermitian 1).eq, Complex.star_def, Complex.conj_I,
    neg_smul, sub_neg_eq_add]

private lemma spinPlus_commute {K : Op V} (hc : ∀ a, totalSpin a * K = K * totalSpin a) :
    spinPlus * K = K * spinPlus := by
  simp only [spinPlus, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hc 0, hc 1]

private lemma spinMinus_commute {K : Op V} (hc : ∀ a, totalSpin a * K = K * totalSpin a) :
    spinMinus * K = K * spinMinus := by
  simp only [spinMinus, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hc 0, hc 1]

private lemma mulVec_mem_groundSpace_of_commute {K A : Op V} (hAK : A * K = K * A)
    {v : Conf V → ℂ} (hv : v ∈ groundSpace K) : A *ᵥ v ∈ groundSpace K := by
  change K *ᵥ (A *ᵥ v) = (groundEnergy K : ℂ) • (A *ᵥ v)
  have hv' : K *ᵥ v = (groundEnergy K : ℂ) • v := hv
  rw [mulVec_mulVec_eq, ← hAK, ← mulVec_mulVec_eq, hv', Matrix.mulVec_smul]

private lemma spinPlus_mul_spinMinus_sub :
    spinPlus (V := V) * spinMinus - spinMinus * spinPlus = (2 : ℂ) • totalSpin 2 := by
  have h01 : totalSpin (V := V) 0 * totalSpin 1 - totalSpin 1 * totalSpin 0 = I • totalSpin 2 :=
    totalSpin_commutator 0
  have h1 : spinPlus (V := V) * spinMinus - spinMinus * spinPlus =
      (-2 * I : ℂ) • (totalSpin 0 * totalSpin 1 - totalSpin 1 * totalSpin 0) := by
    simp only [spinPlus, spinMinus, mul_add, add_mul, mul_sub, sub_mul,
      smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I]
    module
  rw [h1, h01, smul_smul]
  congr 1
  calc (-2 * I : ℂ) * I = -2 * (I * I) := by ring
    _ = 2 := by rw [Complex.I_mul_I]; ring

private lemma totalSpin_two_mul_spinPlus :
    totalSpin (V := V) 2 * spinPlus = spinPlus * totalSpin 2 + spinPlus := by
  have h20 : totalSpin (V := V) 2 * totalSpin 0 - totalSpin 0 * totalSpin 2 = I • totalSpin 1 :=
    totalSpin_commutator 2
  have h12 : totalSpin (V := V) 1 * totalSpin 2 - totalSpin 2 * totalSpin 1 = I • totalSpin 0 :=
    totalSpin_commutator 1
  have h21 : totalSpin (V := V) 2 * totalSpin 1 - totalSpin 1 * totalSpin 2 = (-I) • totalSpin 0 := by
    rw [neg_smul, ← h12]
    abel
  have hcomm : totalSpin (V := V) 2 * spinPlus - spinPlus * totalSpin 2 =
      (totalSpin 2 * totalSpin 0 - totalSpin 0 * totalSpin 2) +
        I • (totalSpin 2 * totalSpin 1 - totalSpin 1 * totalSpin 2) := by
    simp only [spinPlus, mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
    module
  have hres : totalSpin (V := V) 2 * spinPlus - spinPlus * totalSpin 2 = spinPlus := by
    rw [hcomm, h20, h21, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    simp only [spinPlus]
    abel
  calc totalSpin 2 * spinPlus
      = spinPlus * totalSpin 2 + (totalSpin 2 * spinPlus - spinPlus * totalSpin 2) := by abel
    _ = spinPlus * totalSpin 2 + spinPlus := by rw [hres]

private lemma totalSpin_two_mul_spinMinus :
    totalSpin (V := V) 2 * spinMinus = spinMinus * totalSpin 2 - spinMinus := by
  have h20 : totalSpin (V := V) 2 * totalSpin 0 - totalSpin 0 * totalSpin 2 = I • totalSpin 1 :=
    totalSpin_commutator 2
  have h12 : totalSpin (V := V) 1 * totalSpin 2 - totalSpin 2 * totalSpin 1 = I • totalSpin 0 :=
    totalSpin_commutator 1
  have h21 : totalSpin (V := V) 2 * totalSpin 1 - totalSpin 1 * totalSpin 2 = (-I) • totalSpin 0 := by
    rw [neg_smul, ← h12]
    abel
  have hcomm : totalSpin (V := V) 2 * spinMinus - spinMinus * totalSpin 2 =
      (totalSpin 2 * totalSpin 0 - totalSpin 0 * totalSpin 2) -
        I • (totalSpin 2 * totalSpin 1 - totalSpin 1 * totalSpin 2) := by
    simp only [spinMinus, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]
    module
  have hres : totalSpin (V := V) 2 * spinMinus - spinMinus * totalSpin 2 = -spinMinus := by
    rw [hcomm, h20, h21, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    simp only [spinMinus]
    abel
  calc totalSpin 2 * spinMinus
      = spinMinus * totalSpin 2 + (totalSpin 2 * spinMinus - spinMinus * totalSpin 2) := by abel
    _ = spinMinus * totalSpin 2 - spinMinus := by rw [hres, sub_eq_add_neg]

private lemma spinPlus_sector {k : ℕ} {v : Conf V → ℂ}
    (hv : ∀ x, v x ≠ 0 → upCount x = k) :
    ∀ x, (spinPlus *ᵥ v) x ≠ 0 → upCount x = k + 1 := by
  intro x hx
  have heig : totalSpin 2 *ᵥ (spinPlus *ᵥ v) =
      (((k + 1 : ℕ) : ℂ) - (Fintype.card V : ℂ) / 2) • (spinPlus *ᵥ v) := by
    calc totalSpin 2 *ᵥ (spinPlus *ᵥ v)
        = (totalSpin 2 * spinPlus) *ᵥ v := by rw [mulVec_mulVec_eq]
      _ = (spinPlus * totalSpin 2 + spinPlus) *ᵥ v := by rw [totalSpin_two_mul_spinPlus]
      _ = spinPlus *ᵥ (totalSpin 2 *ᵥ v) + spinPlus *ᵥ v := by
            rw [add_mulVec_eq, ← mulVec_mulVec_eq]
      _ = spinPlus *ᵥ (((k : ℂ) - (Fintype.card V : ℂ) / 2) • v) + spinPlus *ᵥ v := by
            rw [totalSpin_two_mulVec_of_sector hv]
      _ = ((k : ℂ) - (Fintype.card V : ℂ) / 2) • (spinPlus *ᵥ v) + (1 : ℂ) • (spinPlus *ᵥ v) := by
            rw [Matrix.mulVec_smul, one_smul]
      _ = (((k : ℂ) - (Fintype.card V : ℂ) / 2) + 1) • (spinPlus *ᵥ v) := by rw [← add_smul]
      _ = (((k + 1 : ℕ) : ℂ) - (Fintype.card V : ℂ) / 2) • (spinPlus *ᵥ v) := by
            congr 1; push_cast; ring
  have hAt := congr_fun heig x
  rw [totalSpin_two_mulVec, Pi.smul_apply, smul_eq_mul] at hAt
  have hw := mul_right_cancel₀ hx hAt
  have hcast : (upCount x : ℂ) = ((k + 1 : ℕ) : ℂ) := by linear_combination hw
  exact Nat.cast_injective hcast

private lemma spinMinus_sector {k : ℕ} {v : Conf V → ℂ}
    (hv : ∀ x, v x ≠ 0 → upCount x = k + 1) :
    ∀ x, (spinMinus *ᵥ v) x ≠ 0 → upCount x = k := by
  intro x hx
  have heig : totalSpin 2 *ᵥ (spinMinus *ᵥ v) =
      ((k : ℂ) - (Fintype.card V : ℂ) / 2) • (spinMinus *ᵥ v) := by
    calc totalSpin 2 *ᵥ (spinMinus *ᵥ v)
        = (totalSpin 2 * spinMinus) *ᵥ v := by rw [mulVec_mulVec_eq]
      _ = (spinMinus * totalSpin 2 - spinMinus) *ᵥ v := by rw [totalSpin_two_mul_spinMinus]
      _ = spinMinus *ᵥ (totalSpin 2 *ᵥ v) - spinMinus *ᵥ v := by
            rw [sub_mulVec_eq, ← mulVec_mulVec_eq]
      _ = spinMinus *ᵥ ((((k + 1 : ℕ) : ℂ) - (Fintype.card V : ℂ) / 2) • v) - spinMinus *ᵥ v := by
            rw [totalSpin_two_mulVec_of_sector hv]
      _ = (((k + 1 : ℕ) : ℂ) - (Fintype.card V : ℂ) / 2) • (spinMinus *ᵥ v) -
            (1 : ℂ) • (spinMinus *ᵥ v) := by
            rw [Matrix.mulVec_smul, one_smul]
      _ = ((((k + 1 : ℕ) : ℂ) - (Fintype.card V : ℂ) / 2) - 1) • (spinMinus *ᵥ v) := by
            rw [← sub_smul]
      _ = ((k : ℂ) - (Fintype.card V : ℂ) / 2) • (spinMinus *ᵥ v) := by
            congr 1; push_cast; ring
  have hAt := congr_fun heig x
  rw [totalSpin_two_mulVec, Pi.smul_apply, smul_eq_mul] at hAt
  have hw := mul_right_cancel₀ hx hAt
  have hcast : (upCount x : ℂ) = (k : ℂ) := by linear_combination hw
  exact Nat.cast_injective hcast

private lemma star_dotProduct_self_re_eq (v : Conf V → ℂ) :
    (star v ⬝ᵥ v).re = ∑ x, ((v x).re ^ 2 + (v x).im ^ 2) := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private lemma star_dotProduct_self_re_nonneg (v : Conf V → ℂ) :
    0 ≤ (star v ⬝ᵥ v).re := by
  rw [star_dotProduct_self_re_eq]
  exact Finset.sum_nonneg fun x _ => by positivity

private lemma star_dotProduct_self_re_pos {v : Conf V → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ v).re := by
  have hex : ∃ x, v x ≠ 0 := Function.ne_iff.mp hv
  rcases hex with ⟨x, hx⟩
  rw [star_dotProduct_self_re_eq]
  refine Finset.sum_pos' (fun y _ => by positivity) ⟨x, Finset.mem_univ x, ?_⟩
  by_contra hle
  push_neg at hle
  have hre : (v x).re = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v x).re, sq_nonneg (v x).im])
  have him : (v x).im = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v x).re, sq_nonneg (v x).im])
  exact hx (Complex.ext hre him)

private lemma star_mulVec_dotProduct_mulVec (A : Op V) (v : Conf V → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) := by
  calc star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)
      = ∑ x, (∑ y, star (v y) * star (A x y)) * (∑ z, A x z * v z) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul]
    _ = ∑ x, ∑ y, ∑ z, star (v y) * star (A x y) * (A x z * v z) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ y, ∑ x, ∑ z, star (v y) * star (A x y) * (A x z * v z) := by
          rw [Finset.sum_comm]
    _ = ∑ y, ∑ z, ∑ x, star (v y) * star (A x y) * (A x z * v z) := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y, star (v y) * ∑ z, (∑ x, star (A x y) * A x z) * v z := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
    _ = star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Pi.star_apply]

private lemma spinMinus_sub_spinPlus_norm_sq {k : ℕ} {v : Conf V → ℂ}
    (hv : ∀ x, v x ≠ 0 → upCount x = k) :
    (star (spinMinus *ᵥ v) ⬝ᵥ (spinMinus *ᵥ v)).re -
      (star (spinPlus *ᵥ v) ⬝ᵥ (spinPlus *ᵥ v)).re =
    (2 * (k : ℝ) - (Fintype.card V : ℝ)) * (star v ⬝ᵥ v).re := by
  have hdiff : star (spinMinus *ᵥ v) ⬝ᵥ (spinMinus *ᵥ v) -
      star (spinPlus *ᵥ v) ⬝ᵥ (spinPlus *ᵥ v) =
      ((2 * (k : ℝ) - (Fintype.card V : ℝ) : ℝ) : ℂ) * (star v ⬝ᵥ v) := by
    rw [star_mulVec_dotProduct_mulVec, star_mulVec_dotProduct_mulVec,
      spinMinus_conjTranspose, spinPlus_conjTranspose,
      ← dotProduct_sub_eq, ← sub_mulVec_eq, spinPlus_mul_spinMinus_sub,
      smul_mulVec_eq, totalSpin_two_mulVec_of_sector hv, smul_smul,
      dotProduct_smul_eq]
    congr 1
    push_cast
    ring
  have hre := congr_arg Complex.re hdiff
  simpa [Complex.sub_re, Complex.mul_re] using hre

private lemma exists_ground_half_of_ge {K : Op V}
    (hc : ∀ a, totalSpin a * K = K * totalSpin a) :
    ∀ (d : ℕ) (v : Conf V → ℂ), v ≠ 0 → v ∈ groundSpace K →
      (∀ x, v x ≠ 0 → upCount x = Fintype.card V / 2 + d) →
      ∃ w : Conf V → ℂ, w ≠ 0 ∧ w ∈ groundSpace K ∧
        ∀ x, w x ≠ 0 → upCount x = Fintype.card V / 2
  | 0, v, hv0, hvK, hsec => ⟨v, hv0, hvK, by simpa using hsec⟩
  | d + 1, v, hv0, hvK, hsec => by
    have hpos : 0 < (star (spinMinus *ᵥ v) ⬝ᵥ (spinMinus *ᵥ v)).re := by
      have hdiff := spinMinus_sub_spinPlus_norm_sq hsec
      have hplus : 0 ≤ (star (spinPlus *ᵥ v) ⬝ᵥ (spinPlus *ᵥ v)).re :=
        star_dotProduct_self_re_nonneg _
      have hvpos : 0 < (star v ⬝ᵥ v).re := star_dotProduct_self_re_pos hv0
      have hwt : (0 : ℝ) < 2 * ((Fintype.card V / 2 + (d + 1) : ℕ) : ℝ) - (Fintype.card V : ℝ) := by
        have hnat : Fintype.card V < 2 * (Fintype.card V / 2 + (d + 1)) := by omega
        have hreal : (Fintype.card V : ℝ) < ((2 * (Fintype.card V / 2 + (d + 1)) : ℕ) : ℝ) :=
          Nat.cast_lt.mpr hnat
        rw [Nat.cast_mul, Nat.cast_ofNat] at hreal
        linarith
      nlinarith
    have hw0 : spinMinus *ᵥ v ≠ 0 := by
      intro h0
      rw [h0] at hpos
      simp [dotProduct] at hpos
    have hwK : spinMinus *ᵥ v ∈ groundSpace K :=
      mulVec_mem_groundSpace_of_commute (spinMinus_commute hc) hvK
    have hwsec : ∀ x, (spinMinus *ᵥ v) x ≠ 0 → upCount x = Fintype.card V / 2 + d :=
      spinMinus_sector (k := Fintype.card V / 2 + d) (by simpa [Nat.add_assoc] using hsec)
    exact exists_ground_half_of_ge hc d (spinMinus *ᵥ v) hw0 hwK hwsec

private lemma exists_ground_half_of_le {K : Op V}
    (hc : ∀ a, totalSpin a * K = K * totalSpin a) :
    ∀ (d k : ℕ) (v : Conf V → ℂ), k + d = Fintype.card V / 2 →
      v ≠ 0 → v ∈ groundSpace K →
      (∀ x, v x ≠ 0 → upCount x = k) →
      ∃ w : Conf V → ℂ, w ≠ 0 ∧ w ∈ groundSpace K ∧
        ∀ x, w x ≠ 0 → upCount x = Fintype.card V / 2
  | 0, k, v, hkd, hv0, hvK, hsec => ⟨v, hv0, hvK, by
      have hk : k = Fintype.card V / 2 := by omega
      simpa [hk] using hsec⟩
  | d + 1, k, v, hkd, hv0, hvK, hsec => by
    have hpos : 0 < (star (spinPlus *ᵥ v) ⬝ᵥ (spinPlus *ᵥ v)).re := by
      have hdiff := spinMinus_sub_spinPlus_norm_sq hsec
      have hminus : 0 ≤ (star (spinMinus *ᵥ v) ⬝ᵥ (spinMinus *ᵥ v)).re :=
        star_dotProduct_self_re_nonneg _
      have hvpos : 0 < (star v ⬝ᵥ v).re := star_dotProduct_self_re_pos hv0
      have hwt : 2 * (k : ℝ) - (Fintype.card V : ℝ) < 0 := by
        have hnat : 2 * k < Fintype.card V := by omega
        have hreal : ((2 * k : ℕ) : ℝ) < (Fintype.card V : ℝ) := Nat.cast_lt.mpr hnat
        rw [Nat.cast_mul, Nat.cast_ofNat] at hreal
        linarith
      nlinarith
    have hw0 : spinPlus *ᵥ v ≠ 0 := by
      intro h0
      rw [h0] at hpos
      simp [dotProduct] at hpos
    have hwK : spinPlus *ᵥ v ∈ groundSpace K :=
      mulVec_mem_groundSpace_of_commute (spinPlus_commute hc) hvK
    have hwsec : ∀ x, (spinPlus *ᵥ v) x ≠ 0 → upCount x = k + 1 :=
      spinPlus_sector hsec
    exact exists_ground_half_of_le hc d (k + 1) (spinPlus *ᵥ v) (by omega) hw0 hwK hwsec

/-- An operator that commutes with the total spin, and whose quadratic form is nonnegative on the configurations with
`⌊n/2⌋` spins up among `n` spins, is positive semidefinite. In the eigenspace of the smallest eigenvalue take a nonzero vector
whose weight `s = (up spins) - n/2` has the smallest `|s|`. If `s ≥ 1`, then `‖S⁻ v‖² = ‖S⁺ v‖² + 2 s ‖v‖² > 0`, so the vector
`S⁻ v` has a smaller `|s|`; in the same way for `s ≤ -1`, and for `s = 1/2` it leads to `s = -1/2`. -/
theorem posSemidef_of_nonnegOnSector {K : Op V} (hK : K.IsHermitian)
    (hc : ∀ a, totalSpin a * K = K * totalSpin a) (h : NonnegOnSector K (Fintype.card V / 2)) : K.PosSemidef := by
  obtain ⟨v₀, hv₀_ne, hv₀_mem⟩ := exists_ground_vector hK
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv₀_ne
  set k := upCount x₀
  let v := projSector k v₀
  have hv_ne : v ≠ 0 := by
    intro h0
    have hAt := congr_fun h0 x₀
    simp [v, projSector, k] at hAt
    exact hx₀ hAt
  have hv_mem : v ∈ groundSpace K := projSector_mem_groundSpace (hc 2) k hv₀_mem
  have hv_sec : ∀ x, v x ≠ 0 → upCount x = k := by
    intro x hx
    by_contra hxk
    exact hx (by simp [v, projSector, hxk])
  have hw_ex : ∃ w : Conf V → ℂ, w ≠ 0 ∧ w ∈ groundSpace K ∧
      ∀ x, w x ≠ 0 → upCount x = Fintype.card V / 2 := by
    by_cases hle : k ≤ Fintype.card V / 2
    · exact exists_ground_half_of_le hc (Fintype.card V / 2 - k) k v (by omega) hv_ne hv_mem hv_sec
    · exact exists_ground_half_of_ge hc (k - Fintype.card V / 2) v hv_ne hv_mem (by
        intro x hx
        have hxk := hv_sec x hx
        omega)
  obtain ⟨w, hw_ne, hw_mem, hw_sec⟩ := hw_ex
  have hE_nonneg : 0 ≤ groundEnergy K := by
    have hray : 0 ≤ (star w ⬝ᵥ (K *ᵥ w)).re := h w hw_sec
    have hwK : K *ᵥ w = (groundEnergy K : ℂ) • w := hw_mem
    have hval : (star w ⬝ᵥ (K *ᵥ w)).re = groundEnergy K * (star w ⬝ᵥ w).re := by
      rw [hwK, dotProduct_smul_eq]
      simp [Complex.mul_re]
    have hwpos : 0 < (star w ⬝ᵥ w).re := star_dotProduct_self_re_pos hw_ne
    rw [hval] at hray
    nlinarith
  have h1 : (1 : Op V).PosSemidef := Matrix.PosSemidef.one
  have h2 : ((groundEnergy K : ℂ) • (1 : Op V)).PosSemidef :=
    h1.smul (by simp [Complex.le_def, hE_nonneg])
  have hsum : (K - (groundEnergy K : ℂ) • 1 + (groundEnergy K : ℂ) • 1).PosSemidef :=
    (sub_groundEnergy_posSemidef hK).add h2
  rwa [sub_add_cancel] at hsum

end J1J2NeelLRO
