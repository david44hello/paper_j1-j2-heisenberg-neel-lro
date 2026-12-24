-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Spin.Algebra

/-!
# The reflection of the torus and the cone of reflection positive families

For a finite index type `ι` the cone consists of the limits of the sums of families `(α, γ) ↦ M_α Θ(M_γ)`, with operators
`M_α` on one half of the torus. It is closed under entrywise products, contains the exponentials of the Hamiltonians that
belong to a mirror, and the traces of its members are positive semidefinite matrices.
-/

public section

open Matrix Finset Complex Filter
open scoped ComplexConjugate ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {ax : Bool} {n : ZMod L}

theorem mirror_mirror (i : Site L) : mirror ax n (mirror ax n i) = i := by
  cases ax <;> apply Prod.ext <;> simp [mirror] <;> abel

/-- The representative of reflection about the midpoint of the residues. -/
private theorem val_neg_sub_one (z : ZMod L) :
    (-z - 1).val = L - 1 - z.val := by
  have hneg : (-1 : ZMod L).val = L - 1 := by
    cases L with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ k => simpa using ZMod.val_neg_one k
  have hz : z.val ≤ (-1 : ZMod L).val := by
    rw [hneg]
    have hlt := ZMod.val_lt z
    omega
  have heq : -z - 1 = (-1 : ZMod L) - z := by ring
  rw [heq, ZMod.val_sub hz, hneg]

theorem mirror_mem_iff (hL : Even L) (i : Site L) :
    mirror ax n i ∈ halfTorus ax n ↔ i ∉ halfTorus ax n := by
  have haux (z : ZMod L) :
      ((2 * n + 1 - z) - (n + 1)).val < L / 2 ↔
        ¬(z - (n + 1)).val < L / 2 := by
    have heq : (2 * n + 1 - z) - (n + 1) = -(z - (n + 1)) - 1 := by
      ring
    rw [heq, val_neg_sub_one]
    have hlt := ZMod.val_lt (z - (n + 1))
    obtain ⟨k, hk⟩ := hL
    omega
  cases ax with
  | false => exact haux i.1
  | true => exact haux i.2

theorem stag_mirror (hL : Even L) (i : Site L) :
    stag (mirror ax n i) = -stag i := by
  have hpowL : (-1 : ℝ) ^ L = 1 := by
    obtain ⟨k, hk⟩ := hL
    rw [hk, ← two_mul, pow_mul]
    norm_num
  have hadd (z w : ZMod L) :
      (-1 : ℝ) ^ (z + w).val = (-1 : ℝ) ^ z.val * (-1 : ℝ) ^ w.val := by
    by_cases hzw : z.val + w.val < L
    · rw [ZMod.val_add_of_lt hzw, pow_add]
    · have heq :=
        ZMod.val_add_val_of_le (a := z) (b := w) (Nat.le_of_not_gt hzw)
      calc
        (-1 : ℝ) ^ (z + w).val =
            (-1 : ℝ) ^ ((z + w).val + L) := by
              rw [pow_add, hpowL, mul_one]
        _ = (-1 : ℝ) ^ z.val * (-1 : ℝ) ^ w.val := by
          rw [← heq, pow_add]
  have hsq (z : ZMod L) :
      (-1 : ℝ) ^ z.val * (-1 : ℝ) ^ z.val = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hneg (z : ZMod L) :
      (-1 : ℝ) ^ (-z).val = (-1 : ℝ) ^ z.val := by
    have hz :
        (-1 : ℝ) ^ (-z).val * (-1 : ℝ) ^ z.val = 1 := by
      rw [← hadd, neg_add_cancel, ZMod.val_zero, pow_zero]
    calc
      (-1 : ℝ) ^ (-z).val =
          ((-1 : ℝ) ^ (-z).val * (-1 : ℝ) ^ z.val) *
            (-1 : ℝ) ^ z.val := by
              rw [mul_assoc, hsq, mul_one]
      _ = (-1 : ℝ) ^ z.val := by rw [hz, one_mul]
  have hne : L ≠ 1 := by
    obtain ⟨k, hk⟩ := hL
    omega
  have hone : (-1 : ℝ) ^ (1 : ZMod L).val = -1 := by
    rw [ZMod.val_one'' hne]
    norm_num
  have hreflect (z : ZMod L) :
      (-1 : ℝ) ^ (2 * n + 1 - z).val = -((-1 : ℝ) ^ z.val) := by
    rw [sub_eq_add_neg, hadd, hadd, hneg, hone, two_mul, hadd, hsq]
    ring
  cases ax with
  | false =>
      change (-1 : ℝ) ^ ((2 * n + 1 - i.1).val + i.2.val) =
        -((-1 : ℝ) ^ (i.1.val + i.2.val))
      rw [pow_add, pow_add, hreflect]
      ring
  | true =>
      change (-1 : ℝ) ^ (i.1.val + (2 * n + 1 - i.2).val) =
        -((-1 : ℝ) ^ (i.1.val + i.2.val))
      rw [pow_add, pow_add, hreflect]
      ring

/-- The sign attached to a configuration by time reversal. -/
private noncomputable def reflectionSign (x : Conf (Site L)) : ℂ :=
  ∏ i, if x i then 1 else -1

/-- Reflection followed by reversal of every spin. -/
private noncomputable def reflectedConf (ax : Bool) (n : ZMod L)
    (x : Conf (Site L)) : Conf (Site L) :=
  fun i => !x (mirror ax n i)

/-- Time-reversal signs are real. -/
private theorem reflectionSign_conj (x : Conf (Site L)) :
    conj (reflectionSign x) = reflectionSign x := by
  classical
  unfold reflectionSign
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  cases h : x i <;> simp [h]

private theorem reflectionSign_sq (x : Conf (Site L)) :
    reflectionSign x * reflectionSign x = 1 := by
  classical
  unfold reflectionSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i hi
  cases h : x i <;> simp [h]

private theorem reflectedConf_involutive :
    Function.Involutive (reflectedConf ax n) := by
  intro x
  funext i
  simp [reflectedConf, mirror_mirror]

private noncomputable def reflectedConfEquiv (ax : Bool) (n : ZMod L) :
    Equiv.Perm (Conf (Site L)) where
  toFun := reflectedConf ax n
  invFun := reflectedConf ax n
  left_inv := reflectedConf_involutive (ax := ax) (n := n)
  right_inv := reflectedConf_involutive (ax := ax) (n := n)

theorem timeReflection_mul (B C : Op (Site L)) :
    timeReflection ax n (B * C) =
      timeReflection ax n B * timeReflection ax n C := by
  classical
  ext x y
  change
    reflectionSign x * reflectionSign y *
        conj (∑ z, B (reflectedConf ax n x) z * C z (reflectedConf ax n y)) =
      ∑ z,
        (reflectionSign x * reflectionSign z *
            conj (B (reflectedConf ax n x) (reflectedConf ax n z))) *
          (reflectionSign z * reflectionSign y *
            conj (C (reflectedConf ax n z) (reflectedConf ax n y)))
  have hterm (z : Conf (Site L)) :
      (reflectionSign x * reflectionSign z *
          conj (B (reflectedConf ax n x) (reflectedConf ax n z))) *
        (reflectionSign z * reflectionSign y *
          conj (C (reflectedConf ax n z) (reflectedConf ax n y))) =
      reflectionSign x * reflectionSign y *
        conj (B (reflectedConf ax n x) (reflectedConf ax n z) *
          C (reflectedConf ax n z) (reflectedConf ax n y)) := by
    rw [map_mul]
    calc
      _ = (reflectionSign x * reflectionSign y) *
          (reflectionSign z * reflectionSign z) *
          (conj (B (reflectedConf ax n x) (reflectedConf ax n z)) *
            conj (C (reflectedConf ax n z) (reflectedConf ax n y))) := by
              ring
      _ = _ := by
        rw [reflectionSign_sq]
        ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  apply congrArg (fun z : ℂ => reflectionSign x * reflectionSign y * z)
  rw [map_sum]
  exact
    (Equiv.sum_comp (reflectedConfEquiv ax n)
      (fun z => conj (B (reflectedConf ax n x) z *
        C z (reflectedConf ax n y)))).symm

theorem timeReflection_add (B C : Op (Site L)) :
    timeReflection ax n (B + C) =
      timeReflection ax n B + timeReflection ax n C := by
  ext x y
  simp only [timeReflection, Matrix.add_apply, map_add, mul_add]

theorem timeReflection_smul (c : ℂ) (B : Op (Site L)) :
    timeReflection ax n (c • B) = star c • timeReflection ax n B := by
  ext x y
  change
    reflectionSign x * reflectionSign y *
        conj (c * B (reflectedConf ax n x) (reflectedConf ax n y)) =
      conj c * (reflectionSign x * reflectionSign y *
        conj (B (reflectedConf ax n x) (reflectedConf ax n y)))
  rw [map_mul]
  ring

theorem timeReflection_one : timeReflection ax n (1 : Op (Site L)) = 1 := by
  classical
  have hinj : Function.Injective (reflectedConf ax n) :=
    (reflectedConf_involutive (ax := ax) (n := n)).injective
  ext x y
  change
    reflectionSign x * reflectionSign y *
        conj ((1 : Op (Site L)) (reflectedConf ax n x) (reflectedConf ax n y)) =
      (1 : Op (Site L)) x y
  by_cases h : x = y
  · subst y
    simp [Matrix.one_apply, reflectionSign_sq]
  · have hxy : reflectedConf ax n x ≠ reflectedConf ax n y :=
      fun h' => h (hinj h')
    simp only [Matrix.one_apply, if_neg hxy, if_neg h, map_zero, mul_zero]

theorem timeReflection_conjTranspose (B : Op (Site L)) :
    timeReflection ax n Bᴴ = (timeReflection ax n B)ᴴ := by
  ext x y
  change
    reflectionSign x * reflectionSign y *
        conj (conj (B (reflectedConf ax n y) (reflectedConf ax n x))) =
      conj (reflectionSign y * reflectionSign x *
        conj (B (reflectedConf ax n y) (reflectedConf ax n x)))
  simp [map_mul, reflectionSign_conj, mul_comm, mul_left_comm, mul_assoc]

theorem trace_timeReflection (B : Op (Site L)) :
    (timeReflection ax n B).trace = star B.trace := by
  classical
  change
    (∑ x, reflectionSign x * reflectionSign x *
      conj (B (reflectedConf ax n x) (reflectedConf ax n x))) =
      conj (∑ x, B x x)
  simp_rw [reflectionSign_sq, one_mul]
  rw [map_sum]
  exact Equiv.sum_comp (reflectedConfEquiv ax n) (fun x => conj (B x x))

/-- Reflection of a single-site operator reduces to the two-spin-index formula. -/
private theorem timeReflection_siteOp (i : Site L) (m : Matrix Bool Bool ℂ) :
    timeReflection ax n (siteOp i m) =
      siteOp (mirror ax n i)
        (fun s t => (if s then (1 : ℂ) else -1) *
          (if t then (1 : ℂ) else -1) * conj (m (!s) (!t))) := by
  classical
  ext x y
  have hcond :
      (∀ j, j ≠ i →
        reflectedConf ax n x j = reflectedConf ax n y j) ↔
      (∀ j, j ≠ mirror ax n i → x j = y j) := by
    constructor
    · intro h j hj
      have hji : mirror ax n j ≠ i := by
        intro heq
        apply hj
        calc
          j = mirror ax n (mirror ax n j) := (mirror_mirror j).symm
          _ = mirror ax n i := congrArg (mirror ax n) heq
      have hj' := h (mirror ax n j) hji
      simpa [reflectedConf, mirror_mirror] using congrArg Bool.not hj'
    · intro h j hj
      have hji : mirror ax n j ≠ mirror ax n i := by
        intro heq
        apply hj
        have heq' := congrArg (mirror ax n) heq
        simpa only [mirror_mirror] using heq'
      dsimp only [reflectedConf]
      rw [h (mirror ax n j) hji]
  have hsign (h : ∀ j, j ≠ mirror ax n i → x j = y j) :
      reflectionSign x * reflectionSign y =
        (if x (mirror ax n i) then (1 : ℂ) else -1) *
          (if y (mirror ax n i) then (1 : ℂ) else -1) := by
    unfold reflectionSign
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_single (mirror ax n i)
    · intro j hj hji
      rw [h j hji]
      cases hy : y j <;> simp [hy]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  change
    reflectionSign x * reflectionSign y *
        conj (siteOp i m (reflectedConf ax n x) (reflectedConf ax n y)) =
      siteOp (mirror ax n i)
        (fun s t => (if s then (1 : ℂ) else -1) *
          (if t then (1 : ℂ) else -1) * conj (m (!s) (!t))) x y
  simp only [siteOp]
  by_cases h : ∀ j, j ≠ mirror ax n i → x j = y j
  · rw [if_pos (hcond.mpr h), if_pos h, hsign h]
    rfl
  · rw [if_neg (fun href => h (hcond.mp href)), if_neg h, map_zero, mul_zero]

theorem timeReflection_spin (a : Fin 3) (i : Site L) :
    timeReflection ax n (spin a i) = -spin a (mirror ax n i) := by
  classical
  have hpauli :
      (fun s t : Bool => (if s then (1 : ℂ) else -1) *
        (if t then (1 : ℂ) else -1) * conj (pauli a (!s) (!t))) =
      -pauli a := by
    ext s t
    fin_cases a <;> cases s <;> cases t <;> norm_num [pauli]
  have hneg (m : Matrix Bool Bool ℂ) :
      siteOp (mirror ax n i) (-m) = -siteOp (mirror ax n i) m := by
    ext x y
    change
      (if ∀ j, j ≠ mirror ax n i → x j = y j then
        -m (x (mirror ax n i)) (y (mirror ax n i)) else 0) =
      -(if ∀ j, j ≠ mirror ax n i → x j = y j then
        m (x (mirror ax n i)) (y (mirror ax n i)) else 0)
    split_ifs <;> simp
  unfold spin
  rw [timeReflection_smul, timeReflection_siteOp, hpauli, hneg]
  simp

/-- The staggered spins are mapped to staggered spins. -/
theorem timeReflection_stag_spin (hL : Even L) (a : Fin 3) (i : Site L) :
    timeReflection ax n ((stag i : ℂ) • spin a i) =
      (stag (mirror ax n i) : ℂ) • spin a (mirror ax n i) := by
  rw [timeReflection_smul, timeReflection_spin, stag_mirror hL]
  simp

theorem continuous_timeReflection :
    Continuous (timeReflection ax n : Op (Site L) → Op (Site L)) := by
  classical
  apply continuous_pi
  intro x
  apply continuous_pi
  intro y
  change Continuous (fun B : Op (Site L) =>
    reflectionSign x * reflectionSign y *
      conj (B (reflectedConf ax n x) (reflectedConf ax n y)))
  fun_prop

/-- Time reflection is a unital ring homomorphism. -/
private noncomputable def timeReflectionRingHom (ax : Bool) (n : ZMod L) :
    Op (Site L) →+* Op (Site L) where
  toFun := timeReflection ax n
  map_one' := timeReflection_one
  map_mul' := timeReflection_mul
  map_zero' := by
    ext x y
    simp [timeReflection]
  map_add' := timeReflection_add

section MatrixExpSeries

open scoped Matrix.Norms.L2Operator

/-- The exponential power series converges in the topology of finite complex matrices. -/
private theorem matrix_expSeries_hasSum {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℂ) :
    HasSum (fun k : ℕ => (k.factorial⁻¹ : ℂ) • B ^ k)
      (NormedSpace.exp B) := by
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B

end MatrixExpSeries

theorem timeReflection_exp (B : Op (Site L)) :
    timeReflection ax n (NormedSpace.exp B) =
      NormedSpace.exp (timeReflection ax n B) := by
  let f : Op (Site L) →+* Op (Site L) := timeReflectionRingHom ax n
  have hf : Continuous f := continuous_timeReflection
  have h := (matrix_expSeries_hasSum B).map f hf
  have h' :
      HasSum (fun k : ℕ => (k.factorial⁻¹ : ℂ) • (f B) ^ k)
        (f (NormedSpace.exp B)) := by
    simpa only [Function.comp_def, map_inv_natCast_smul f ℂ ℂ, map_pow] using h
  exact h'.unique (matrix_expSeries_hasSum (timeReflection ax n B))

/-- A site in the chosen half is reflected outside that half. -/
private theorem mirror_not_mem_of_mem (hL : Even L) {i : Site L}
    (hi : i ∈ halfTorus ax n) :
    mirror ax n i ∉ halfTorus ax n := by
  intro hm
  exact (mirror_mem_iff hL i).mp hm hi

/-- The reflected extension has a Kronecker constraint on the original half. -/
private theorem timeReflection_extend_apply (hL : Even L)
    (c : Op (halfTorus ax n)) (x y : Conf (Site L)) :
    timeReflection ax n (extend (halfTorus ax n) c) x y =
      if ∀ j, j ∈ halfTorus ax n → x j = y j then
        reflectionSign x * reflectionSign y *
          conj (c (fun i => !x (mirror ax n i)) (fun i => !y (mirror ax n i)))
      else 0 := by
  classical
  have hcond :
      (∀ j, j ∉ halfTorus ax n →
        reflectedConf ax n x j = reflectedConf ax n y j) ↔
      (∀ j, j ∈ halfTorus ax n → x j = y j) := by
    constructor
    · intro h j hj
      have hm := mirror_not_mem_of_mem hL hj
      have heq := congrArg Bool.not (h (mirror ax n j) hm)
      simpa only [reflectedConf, mirror_mirror, Bool.not_not] using heq
    · intro h j hj
      have hm : mirror ax n j ∈ halfTorus ax n :=
        (mirror_mem_iff hL j).mpr hj
      change (!x (mirror ax n j)) = (!y (mirror ax n j))
      rw [h (mirror ax n j) hm]
  change
    reflectionSign x * reflectionSign y *
        conj (if ∀ j, j ∉ halfTorus ax n →
            reflectedConf ax n x j = reflectedConf ax n y j then
          c (fun i => !x (mirror ax n i)) (fun i => !y (mirror ax n i))
        else 0) =
      if ∀ j, j ∈ halfTorus ax n → x j = y j then
        reflectionSign x * reflectionSign y *
          conj (c (fun i => !x (mirror ax n i)) (fun i => !y (mirror ax n i)))
      else 0
  by_cases h : ∀ j, j ∈ halfTorus ax n → x j = y j
  · rw [if_pos (hcond.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hcond.mp h')), if_neg h, map_zero, mul_zero]

/-- A configuration assembled from two configurations on the two halves. -/
private noncomputable def halfSplice (ax : Bool) (n : ZMod L)
    (x y : Conf (Site L)) : Conf (Site L) :=
  fun i => if i ∈ halfTorus ax n then x i else y i

/-- Operators on one half commute with the reflected operators. -/
theorem commute_timeReflection (hL : Even L) {B C : Op (Site L)}
    (hB : SupportedOn (halfTorus ax n) B)
    (hC : SupportedOn (halfTorus ax n) C) :
    B * timeReflection ax n C = timeReflection ax n C * B := by
  classical
  rcases hB with ⟨b, rfl⟩
  rcases hC with ⟨c, rfl⟩
  ext x y
  let p := halfSplice ax n y x
  let q := halfSplice ax n x y
  have hpout : ∀ j, j ∉ halfTorus ax n → x j = p j := by
    intro j hj
    simp [p, halfSplice, hj]
  have hpin : ∀ j, j ∈ halfTorus ax n → p j = y j := by
    intro j hj
    simp [p, halfSplice, hj]
  have hqin : ∀ j, j ∈ halfTorus ax n → x j = q j := by
    intro j hj
    simp [q, halfSplice, hj]
  have hqout : ∀ j, j ∉ halfTorus ax n → q j = y j := by
    intro j hj
    simp [q, halfSplice, hj]
  have hpa :
      (fun i : halfTorus ax n => p i) = (fun i : halfTorus ax n => y i) := by
    funext i
    exact hpin i i.property
  have hqa :
      (fun i : halfTorus ax n => q i) = (fun i : halfTorus ax n => x i) := by
    funext i
    exact (hqin i i.property).symm
  have hpr :
      (fun i : halfTorus ax n => !p (mirror ax n i)) =
        (fun i : halfTorus ax n => !x (mirror ax n i)) := by
    funext i
    rw [← hpout (mirror ax n i) (mirror_not_mem_of_mem hL i.property)]
  have hqr :
      (fun i : halfTorus ax n => !q (mirror ax n i)) =
        (fun i : halfTorus ax n => !y (mirror ax n i)) := by
    funext i
    rw [hqout (mirror ax n i) (mirror_not_mem_of_mem hL i.property)]
  have hleft :
      (extend (halfTorus ax n) b *
        timeReflection ax n (extend (halfTorus ax n) c)) x y =
      extend (halfTorus ax n) b x p *
        timeReflection ax n (extend (halfTorus ax n) c) p y := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_single p
    · intro z hz hzp
      by_cases hb : ∀ j, j ∉ halfTorus ax n → x j = z j
      · have hc : ¬∀ j, j ∈ halfTorus ax n → z j = y j := by
          intro hc
          apply hzp
          funext j
          by_cases hj : j ∈ halfTorus ax n
          · exact (hc j hj).trans (hpin j hj).symm
          · exact (hb j hj).symm.trans (hpout j hj)
        rw [timeReflection_extend_apply hL, if_neg hc, mul_zero]
      · have hz0 : extend (halfTorus ax n) b x z = 0 := if_neg hb
        rw [hz0, zero_mul]
    · intro hp
      exact (hp (Finset.mem_univ p)).elim
  have hright :
      (timeReflection ax n (extend (halfTorus ax n) c) *
        extend (halfTorus ax n) b) x y =
      timeReflection ax n (extend (halfTorus ax n) c) x q *
        extend (halfTorus ax n) b q y := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_single q
    · intro z hz hzq
      by_cases hc : ∀ j, j ∈ halfTorus ax n → x j = z j
      · have hb : ¬∀ j, j ∉ halfTorus ax n → z j = y j := by
          intro hb
          apply hzq
          funext j
          by_cases hj : j ∈ halfTorus ax n
          · exact (hc j hj).symm.trans (hqin j hj)
          · exact (hb j hj).trans (hqout j hj).symm
        have hz0 : extend (halfTorus ax n) b z y = 0 := if_neg hb
        rw [hz0, mul_zero]
      · rw [timeReflection_extend_apply hL, if_neg hc, zero_mul]
    · intro hq
      exact (hq (Finset.mem_univ q)).elim
  have hbp :
      extend (halfTorus ax n) b x p =
        b (fun i => x i) (fun i => y i) := by
    change
      (if ∀ j, j ∉ halfTorus ax n → x j = p j then
        b (fun i => x i) (fun i => p i) else 0) = _
    rw [if_pos hpout, hpa]
  have hbq :
      extend (halfTorus ax n) b q y =
        b (fun i => x i) (fun i => y i) := by
    change
      (if ∀ j, j ∉ halfTorus ax n → q j = y j then
        b (fun i => q i) (fun i => y i) else 0) = _
    rw [if_pos hqout, hqa]
  have hcp :
      timeReflection ax n (extend (halfTorus ax n) c) p y =
        reflectionSign p * reflectionSign y *
          conj (c (fun i => !x (mirror ax n i)) (fun i => !y (mirror ax n i))) := by
    rw [timeReflection_extend_apply hL, if_pos hpin, hpr]
  have hcq :
      timeReflection ax n (extend (halfTorus ax n) c) x q =
        reflectionSign x * reflectionSign q *
          conj (c (fun i => !x (mirror ax n i)) (fun i => !y (mirror ax n i))) := by
    rw [timeReflection_extend_apply hL, if_pos hqin, hqr]
  have hsign :
      reflectionSign p * reflectionSign y =
        reflectionSign x * reflectionSign q := by
    unfold reflectionSign
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    by_cases hjA : j ∈ halfTorus ax n
    · cases hx : x j <;> cases hy : y j <;>
        simp [p, q, halfSplice, hjA, hx, hy]
    · simp [p, q, halfSplice, hjA]
  rw [hleft, hright, hbp, hbq, hcp, hcq, hsign]
  exact mul_comm _ _

/-- A full configuration is determined by its two reflected half-configurations. -/
private noncomputable def reflectionHalvesEquiv (hL : Even L) :
    Conf (Site L) ≃ Conf (halfTorus ax n) × Conf (halfTorus ax n) where
  toFun x := (fun i => x i, fun i => !x (mirror ax n i))
  invFun uv i :=
    if hi : i ∈ halfTorus ax n then uv.1 ⟨i, hi⟩
    else !uv.2 ⟨mirror ax n i, (mirror_mem_iff hL i).mpr hi⟩
  left_inv x := by
    funext i
    change
      (if hi : i ∈ halfTorus ax n then x i
        else !(!x (mirror ax n (mirror ax n i)))) = x i
    simp [mirror_mirror]
  right_inv uv := by
    apply Prod.ext
    · funext i
      change
        (if hi : (i : Site L) ∈ halfTorus ax n then uv.1 ⟨i, hi⟩
          else !uv.2 ⟨mirror ax n i, (mirror_mem_iff hL i).mpr hi⟩) = uv.1 i
      rw [dif_pos i.property]
    · funext i
      have hm : mirror ax n (i : Site L) ∉ halfTorus ax n :=
        mirror_not_mem_of_mem hL i.property
      change
        (!(if hi : mirror ax n (i : Site L) ∈ halfTorus ax n then
          uv.1 ⟨mirror ax n i, hi⟩
        else !uv.2 ⟨mirror ax n (mirror ax n i),
          (mirror_mem_iff hL (mirror ax n i)).mpr hi⟩)) = uv.2 i
      simp only [dif_neg hm, Bool.not_not]
      exact congrArg uv.2 (Subtype.ext (mirror_mirror (i : Site L)))

/-- The trace of a product of the two halves factors. -/
theorem trace_mul_timeReflection (hL : Even L) (b c : Op (halfTorus ax n)) :
    (extend (halfTorus ax n) b *
      timeReflection ax n (extend (halfTorus ax n) c)).trace =
        b.trace * star c.trace := by
  classical
  have hdiag (x : Conf (Site L)) :
      (extend (halfTorus ax n) b *
        timeReflection ax n (extend (halfTorus ax n) c)) x x =
      b (fun i => x i) (fun i => x i) *
        conj (c (fun i => !x (mirror ax n i)) (fun i => !x (mirror ax n i))) := by
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single x]
    · have hin : ∀ j, j ∈ halfTorus ax n → x j = x j := by
        intro j hj
        rfl
      rw [timeReflection_extend_apply hL, if_pos hin, reflectionSign_sq, one_mul]
      simp [extend]
    · intro z hz hzx
      by_cases hout : ∀ j, j ∉ halfTorus ax n → x j = z j
      · have hin : ¬∀ j, j ∈ halfTorus ax n → z j = x j := by
          intro hin
          apply hzx
          funext j
          by_cases hj : j ∈ halfTorus ax n
          · exact hin j hj
          · exact (hout j hj).symm
        rw [timeReflection_extend_apply hL, if_neg hin, mul_zero]
      · have hz0 : extend (halfTorus ax n) b x z = 0 := if_neg hout
        rw [hz0, zero_mul]
    · intro hx
      exact (hx (Finset.mem_univ x)).elim
  change
    (∑ x, (extend (halfTorus ax n) b *
      timeReflection ax n (extend (halfTorus ax n) c)) x x) =
        b.trace * star c.trace
  simp_rw [hdiag]
  calc
    _ = ∑ uv : Conf (halfTorus ax n) × Conf (halfTorus ax n),
        b uv.1 uv.1 * conj (c uv.2 uv.2) :=
      Equiv.sum_comp (reflectionHalvesEquiv (ax := ax) (n := n) hL)
        (fun uv : Conf (halfTorus ax n) × Conf (halfTorus ax n) =>
          b uv.1 uv.1 * conj (c uv.2 uv.2))
    _ = b.trace * star c.trace := by
      change
        (∑ uv : Conf (halfTorus ax n) × Conf (halfTorus ax n),
          b uv.1 uv.1 * conj (c uv.2 uv.2)) =
        (∑ u, b u u) * conj (∑ v, c v v)
      rw [Fintype.sum_prod_type, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mul_sum]

/-- The closed cone of the families `(α, γ) ↦ ∑_k M_(k,α) Θ(M_(k,γ))` with operators `M_(k,α)` on one half. -/
def reflCone (ax : Bool) (n : ZMod L) (ι : Type) :
    Set (ι → ι → Op (Site L)) :=
  closure {Y | ∃ (m : ℕ) (M : Fin m → ι → Op (Site L)),
    (∀ k α, SupportedOn (halfTorus ax n) (M k α)) ∧
      Y = fun α γ => ∑ k, M k α * timeReflection ax n (M k γ)}

variable {ι : Type}

theorem isClosed_reflCone : IsClosed (reflCone ax n ι) := isClosed_closure

private theorem reflCone_zero :
    (fun _ _ => (0 : Op (Site L))) ∈ reflCone ax n ι := by
  classical
  apply subset_closure
  refine ⟨0, fun _ _ => 0, ?_, ?_⟩
  · intro k
    exact Fin.elim0 k
  · funext α γ
    simp

theorem reflCone_single {M : ι → Op (Site L)}
    (hM : ∀ α, SupportedOn (halfTorus ax n) (M α)) :
    (fun α γ => M α * timeReflection ax n (M γ)) ∈ reflCone ax n ι := by
  classical
  apply subset_closure
  refine ⟨1, fun _ α => M α, ?_, ?_⟩
  · intro k α
    exact hM α
  · funext α γ
    simp

theorem reflCone_one : (fun _ _ => 1) ∈ reflCone ax n ι := by
  classical
  have h1 : SupportedOn (halfTorus ax n) (1 : Op (Site L)) :=
    ⟨1, (extend_one (halfTorus ax n)).symm⟩
  simpa only [timeReflection_one, mul_one] using
    (reflCone_single (ax := ax) (n := n)
      (M := fun _ : ι => (1 : Op (Site L))) (fun _ => h1))

theorem reflCone_add {Y Z : ι → ι → Op (Site L)}
    (hY : Y ∈ reflCone ax n ι) (hZ : Z ∈ reflCone ax n ι) :
    (fun α γ => Y α γ + Z α γ) ∈ reflCone ax n ι := by
  classical
  let S : Set (ι → ι → Op (Site L)) :=
    {W | ∃ (m : ℕ) (M : Fin m → ι → Op (Site L)),
      (∀ k α, SupportedOn (halfTorus ax n) (M k α)) ∧
        W = fun α γ => ∑ k, M k α * timeReflection ax n (M k γ)}
  have hcore (X W : ι → ι → Op (Site L)) (hX : X ∈ S) (hW : W ∈ S) :
      X + W ∈ S := by
    rcases hX with ⟨p, M, hM, rfl⟩
    rcases hW with ⟨q, N, hN, rfl⟩
    refine ⟨p + q, Fin.addCases M N, ?_, ?_⟩
    · intro k
      refine Fin.addCases (fun j α => ?_) (fun j α => ?_) k
      · simpa using hM j α
      · simpa using hN j α
    · funext α γ
      simp [Fin.sum_univ_add]
  change Y ∈ closure S at hY
  change Z ∈ closure S at hZ
  change Y + Z ∈ closure S
  have hleft (X : ι → ι → Op (Site L)) (hX : X ∈ S) :
      ∀ W ∈ closure S, X + W ∈ closure S := by
    refine closure_minimal (t := {W | X + W ∈ closure S}) ?_ ?_
    · intro W hW
      exact subset_closure (hcore X W hX hW)
    · have hcont : Continuous (fun W : ι → ι → Op (Site L) => X + W) :=
        continuous_const.add continuous_id
      exact (isClosed_closure : IsClosed (closure S)).preimage hcont
  refine (closure_minimal (t := {X | X + Z ∈ closure S}) ?_ ?_) hY
  · intro X hX
    exact hleft X hX Z hZ
  · have hcont : Continuous (fun X : ι → ι → Op (Site L) => X + Z) :=
      continuous_id.add continuous_const
    exact (isClosed_closure : IsClosed (closure S)).preimage hcont

theorem reflCone_sum {κ : Type*} (s : Finset κ)
    {Y : κ → ι → ι → Op (Site L)}
    (hY : ∀ k ∈ s, Y k ∈ reflCone ax n ι) :
    (fun α γ => ∑ k ∈ s, Y k α γ) ∈ reflCone ax n ι := by
  classical
  revert hY
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simpa only [Finset.sum_empty] using
        (reflCone_zero (ax := ax) (n := n) (ι := ι))
  | @insert k s hk ih =>
      intro hY
      simpa only [Finset.sum_insert hk] using
        (reflCone_add
          (hY k (Finset.mem_insert_self k s))
          (ih (fun j hj => hY j (Finset.mem_insert_of_mem hj))))

/-- Scalar multiplication preserves support on a set of sites. -/
private theorem supportedOn_smul {V : Type*} [Fintype V] [DecidableEq V]
    {A : Set V} [DecidablePred (· ∈ A)] {B : Op V}
    (c : ℂ) (hB : SupportedOn A B) : SupportedOn A (c • B) := by
  classical
  rcases hB with ⟨b, rfl⟩
  refine ⟨c • b, ?_⟩
  ext x y
  by_cases h : ∀ j, j ∉ A → x j = y j
  · simp [extend, h]
  · simp [extend, h]

/-- Products preserve support on a set of sites. -/
private theorem supportedOn_mul {V : Type*} [Fintype V] [DecidableEq V]
    {A : Set V} [DecidablePred (· ∈ A)] {B C : Op V}
    (hB : SupportedOn A B) (hC : SupportedOn A C) :
    SupportedOn A (B * C) := by
  rcases hB with ⟨b, rfl⟩
  rcases hC with ⟨c, rfl⟩
  exact ⟨b * c, extend_mul A b c⟩

theorem reflCone_smul {Y : ι → ι → Op (Site L)}
    (hY : Y ∈ reflCone ax n ι) {c : ℝ} (hc : 0 ≤ c) :
    (fun α γ => (c : ℂ) • Y α γ) ∈ reflCone ax n ι := by
  classical
  let S : Set (ι → ι → Op (Site L)) :=
    {W | ∃ (m : ℕ) (M : Fin m → ι → Op (Site L)),
      (∀ k α, SupportedOn (halfTorus ax n) (M k α)) ∧
        W = fun α γ => ∑ k, M k α * timeReflection ax n (M k γ)}
  have hsqrt : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt hc)
  have hcore (W : ι → ι → Op (Site L)) (hW : W ∈ S) :
      (c : ℂ) • W ∈ S := by
    rcases hW with ⟨m, M, hM, rfl⟩
    refine ⟨m, fun k α => (Real.sqrt c : ℂ) • M k α, ?_, ?_⟩
    · intro k α
      exact supportedOn_smul (Real.sqrt c : ℂ) (hM k α)
    · funext α γ
      change
        (c : ℂ) • (∑ k, M k α * timeReflection ax n (M k γ)) =
          ∑ k, ((Real.sqrt c : ℂ) • M k α) *
            timeReflection ax n ((Real.sqrt c : ℂ) • M k γ)
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [timeReflection_smul]
      rw [show star (Real.sqrt c : ℂ) = (Real.sqrt c : ℂ) by simp]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hsqrt]
  change Y ∈ closure S at hY
  change (c : ℂ) • Y ∈ closure S
  refine (closure_minimal
    (t := {W : ι → ι → Op (Site L) | (c : ℂ) • W ∈ closure S}) ?_ ?_) hY
  · intro W hW
    exact subset_closure (hcore W hW)
  · have hcont :
        Continuous (fun W : ι → ι → Op (Site L) => (c : ℂ) • W) := by
      apply continuous_pi
      intro α
      apply continuous_pi
      intro γ
      apply continuous_pi
      intro x
      apply continuous_pi
      intro y
      change Continuous (fun W : ι → ι → Op (Site L) => (c : ℂ) * W α γ x y)
      fun_prop
    exact (isClosed_closure : IsClosed (closure S)).preimage hcont

/-- The cone is closed under entrywise products, because the two halves commute. -/
theorem reflCone_mul (hL : Even L) {Y Z : ι → ι → Op (Site L)}
    (hY : Y ∈ reflCone ax n ι) (hZ : Z ∈ reflCone ax n ι) :
    (fun α γ => Y α γ * Z α γ) ∈ reflCone ax n ι := by
  classical
  let S : Set (ι → ι → Op (Site L)) :=
    {W | ∃ (m : ℕ) (M : Fin m → ι → Op (Site L)),
      (∀ k α, SupportedOn (halfTorus ax n) (M k α)) ∧
        W = fun α γ => ∑ k, M k α * timeReflection ax n (M k γ)}
  have hcore (X W : ι → ι → Op (Site L)) (hX : X ∈ S) (hW : W ∈ S) :
      (fun α γ => X α γ * W α γ) ∈ reflCone ax n ι := by
    rcases hX with ⟨p, M, hM, rfl⟩
    rcases hW with ⟨q, N, hN, rfl⟩
    have hprod (k : Fin p) (l : Fin q) (α γ : ι) :
        (M k α * timeReflection ax n (M k γ)) *
            (N l α * timeReflection ax n (N l γ)) =
          (M k α * N l α) * timeReflection ax n (M k γ * N l γ) := by
      rw [timeReflection_mul]
      calc
        _ = M k α * (timeReflection ax n (M k γ) * N l α) *
            timeReflection ax n (N l γ) := by
              simp only [mul_assoc]
        _ = M k α * (N l α * timeReflection ax n (M k γ)) *
            timeReflection ax n (N l γ) := by
              rw [← commute_timeReflection hL (hN l α) (hM k γ)]
        _ = _ := by
          simp only [mul_assoc]
    have hsingle (k : Fin p) (l : Fin q) :
        (fun α γ =>
          (M k α * timeReflection ax n (M k γ)) *
            (N l α * timeReflection ax n (N l γ))) ∈ reflCone ax n ι := by
      simp_rw [hprod]
      exact reflCone_single (fun α => supportedOn_mul (hM k α) (hN l α))
    have hsum :
        (fun α γ => ∑ k : Fin p, ∑ l : Fin q,
          (M k α * timeReflection ax n (M k γ)) *
            (N l α * timeReflection ax n (N l γ))) ∈ reflCone ax n ι := by
      apply reflCone_sum Finset.univ
      intro k hk
      exact reflCone_sum Finset.univ (fun l hl => hsingle k l)
    convert hsum using 1
    funext α γ
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mul_sum]
  change Y ∈ closure S at hY
  change Z ∈ closure S at hZ
  have hleft (X : ι → ι → Op (Site L)) (hX : X ∈ S) :
      ∀ W ∈ closure S,
        (fun α γ => X α γ * W α γ) ∈ reflCone ax n ι := by
    refine closure_minimal
      (t := {W : ι → ι → Op (Site L) |
        (fun α γ => X α γ * W α γ) ∈ reflCone ax n ι}) ?_ ?_
    · intro W hW
      exact hcore X W hX hW
    · have hcont :
          Continuous (fun W : ι → ι → Op (Site L) =>
            fun α γ => X α γ * W α γ) := by
        apply continuous_pi
        intro α
        apply continuous_pi
        intro γ
        have heval :
            Continuous (fun W : ι → ι → Op (Site L) => W α γ) := by
          fun_prop
        exact continuous_const.mul heval
      exact (isClosed_reflCone (ax := ax) (n := n) (ι := ι)).preimage hcont
  refine (closure_minimal
    (t := {X : ι → ι → Op (Site L) |
      (fun α γ => X α γ * Z α γ) ∈ reflCone ax n ι}) ?_ ?_) hY
  · intro X hX
    exact hleft X hX Z hZ
  · have hcont :
        Continuous (fun X : ι → ι → Op (Site L) =>
          fun α γ => X α γ * Z α γ) := by
      apply continuous_pi
      intro α
      apply continuous_pi
      intro γ
      have heval :
          Continuous (fun X : ι → ι → Op (Site L) => X α γ) := by
        fun_prop
      exact heval.mul continuous_const
    exact (isClosed_reflCone (ax := ax) (n := n) (ι := ι)).preimage hcont

theorem reflCone_pow (hL : Even L) {Y : ι → ι → Op (Site L)}
    (hY : Y ∈ reflCone ax n ι) (m : ℕ) :
    (fun α γ => Y α γ ^ m) ∈ reflCone ax n ι := by
  induction m with
  | zero =>
      simpa only [pow_zero] using
        (reflCone_one (ax := ax) (n := n) (ι := ι))
  | succ m ih =>
      simpa only [pow_succ] using (reflCone_mul hL ih hY)

theorem reflCone_exp (hL : Even L) [Finite ι]
    {Y : ι → ι → Op (Site L)} (hY : Y ∈ reflCone ax n ι) :
    (fun α γ => NormedSpace.exp (Y α γ)) ∈ reflCone ax n ι := by
  classical
  have hsum (m : ℕ) :
      (fun α γ => ∑ k ∈ Finset.range m,
        (k.factorial⁻¹ : ℂ) • Y α γ ^ k) ∈ reflCone ax n ι := by
    apply reflCone_sum (Finset.range m)
    intro k hk
    simpa using
      (reflCone_smul (reflCone_pow hL hY k)
        (c := (k.factorial : ℝ)⁻¹) (by positivity))
  have hlim :
      Tendsto
        (fun m : ℕ => fun α γ => ∑ k ∈ Finset.range m,
          (k.factorial⁻¹ : ℂ) • Y α γ ^ k)
        atTop (nhds (fun α γ => NormedSpace.exp (Y α γ))) := by
    apply tendsto_pi_nhds.mpr
    intro α
    apply tendsto_pi_nhds.mpr
    intro γ
    exact (matrix_expSeries_hasSum (Y α γ)).tendsto_sum_nat
  exact
    (isClosed_reflCone (ax := ax) (n := n) (ι := ι)).mem_of_tendsto
      hlim (Filter.Eventually.of_forall hsum)

section MatrixProductDefect

open Asymptotics
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false in
/-- The derivative at zero of a scalar-parameter matrix exponential is its generator. -/
private theorem matrix_exp_smul_hasDerivAt_zero
    {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    HasDerivAt (fun t : ℂ => NormedSpace.exp (t • A)) A 0 := by
  first
  | simpa using! (NormedSpace.hasDerivAt_exp_smul_const A (0 : ℂ))
  | simpa using! (NormedSpace.hasDerivAt_exp_smul_const (0 : ℂ) A)
  | have h :
        HasDerivAt (fun t : ℂ => NormedSpace.exp (t • A))
          (NormedSpace.exp ((0 : ℂ) • A) * A) 0 := by
        exact?
    simpa using! h
  | have h :
        HasDerivAt (fun t : ℂ => NormedSpace.exp (t • A))
          (A * NormedSpace.exp ((0 : ℂ) • A)) 0 := by
        exact?
    simpa using! h

set_option backward.isDefEq.respectTransparency false in
/-- The local defect of the exponential product formula is smaller than its step size. -/
private theorem matrix_trotter_defect_isLittleO
    {m : Type*} [Fintype m] [DecidableEq m] (A B : Matrix m m ℂ) :
    (fun t : ℂ =>
      NormedSpace.exp (t • A) * NormedSpace.exp (t • B) -
        NormedSpace.exp (t • (A + B))) =o[nhds (0 : ℂ)]
      (fun t : ℂ => t) := by
  have hderiv :
      HasDerivAt
        (fun t : ℂ =>
          NormedSpace.exp (t • A) * NormedSpace.exp (t • B) -
            NormedSpace.exp (t • (A + B)))
        0 0 := by
    simpa using!
      ((matrix_exp_smul_hasDerivAt_zero A).mul
        (matrix_exp_smul_hasDerivAt_zero B)).sub
          (matrix_exp_smul_hasDerivAt_zero (A + B))
  have h := hderiv.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h
  simpa [ContinuousLinearMap.smulRight_apply] using! h

end MatrixProductDefect

/-- A common norm bound controls the difference of noncommuting powers. -/
private theorem norm_pow_succ_sub_pow_succ_le {R : Type*} [NormedRing R]
    (X Z : R) {r : ℝ} (hr : 0 ≤ r)
    (hX : ‖X‖ ≤ r) (hZ : ‖Z‖ ≤ r) (k : ℕ) :
    ‖X ^ (k + 1) - Z ^ (k + 1)‖ ≤
      ((k : ℝ) + 1) * r ^ k * ‖X - Z‖ := by
  have hZpow (j : ℕ) : ‖Z ^ (j + 1)‖ ≤ r ^ (j + 1) := by
    induction j with
    | zero =>
        simpa using hZ
    | succ j ih =>
        calc
          ‖Z ^ (j + 1 + 1)‖ ≤ ‖Z ^ (j + 1)‖ * ‖Z‖ := by
            rw [pow_succ Z (j + 1)]
            exact norm_mul_le _ _
          _ ≤ r ^ (j + 1) * r :=
            mul_le_mul ih hZ (norm_nonneg _) (pow_nonneg hr _)
          _ = r ^ (j + 1 + 1) := (pow_succ r (j + 1)).symm
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have heq :
          X ^ (k + 1 + 1) - Z ^ (k + 1 + 1) =
            (X ^ (k + 1) - Z ^ (k + 1)) * X +
              Z ^ (k + 1) * (X - Z) := by
        rw [pow_succ X (k + 1), pow_succ Z (k + 1)]
        noncomm_ring
      calc
        ‖X ^ (k + 1 + 1) - Z ^ (k + 1 + 1)‖ =
            ‖(X ^ (k + 1) - Z ^ (k + 1)) * X +
              Z ^ (k + 1) * (X - Z)‖ := congrArg norm heq
        _ ≤ ‖(X ^ (k + 1) - Z ^ (k + 1)) * X‖ +
            ‖Z ^ (k + 1) * (X - Z)‖ := norm_add_le _ _
        _ ≤ ‖X ^ (k + 1) - Z ^ (k + 1)‖ * ‖X‖ +
            ‖Z ^ (k + 1)‖ * ‖X - Z‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ (((k : ℝ) + 1) * r ^ k * ‖X - Z‖) * r +
            r ^ (k + 1) * ‖X - Z‖ := by
          exact add_le_add
            (mul_le_mul ih hX (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_right (hZpow k) (norm_nonneg _))
        _ = (((k + 1 : ℕ) : ℝ) + 1) * r ^ (k + 1) * ‖X - Z‖ := by
          simp only [Nat.cast_add, Nat.cast_one, pow_succ]
          ring

section MatrixTrotterConvergence

open Asymptotics
open scoped Matrix.Norms.L2Operator

/-- The operator norm of a matrix exponential is bounded by the scalar exponential. -/
private theorem matrix_exp_norm_bound
    {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  classical
  by_cases hm : Nonempty m
  · letI : Nonempty m := hm
    haveI : NormOneClass (Matrix m m ℂ) := ⟨CStarRing.norm_one⟩
    have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
    have h2 : HasSum (fun k : ℕ => ‖A‖ ^ k / (k.factorial : ℝ)) (Real.exp ‖A‖) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ‖A‖
    rw [← h1.tsum_eq]
    refine tsum_of_norm_bounded h2 fun k => ?_
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le A k) (by positivity)
  · haveI : IsEmpty m := ⟨fun i => hm ⟨i⟩⟩
    have hz : NormedSpace.exp A = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero]
    exact (Real.exp_pos _).le

/-- Natural powers of a matrix exponential multiply its generator by a natural scalar. -/
private theorem matrix_exp_nat_smul
    {m : Type*} [Fintype m] [DecidableEq m]
    (Z : Matrix m m ℂ) (k : ℕ) :
    (NormedSpace.exp Z) ^ k = NormedSpace.exp ((k : ℂ) • Z) := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hc : Commute ((k : ℂ) • Z) Z := by
        show ((k : ℂ) • Z) * Z = Z * ((k : ℂ) • Z)
        simp only [smul_mul_assoc, mul_smul_comm]
      rw [pow_succ, ih, ← Matrix.exp_add_of_commute _ _ hc]
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]

/-- Taking the reciprocal step and then the corresponding power recovers the exponential. -/
private theorem matrix_exp_inv_nat_smul_pow
    {m : Type*} [Fintype m] [DecidableEq m]
    (Z : Matrix m m ℂ) {k : ℕ} (hk : k ≠ 0) :
    (NormedSpace.exp ((k : ℂ)⁻¹ • Z)) ^ k = NormedSpace.exp Z := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [matrix_exp_nat_smul, smul_smul]
  simp [hk']

/-- The split and unsplit exponential steps have a common scalar norm bound. -/
private theorem matrix_trotter_step_norm_le
    {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) (k : ℕ) :
    ‖NormedSpace.exp ((k : ℂ)⁻¹ • A) *
        NormedSpace.exp ((k : ℂ)⁻¹ • B)‖ ≤
        Real.exp ((k : ℝ)⁻¹ * (‖A‖ + ‖B‖)) ∧
      ‖NormedSpace.exp ((k : ℂ)⁻¹ • (A + B))‖ ≤
        Real.exp ((k : ℝ)⁻¹ * (‖A‖ + ‖B‖)) := by
  have hnorm : ‖(k : ℂ)⁻¹‖ = (k : ℝ)⁻¹ := by simp
  constructor
  · calc
      ‖NormedSpace.exp ((k : ℂ)⁻¹ • A) *
          NormedSpace.exp ((k : ℂ)⁻¹ • B)‖ ≤
          ‖NormedSpace.exp ((k : ℂ)⁻¹ • A)‖ *
            ‖NormedSpace.exp ((k : ℂ)⁻¹ • B)‖ :=
        norm_mul_le _ _
      _ ≤ Real.exp ‖(k : ℂ)⁻¹ • A‖ *
          Real.exp ‖(k : ℂ)⁻¹ • B‖ :=
        mul_le_mul
          (matrix_exp_norm_bound ((k : ℂ)⁻¹ • A))
          (matrix_exp_norm_bound ((k : ℂ)⁻¹ • B))
          (norm_nonneg _)
          (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((k : ℝ)⁻¹ * (‖A‖ + ‖B‖)) := by
        rw [← Real.exp_add, norm_smul, norm_smul, hnorm]
        congr 1
        ring
  · calc
      ‖NormedSpace.exp ((k : ℂ)⁻¹ • (A + B))‖ ≤
          Real.exp ‖(k : ℂ)⁻¹ • (A + B)‖ :=
        matrix_exp_norm_bound _
      _ ≤ Real.exp ((k : ℝ)⁻¹ * (‖A‖ + ‖B‖)) := by
        apply Real.exp_le_exp.mpr
        rw [norm_smul, hnorm]
        exact mul_le_mul_of_nonneg_left (norm_add_le A B) (by positivity)

/-- The local defect, multiplied by the number of steps, tends to zero. -/
private theorem matrix_trotter_scaled_defect_tendsto_zero
    {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) :
    Tendsto
      (fun k : ℕ =>
        (k : ℝ) *
          ‖NormedSpace.exp ((k : ℂ)⁻¹ • A) *
              NormedSpace.exp ((k : ℂ)⁻¹ • B) -
            NormedSpace.exp ((k : ℂ)⁻¹ • (A + B))‖)
      atTop (nhds 0) := by
  have hdefect := matrix_trotter_defect_isLittleO A B
  have hinvReal :
      Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv :
      Tendsto (fun k : ℕ => (k : ℂ)⁻¹) atTop (nhds 0) := by
    have hcast :
        (fun k : ℕ => (k : ℂ)⁻¹) =
          (Complex.ofReal ∘ fun k : ℕ => (k : ℝ)⁻¹) := by
      funext k
      change (k : ℂ)⁻¹ = (((k : ℝ)⁻¹ : ℝ) : ℂ)
      push_cast <;> rfl
    rw [hcast]
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hinvReal
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall :
      ∀ᶠ t : ℂ in nhds 0,
        ‖NormedSpace.exp (t • A) * NormedSpace.exp (t • B) -
          NormedSpace.exp (t • (A + B))‖ ≤ (ε / 2) * ‖t‖ := by
    first
    | exact hdefect.bound (half_pos hε)
    | exact (hdefect.def (half_pos hε)).bound
    | exact (Asymptotics.isLittleO_iff.mp hdefect) (ε / 2) (half_pos hε)
  filter_upwards [hinv.eventually hsmall, eventually_ge_atTop 1] with k hk hk1
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (show 0 < k by omega)
  have hknorm : ‖(k : ℂ)⁻¹‖ = (k : ℝ)⁻¹ := by simp
  rw [hknorm] at hk
  have hscaled :
      (k : ℝ) *
          ‖NormedSpace.exp ((k : ℂ)⁻¹ • A) *
              NormedSpace.exp ((k : ℂ)⁻¹ • B) -
            NormedSpace.exp ((k : ℂ)⁻¹ • (A + B))‖ ≤ ε / 2 := by
    calc
      _ ≤ (k : ℝ) * ((ε / 2) * (k : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hk (le_of_lt hkpos)
      _ = (ε / 2) * ((k : ℝ) * (k : ℝ)⁻¹) := by ring
      _ = ε / 2 := by
        rw [mul_inv_cancel₀ (ne_of_gt hkpos), mul_one]
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (le_of_lt hkpos) (norm_nonneg _))]
  exact lt_of_le_of_lt hscaled (by linarith)

/-- The global product error is bounded by the scaled local defect. -/
private theorem matrix_trotter_power_error_le
    {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) {k : ℕ} (hk : 0 < k) :
    ‖(NormedSpace.exp ((k : ℂ)⁻¹ • A) *
          NormedSpace.exp ((k : ℂ)⁻¹ • B)) ^ k -
        NormedSpace.exp (A + B)‖ ≤
      Real.exp (‖A‖ + ‖B‖) *
        ((k : ℝ) *
          ‖NormedSpace.exp ((k : ℂ)⁻¹ • A) *
              NormedSpace.exp ((k : ℂ)⁻¹ • B) -
            NormedSpace.exp ((k : ℂ)⁻¹ • (A + B))‖) := by
  cases k with
  | zero => omega
  | succ j =>
      let X : Matrix m m ℂ :=
        NormedSpace.exp (((j + 1 : ℕ) : ℂ)⁻¹ • A) *
          NormedSpace.exp (((j + 1 : ℕ) : ℂ)⁻¹ • B)
      let Z : Matrix m m ℂ :=
        NormedSpace.exp (((j + 1 : ℕ) : ℂ)⁻¹ • (A + B))
      let r : ℝ :=
        Real.exp (((j + 1 : ℕ) : ℝ)⁻¹ * (‖A‖ + ‖B‖))
      have hr : 0 ≤ r := le_of_lt (Real.exp_pos _)
      have hbounds : ‖X‖ ≤ r ∧ ‖Z‖ ≤ r :=
        matrix_trotter_step_norm_le A B (j + 1)
      have hp :=
        norm_pow_succ_sub_pow_succ_le X Z hr hbounds.1 hbounds.2 j
      have hrpow : r ^ j ≤ Real.exp (‖A‖ + ‖B‖) := by
        dsimp only [r]
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hfrac :
            (j : ℝ) * (((j + 1 : ℕ) : ℝ)⁻¹) ≤ 1 := by
          simp only [Nat.cast_add, Nat.cast_one]
          have hi : 0 ≤ ((j : ℝ) + 1)⁻¹ := by positivity
          have hc :
              ((j : ℝ) + 1) * ((j : ℝ) + 1)⁻¹ = 1 :=
            mul_inv_cancel₀ (by positivity)
          nlinarith
        simpa only [mul_assoc, one_mul] using
          mul_le_mul_of_nonneg_right hfrac
            (add_nonneg (norm_nonneg A) (norm_nonneg B))
      have hstep :
          ‖X ^ (j + 1) - Z ^ (j + 1)‖ ≤
            (((j + 1 : ℕ) : ℝ) * r ^ j) * ‖X - Z‖ := by
        simpa only [Nat.cast_add, Nat.cast_one] using hp
      have hfinal :
          ‖X ^ (j + 1) - Z ^ (j + 1)‖ ≤
            Real.exp (‖A‖ + ‖B‖) *
              (((j + 1 : ℕ) : ℝ) * ‖X - Z‖) := by
        calc
          _ ≤ (((j + 1 : ℕ) : ℝ) * r ^ j) * ‖X - Z‖ := hstep
          _ ≤ (((j + 1 : ℕ) : ℝ) * Real.exp (‖A‖ + ‖B‖)) *
              ‖X - Z‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg _))
              (norm_nonneg _)
          _ = _ := by ring
      dsimp only [X, Z] at hfinal
      rw [matrix_exp_inv_nat_smul_pow (A + B) (Nat.succ_ne_zero j)] at hfinal
      exact hfinal

/-- The product formula of Lie and Trotter for matrices. -/
theorem tendsto_trotter {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) :
    Tendsto
      (fun k : ℕ =>
        (NormedSpace.exp ((k : ℂ)⁻¹ • A) *
          NormedSpace.exp ((k : ℂ)⁻¹ • B)) ^ k)
      atTop (nhds (NormedSpace.exp (A + B))) := by
  have hzero :
      Tendsto
        (fun k : ℕ =>
          Real.exp (‖A‖ + ‖B‖) *
            ((k : ℝ) *
              ‖NormedSpace.exp ((k : ℂ)⁻¹ • A) *
                  NormedSpace.exp ((k : ℂ)⁻¹ • B) -
                NormedSpace.exp ((k : ℂ)⁻¹ • (A + B))‖))
        atTop (nhds 0) := by
    simpa using
      (tendsto_const_nhds.mul (matrix_trotter_scaled_defect_tendsto_zero A B))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero'
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hzero
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact matrix_trotter_power_error_le A B (by omega)

end MatrixTrotterConvergence

/-- Extension of operators is a unital ring homomorphism. -/
private noncomputable def extendRingHom {V : Type*} [Fintype V] [DecidableEq V]
    (A : Set V) [DecidablePred (· ∈ A)] : Op A →+* Op V where
  toFun := extend A
  map_one' := extend_one A
  map_mul' := fun b c => (extend_mul A b c).symm
  map_zero' := by
    ext x y
    simp [extend]
  map_add' := by
    intro b c
    ext x y
    simp only [extend, Matrix.add_apply]
    split_ifs <;> simp

/-- Extension is continuous in the entrywise topology. -/
private theorem continuous_extend {V : Type*} [Fintype V] [DecidableEq V]
    (A : Set V) [DecidablePred (· ∈ A)] :
    Continuous (extend A : Op A → Op V) := by
  classical
  apply continuous_pi
  intro x
  apply continuous_pi
  intro y
  change Continuous (fun b : Op A =>
    if ∀ j, j ∉ A → x j = y j then b (fun i => x i) (fun i => y i) else 0)
  by_cases h : ∀ j, j ∉ A → x j = y j
  · simp only [if_pos h]
    fun_prop
  · simp only [if_neg h]
    exact continuous_const

/-- Exponentiation preserves support on a set of sites. -/
private theorem supportedOn_exp {V : Type*} [Fintype V] [DecidableEq V]
    {A : Set V} [DecidablePred (· ∈ A)] {B : Op V}
    (hB : SupportedOn A B) : SupportedOn A (NormedSpace.exp B) := by
  classical
  rcases hB with ⟨b, rfl⟩
  refine ⟨NormedSpace.exp b, ?_⟩
  let f : Op A →+* Op V := extendRingHom A
  have hf : Continuous f := continuous_extend A
  have h := (matrix_expSeries_hasSum b).map f hf
  have h' :
      HasSum (fun k : ℕ => (k.factorial⁻¹ : ℂ) • (f b) ^ k)
        (f (NormedSpace.exp b)) := by
    simpa only [Function.comp_def, map_inv_natCast_smul f ℂ ℂ, map_pow] using h
  exact (h'.unique (matrix_expSeries_hasSum (f b))).symm

/-- Exponentials of a one-sided family and its reflection belong to the cone. -/
private theorem reflCone_exp_pair (hL : Even L)
    {A : ι → Op (Site L)}
    (hA : ∀ α, SupportedOn (halfTorus ax n) (A α)) :
    (fun α γ => NormedSpace.exp (A α + timeReflection ax n (A γ))) ∈
      reflCone ax n ι := by
  classical
  have hcomm (α γ : ι) :
      Commute (A α) (timeReflection ax n (A γ)) :=
    commute_timeReflection hL (hA α) (hA γ)
  have heq :
      (fun α γ => NormedSpace.exp (A α + timeReflection ax n (A γ))) =
        (fun α γ =>
          NormedSpace.exp (A α) *
            timeReflection ax n (NormedSpace.exp (A γ))) := by
    funext α γ
    rw [Matrix.exp_add_of_commute _ _ (hcomm α γ), timeReflection_exp]
  rw [heq]
  exact reflCone_single (fun α => supportedOn_exp (hA α))

/-- The exponential of one-sided terms plus a member of the cone lies in the cone. -/
theorem reflCone_exp_oneSided (hL : Even L) [Finite ι]
    {A : ι → Op (Site L)}
    (hA : ∀ α, SupportedOn (halfTorus ax n) (A α))
    {Y : ι → ι → Op (Site L)} (hY : Y ∈ reflCone ax n ι) :
    (fun α γ =>
      NormedSpace.exp (A α + timeReflection ax n (A γ) + Y α γ)) ∈
        reflCone ax n ι := by
  classical
  have hterm (k : ℕ) :
      (fun α γ =>
        (NormedSpace.exp ((k : ℂ)⁻¹ • (A α + timeReflection ax n (A γ))) *
          NormedSpace.exp ((k : ℂ)⁻¹ • Y α γ)) ^ k) ∈
        reflCone ax n ι := by
    have hc : star ((k : ℂ)⁻¹) = (k : ℂ)⁻¹ := by simp
    have hp :=
      reflCone_exp_pair hL
        (A := fun α => (k : ℂ)⁻¹ • A α)
        (fun α => supportedOn_smul ((k : ℂ)⁻¹) (hA α))
    have hp' :
        (fun α γ =>
          NormedSpace.exp ((k : ℂ)⁻¹ • (A α + timeReflection ax n (A γ)))) ∈
          reflCone ax n ι := by
      simpa only [timeReflection_smul, hc, smul_add] using hp
    have hys :
        (fun α γ => (k : ℂ)⁻¹ • Y α γ) ∈ reflCone ax n ι := by
      simpa using
        (reflCone_smul hY (c := (k : ℝ)⁻¹) (by positivity))
    exact reflCone_pow hL (reflCone_mul hL hp' (reflCone_exp hL hys)) k
  have hlim :
      Tendsto
        (fun k : ℕ => fun α γ =>
          (NormedSpace.exp ((k : ℂ)⁻¹ • (A α + timeReflection ax n (A γ))) *
            NormedSpace.exp ((k : ℂ)⁻¹ • Y α γ)) ^ k)
        atTop
        (nhds (fun α γ =>
          NormedSpace.exp (A α + timeReflection ax n (A γ) + Y α γ))) := by
    apply tendsto_pi_nhds.mpr
    intro α
    apply tendsto_pi_nhds.mpr
    intro γ
    exact tendsto_trotter (A α + timeReflection ax n (A γ)) (Y α γ)
  exact
    (isClosed_reflCone (ax := ax) (n := n) (ι := ι)).mem_of_tendsto
      hlim (Filter.Eventually.of_forall hterm)

/-- Trace commutes with finite sums of operators. -/
private theorem trace_finset_sum {V : Type*} [Fintype V] [DecidableEq V]
    {κ : Type*} (s : Finset κ) (F : κ → Op V) :
    (∑ k ∈ s, F k).trace = ∑ k ∈ s, (F k).trace := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [Matrix.trace, Matrix.diag]
  | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      change
        (∑ x, (F k x x + (∑ j ∈ s, F j) x x)) =
          (∑ x, F k x x) + ∑ j ∈ s, (F j).trace
      rw [Finset.sum_add_distrib]
      exact congrArg (fun z : ℂ => (F k).trace + z) ih

/-- The traces of a member of the cone form a positive semidefinite matrix. -/
theorem reflCone_trace_posSemidef (hL : Even L) [Fintype ι]
    {Y : ι → ι → Op (Site L)} (hY : Y ∈ reflCone ax n ι) :
    (Matrix.of fun α γ => (Y α γ).trace).PosSemidef := by
  classical
  let S : Set (ι → ι → Op (Site L)) :=
    {W | ∃ (m : ℕ) (M : Fin m → ι → Op (Site L)),
      (∀ k α, SupportedOn (halfTorus ax n) (M k α)) ∧
        W = fun α γ => ∑ k, M k α * timeReflection ax n (M k γ)}
  change Y ∈ closure S at hY
  have hcont :
      Continuous (fun W : ι → ι → Op (Site L) =>
        Matrix.of fun α γ => (W α γ).trace) := by
    apply continuous_pi
    intro α
    apply continuous_pi
    intro γ
    change Continuous (fun W : ι → ι → Op (Site L) =>
      ∑ x : Conf (Site L), W α γ x x)
    fun_prop
  refine (closure_minimal
    (t := {W : ι → ι → Op (Site L) |
      (Matrix.of fun α γ => (W α γ).trace).PosSemidef}) ?_ ?_) hY
  · rintro W ⟨m, M, hM, rfl⟩
    change ∀ k α, ∃ b : Op (halfTorus ax n),
      M k α = extend (halfTorus ax n) b at hM
    choose b hb using hM
    let T : Matrix ι (Fin m) ℂ := fun α k => (b k α).trace
    have heq :
        (Matrix.of fun α γ =>
          (∑ k, M k α * timeReflection ax n (M k γ)).trace) = T * Tᴴ := by
      ext α γ
      change
        (∑ k, M k α * timeReflection ax n (M k γ)).trace =
          ∑ k, (b k α).trace * star (b k γ).trace
      rw [trace_finset_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hb k α, hb k γ]
      exact trace_mul_timeReflection hL (b k α) (b k γ)
    change
      (Matrix.of fun α γ =>
        (∑ k, M k α * timeReflection ax n (M k γ)).trace).PosSemidef
    rw [heq]
    exact Matrix.posSemidef_self_mul_conjTranspose T
  · exact Matrix.posSemidef_is_closed.preimage hcont

end J1J2NeelLRO
