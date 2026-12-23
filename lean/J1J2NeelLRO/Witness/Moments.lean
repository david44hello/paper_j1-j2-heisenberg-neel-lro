-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Witness.Null
public import J1J2NeelLRO.Main.T2Moments
import all J1J2NeelLRO.Witness.Null

/-!
# The coefficients of the moments are expectations of local operators
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {g : ℝ}

/-- Iterated commutators agree with shifted powers on the ground projection. -/
private theorem moments_iterate_commutator_mul_groundProj
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H X : Matrix ι ι ℂ} (hH : H.IsHermitian) (p : ℕ) :
    ((fun Y => H * Y - Y * H)^[p] X) * groundProj H =
      (H - (groundEnergy H : ℂ) • 1) ^ p * X * groundProj H := by
  classical
  have hstep (Y : Matrix ι ι ℂ) :
      (H * Y - Y * H) * groundProj H =
        (H - (groundEnergy H : ℂ) • 1) * (Y * groundProj H) := by
    simp only [sub_mul, mul_assoc, mul_groundProj hH,
      Matrix.mul_smul, Matrix.smul_mul, one_mul]
  induction p with
  | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
  | succ p ih =>
      rw [Function.iterate_succ_apply', hstep, ih, pow_succ']
      simp only [mul_assoc]

/-- A ground projection can be inserted on both sides of a traced correlation. -/
private theorem moments_trace_pair
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (A B : Matrix ι ι ℂ) :
    (groundProj H * (Aᴴ * B)).trace =
      ((A * groundProj H)ᴴ * (B * groundProj H)).trace := by
  have hP : (groundProj H)ᴴ = groundProj H := groundProj_isHermitian hH
  calc
    (groundProj H * (Aᴴ * B)).trace =
        ((groundProj H * groundProj H) * (Aᴴ * B)).trace := by
      rw [groundProj_mul_self hH]
    _ = (groundProj H * (groundProj H * (Aᴴ * B))).trace := by
      rw [mul_assoc]
    _ = ((groundProj H * (Aᴴ * B)) * groundProj H).trace :=
      Matrix.trace_mul_comm _ _
    _ = ((A * groundProj H)ᴴ * (B * groundProj H)).trace := by
      rw [Matrix.conjTranspose_mul, hP]
      simp only [mul_assoc]

/-- The ground expectation is complex linear in the operator. -/
private theorem moments_groundMean_smul
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H A : Matrix ι ι ℂ) (z : ℂ) :
    groundMean H (z • A) = z * groundMean H A := by
  simp only [groundMean, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, mul_div_assoc]

/-- The ground expectation distributes over finite sums. -/
private theorem moments_groundMean_sum
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (s : Finset κ) (A : κ → Matrix ι ι ℂ) :
    groundMean H (∑ k ∈ s, A k) = ∑ k ∈ s, groundMean H (A k) := by
  classical
  simp only [groundMean, Finset.mul_sum, Matrix.trace_sum, Finset.sum_div]

/-- Scalars in a two-point correlation combine with conjugation on the left. -/
private theorem moments_smul_pair
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A M B : Matrix ι ι ℂ) (z w : ℂ) :
    (z • A)ᴴ * M * (w • B) =
      (star z * w) • (Aᴴ * M * B) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- A correlation of finite linear combinations is a double sum of correlations. -/
private theorem moments_groundMean_fourier_sum
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H M : Matrix ι ι ℂ) (c : κ → ℂ) (X : κ → Matrix ι ι ℂ) :
    groundMean H
        ((∑ i, c i • X i)ᴴ * M * (∑ j, c j • X j)) =
      ∑ i, ∑ j, (star (c i) * c j) *
        groundMean H ((X i)ᴴ * M * X j) := by
  classical
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.sum_mul,
    moments_groundMean_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum, moments_groundMean_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [moments_smul_pair, moments_groundMean_smul]

/-- Powers of the shifted Hamiltonian combine between two commutator iterates. -/
private theorem moments_groundMean_iterates
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (X Y : Matrix ι ι ℂ) (p q : ℕ) :
    groundMean H
        (((fun Z => H * Z - Z * H)^[p] X)ᴴ *
          ((fun Z => H * Z - Z * H)^[q] Y)) =
      groundMean H
        (Xᴴ * (H - (groundEnergy H : ℂ) • 1) ^ (p + q) * Y) := by
  classical
  let P := groundProj H
  let K := H - (groundEnergy H : ℂ) • 1
  let C := fun Z : Matrix ι ι ℂ => H * Z - Z * H
  have hP : Pᴴ = P := groundProj_isHermitian hH
  have hH' : Hᴴ = H := hH
  have hK : Kᴴ = K := by
    simp [K, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hH']
  change
    (P * ((C^[p] X)ᴴ * (C^[q] Y))).trace / P.trace =
      (P * (Xᴴ * K ^ (p + q) * Y)).trace / P.trace
  apply congrArg (fun z : ℂ => z / P.trace)
  calc
    (P * ((C^[p] X)ᴴ * (C^[q] Y))).trace =
        (((C^[p] X) * P)ᴴ * ((C^[q] Y) * P)).trace :=
      moments_trace_pair hH _ _
    _ = ((X * P)ᴴ * ((K ^ (p + q) * Y) * P)).trace := by
      rw [moments_iterate_commutator_mul_groundProj (X := X) hH p,
        moments_iterate_commutator_mul_groundProj (X := Y) hH q, pow_add]
      change
        ((K ^ p * X * P)ᴴ * (K ^ q * Y * P)).trace =
          ((X * P)ᴴ * ((K ^ p * K ^ q * Y) * P)).trace
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_pow,
        hP, hK, mul_assoc]
    _ = (P * (Xᴴ * K ^ (p + q) * Y)).trace := by
      rw [← moments_trace_pair hH X (K ^ (p + q) * Y)]
      simp only [P, mul_assoc]

/-- Unitary symmetries preserve correlations with a shifted Hamiltonian power. -/
private theorem moments_groundMean_shifted_correlation_conj
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H U : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1)
    (hUH : U * H = H * U) (X Y : Matrix ι ι ℂ) (p : ℕ) :
    groundMean H
        ((U * X * Uᴴ) *
          (H - (groundEnergy H : ℂ) • 1) ^ p *
          (U * Y * Uᴴ)) =
      groundMean H
        (X * (H - (groundEnergy H : ℂ) • 1) ^ p * Y) := by
  let K := H - (groundEnergy H : ℂ) • 1
  have hUK : U * K = K * U := by
    dsimp [K]
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, one_mul, hUH]
  have hUKp (k : ℕ) : U * K ^ k = K ^ k * U := by
    induction k with
    | zero =>
        simp
    | succ k ih =>
        calc
          U * K ^ (k + 1) = (U * K ^ k) * K := by
            rw [pow_succ, mul_assoc]
          _ = (K ^ k * U) * K := by rw [ih]
          _ = (K ^ k * K) * U := by
            rw [mul_assoc, hUK, ← mul_assoc]
          _ = K ^ (k + 1) * U := by rw [pow_succ]
  have hconj : Uᴴ * K ^ p * U = K ^ p := by
    rw [mul_assoc, ← hUKp p, ← mul_assoc, hU', one_mul]
  have hid :
      (U * X * Uᴴ) * K ^ p * (U * Y * Uᴴ) =
        U * (X * K ^ p * Y) * Uᴴ := by
    calc
      _ = U * X * (Uᴴ * K ^ p * U) * Y * Uᴴ := by
        simp only [mul_assoc]
      _ = _ := by
        rw [hconj]
        simp only [mul_assoc]
  change groundMean H ((U * X * Uᴴ) * K ^ p * (U * Y * Uᴴ)) =
    groundMean H (X * K ^ p * Y)
  rw [hid]
  exact groundMean_conj hU hUH hH _

/-- A conserved operator has no positive spectral moments. -/
private theorem moments_spectralIntegral_pow_eq_zero_of_commute
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H A : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hcomm : H * A = A * H) {n : ℕ} (hn : n ≠ 0) :
    spectralIntegral H A (fun ω => ω ^ n) = 0 := by
  classical
  let C := fun Z : Matrix ι ι ℂ => H * Z - Z * H
  have hiter (k : ℕ) : C^[k + 1] A = 0 := by
    induction k with
    | zero =>
        change H * A - A * H = 0
        exact sub_eq_zero.mpr hcomm
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        simp [C]
  have hAn : C^[n] A = 0 := by
    cases n with
    | zero => exact (hn rfl).elim
    | succ k => exact hiter k
  have heq := moments_groundMean_iterates hH A A 0 n
  simp only [Function.iterate_zero, id_eq, zero_add] at heq
  rw [spectralIntegral_pow hH A hn, ← heq]
  change (groundMean H (Aᴴ * (C^[n] A))).re = 0
  rw [hAn]
  simp [groundMean]

/-- Each component of the total spin is Hermitian. -/
private theorem moments_totalSpin_isHermitian
    {V : Type*} [Fintype V] [DecidableEq V] (a : Fin 3) :
    (totalSpin a : Op V).IsHermitian := by
  classical
  change (∑ i : V, spin a i)ᴴ = ∑ i : V, spin a i
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact spin_isHermitian a i

/-- The total spin rotates a local spin by the same commutator as at one site. -/
private theorem moments_totalSpin_spin_commutator
    {V : Type*} [Fintype V] [DecidableEq V] (i : V) :
    totalSpin 0 * spin 1 i - spin 1 i * totalSpin 0 =
      I • spin 2 i := by
  classical
  have h01 : spin 0 i * spin 1 i = (I / 2) • spin 2 i :=
    spin_mul_cyclic 0 i
  have h10 : spin 1 i * spin 0 i = -(spin 0 i * spin 1 i) :=
    spin_anticommute (a := (1 : Fin 3)) (b := 0) (by decide) i
  calc
    totalSpin 0 * spin 1 i - spin 1 i * totalSpin 0 =
        ∑ j : V, (spin 0 j * spin 1 i - spin 1 i * spin 0 j) := by
      simp only [totalSpin, Finset.sum_mul, Finset.mul_sum,
        Finset.sum_sub_distrib]
    _ = spin 0 i * spin 1 i - spin 1 i * spin 0 i := by
      apply Finset.sum_eq_single i
      · intro j hj hji
        exact sub_eq_zero.mpr (spin_commute hji 0 1)
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    _ = I • spin 2 i := by
      rw [h10, h01, sub_neg_eq_add, ← add_smul]
      congr 1
      ring

/-- The singlet property annihilates every column of the ground projection. -/
private theorem moments_totalSpin_mul_groundProj_eq_zero
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (a : Fin 3) :
    (totalSpin a : Op (Site L)) * groundProj (hamiltonian L g) = 0 := by
  classical
  have hsinglet :=
    (theorem_1_1_unique_ground_state_proof hL h4 hg hg').2.1
  have hcol (y : Conf (Site L)) :
      (fun x => groundProj (hamiltonian L g) x y) ∈
        groundSpace (hamiltonian L g) := by
    change hamiltonian L g *ᵥ
        (fun x => groundProj (hamiltonian L g) x y) =
      (groundEnergy (hamiltonian L g) : ℂ) •
        (fun x => groundProj (hamiltonian L g) x y)
    exact congrArg (fun M : Op (Site L) => fun x => M x y)
      (mul_groundProj (hamiltonian_isHermitian g))
  ext x y
  exact congrFun (hsinglet _ (hcol y) a) x

/-- A local spin has no matrix elements between singlet ground states. -/
private theorem moments_groundProj_spin_two_groundProj
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (i : Site L) :
    groundProj (hamiltonian L g) * spin 2 i *
      groundProj (hamiltonian L g) = 0 := by
  classical
  let P := groundProj (hamiltonian L g)
  let T : Op (Site L) := totalSpin 0
  have hP : Pᴴ = P :=
    groundProj_isHermitian (hamiltonian_isHermitian g)
  have hT : Tᴴ = T := moments_totalSpin_isHermitian 0
  have hTP : T * P = 0 :=
    moments_totalSpin_mul_groundProj_eq_zero hL h4 hg hg' 0
  have hPT : P * T = 0 := by
    have h := congrArg (fun M : Op (Site L) => Mᴴ) hTP
    simpa only [Matrix.conjTranspose_mul, hP, hT,
      Matrix.conjTranspose_zero] using h
  have hcomm : T * spin 1 i - spin 1 i * T = I • spin 2 i :=
    moments_totalSpin_spin_commutator i
  have hz : I • (P * spin 2 i * P) = 0 := by
    calc
      I • (P * spin 2 i * P) = P * (I • spin 2 i) * P := by
        simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = P * (T * spin 1 i - spin 1 i * T) * P := by
        rw [hcomm]
      _ = (P * T) * spin 1 i * P - (P * spin 1 i) * (T * P) := by
        simp only [mul_sub, sub_mul, mul_assoc]
      _ = 0 := by
        simp only [hPT, hTP, zero_mul, mul_zero, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left Complex.I_ne_zero

/-- Every Fourier mode has vanishing compression to the singlet ground space. -/
private theorem moments_groundProj_fourierMode_groundProj
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (q : Site L) :
    groundProj (hamiltonian L g) * fourierMode q *
      groundProj (hamiltonian L g) = 0 := by
  classical
  unfold fourierMode
  simp only [Matrix.mul_smul, Matrix.smul_mul,
    Finset.mul_sum, Finset.sum_mul]
  simp_rw [moments_groundProj_spin_two_groundProj hL h4 hg hg']
  simp

/-- Vanishing compression removes the ground contribution to the spectral mass. -/
private theorem moments_groundMean_ground_part_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H A : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hA : groundProj H * A * groundProj H = 0) :
    groundMean H (Aᴴ * groundProj H * A) = 0 := by
  have hP : (groundProj H)ᴴ = groundProj H :=
    groundProj_isHermitian hH
  have hA' : groundProj H * Aᴴ * groundProj H = 0 := by
    have h := congrArg (fun M : Matrix ι ι ℂ => Mᴴ) hA
    simpa only [Matrix.conjTranspose_mul, hP,
      Matrix.conjTranspose_zero, mul_assoc] using h
  have hz : groundProj H * (Aᴴ * groundProj H * A) = 0 := by
    calc
      groundProj H * (Aᴴ * groundProj H * A) =
          (groundProj H * Aᴴ * groundProj H) * A := by
        simp only [mul_assoc]
      _ = 0 := by rw [hA', zero_mul]
  simp [groundMean, hz]

/-- All moments, including order zero, are shifted-Hamiltonian correlations. -/
private theorem moments_moment_eq_groundMean
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (n : ℕ) (q : Site L) :
    moment g n q =
      (groundMean (hamiltonian L g)
        ((fourierMode q)ᴴ *
          (hamiltonian L g -
            (groundEnergy (hamiltonian L g) : ℂ) • 1) ^ n *
          fourierMode q)).re := by
  have hH := hamiltonian_isHermitian (L := L) g
  cases n with
  | zero =>
      have hground :
          groundMean (hamiltonian L g)
            ((fourierMode q)ᴴ * groundProj (hamiltonian L g) *
              fourierMode q) = 0 :=
        moments_groundMean_ground_part_eq_zero hH
          (moments_groundProj_fourierMode_groundProj hL h4 hg hg' q)
      simp only [moment, pow_zero, mul_one]
      rw [spectralIntegral_one hH, hground, sub_zero]
  | succ n =>
      exact spectralIntegral_pow hH (fourierMode q) (Nat.succ_ne_zero n)

/-- The two-point correlation with a shifted Hamiltonian power. -/
private noncomputable def moments_spinCorrelation
    (g : ℝ) (n : ℕ) (i j : Site L) : ℂ :=
  groundMean (hamiltonian L g)
    (spin 2 i *
      (hamiltonian L g -
        (groundEnergy (hamiltonian L g) : ℂ) • 1) ^ n *
      spin 2 j)

/-- A site permutation preserving the Hamiltonian preserves the two-point correlation. -/
private theorem moments_spinCorrelation_perm
    (g : ℝ) (n : ℕ) (π : Equiv.Perm (Site L))
    (hπ : permOp π * hamiltonian L g =
      hamiltonian L g * permOp π)
    (i j : Site L) :
    moments_spinCorrelation g n (π i) (π j) =
      moments_spinCorrelation g n i j := by
  unfold moments_spinCorrelation
  rw [← permOp_spin π 2 i, ← permOp_spin π 2 j]
  exact moments_groundMean_shifted_correlation_conj
    (hamiltonian_isHermitian g)
    (permOp_unitary π).1 (permOp_unitary π).2 hπ
    (spin 2 i) (spin 2 j) n

/-- The shifted two-point correlation is translation invariant. -/
private theorem moments_spinCorrelation_translation
    (g : ℝ) (n : ℕ) (i j t : Site L) :
    moments_spinCorrelation g n (i + t) (j + t) =
      moments_spinCorrelation g n i j := by
  exact moments_spinCorrelation_perm g n (Equiv.addRight t)
    (hamiltonian_translation g t) i j

/-- The shifted two-point correlation is invariant under a coordinate reflection. -/
private theorem moments_spinCorrelation_reflection
    (g : ℝ) (n : ℕ) (i j : Site L) :
    moments_spinCorrelation g n (-i.1, i.2) (-j.1, j.2) =
      moments_spinCorrelation g n i j := by
  exact moments_spinCorrelation_perm g n
    ((Equiv.neg (ZMod L)).prodCongr (Equiv.refl (ZMod L)))
    (hamiltonian_reflection g) i j

/-- The shifted two-point correlation is invariant under exchanging the coordinates. -/
private theorem moments_spinCorrelation_swap
    (g : ℝ) (n : ℕ) (i j : Site L) :
    moments_spinCorrelation g n (i.2, i.1) (j.2, j.1) =
      moments_spinCorrelation g n i j := by
  exact moments_spinCorrelation_perm g n
    (Equiv.prodComm (ZMod L) (ZMod L))
    (hamiltonian_swap g) i j

/-- Expanding the Fourier modes gives a scalar double sum of two-point correlations. -/
private theorem moments_fourier_expansion (g : ℝ) (n : ℕ) (q : Site L) :
    groundMean (hamiltonian L g)
        ((fourierMode q)ᴴ *
          (hamiltonian L g -
            (groundEnergy (hamiltonian L g) : ℂ) • 1) ^ n *
          fourierMode q) =
      (1 / L : ℂ) ^ 2 *
        ∑ i : Site L, ∑ j : Site L,
          (star (planeWave q i * (stag i : ℂ)) *
            (planeWave q j * (stag j : ℂ))) *
          moments_spinCorrelation g n i j := by
  classical
  unfold fourierMode
  rw [moments_smul_pair, moments_groundMean_smul,
    moments_groundMean_fourier_sum]
  have ha : star (1 / L : ℂ) = (1 / L : ℂ) := by simp
  rw [ha, ← pow_two]
  have hspin (i : Site L) : (spin 2 i)ᴴ = spin 2 i :=
    spin_isHermitian 2 i
  simp only [hspin, moments_spinCorrelation]

/-- Coordinate symmetries identify the four reflected displacements. -/
private theorem moments_reflected_kernel_average
    (F : Site L → Site L → ℂ)
    (hreflection : ∀ i j,
      F (-i.1, i.2) (-j.1, j.2) = F i j)
    (hswap : ∀ i j, F (i.2, i.1) (j.2, j.1) = F i j)
    (x y : ZMod L) :
    (F (x, y) 0).re + (F (-x, y) 0).re +
        (F (x, -y) 0).re + (F (-x, -y) 0).re =
      4 * (F (x, y) 0).re := by
  have hzero :
      ((0 : ZMod L), (0 : ZMod L)) = (0 : Site L) := by
    ext <;> simp
  have hx (a b : ZMod L) :
      F (-a, b) 0 = F (a, b) 0 := by
    simpa [hzero] using hreflection (a, b) (0 : Site L)
  have hy (a b : ZMod L) :
      F (a, -b) 0 = F (a, b) 0 := by
    calc
      F (a, -b) 0 = F (-b, a) 0 := by
        simpa [hzero] using (hswap (a, -b) (0 : Site L)).symm
      _ = F (b, a) 0 := hx b a
      _ = F (a, b) 0 := by
        simpa [hzero] using hswap (a, b) (0 : Site L)
  have hxy : F (-x, -y) 0 = F (x, y) 0 :=
    (hx x (-y)).trans (hy x y)
  rw [hx x y, hy x y, hxy]
  ring

/-- The standard character can be evaluated using a minimal absolute representative. -/
private theorem moments_stdAddChar_mul_exp (q x : ZMod L) :
    ZMod.stdAddChar (q * x) =
      Complex.exp
        (2 * (Real.pi : ℂ) * I * (q.valMinAbs : ℂ) *
          (x.val : ℂ) / (L : ℂ)) := by
  have hcast :
      ((q.valMinAbs * (x.val : ℤ) : ℤ) : ZMod L) = q * x := by
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.coe_valMinAbs,
      ZMod.natCast_zmod_val]
  calc
    ZMod.stdAddChar (q * x) =
        ZMod.stdAddChar
          ((q.valMinAbs * (x.val : ℤ) : ℤ) : ZMod L) :=
      congrArg (fun z : ZMod L => ZMod.stdAddChar z) hcast.symm
    _ = Complex.exp
        (2 * (Real.pi : ℂ) * I * (q.valMinAbs : ℂ) *
          (x.val : ℂ) / (L : ℂ)) := by
      rw [ZMod.stdAddChar_coe]
      congr 1
      push_cast <;> ring

/-- The product character on the two coordinates of the torus. -/
private noncomputable def moments_siteChar (q r : Site L) : ℂ :=
  ZMod.stdAddChar (q.1 * r.1) * ZMod.stdAddChar (q.2 * r.2)

/-- The plane wave is the product of the standard characters in each coordinate. -/
private theorem moments_planeWave_eq_siteChar (q i : Site L) :
    planeWave q i = moments_siteChar q i := by
  unfold moments_siteChar
  rw [moments_stdAddChar_mul_exp, moments_stdAddChar_mul_exp,
    ← Complex.exp_add]
  unfold planeWave angle
  congr 1
  push_cast <;> ring

/-- Product characters turn addition of displacements into multiplication. -/
private theorem moments_siteChar_add (q r s : Site L) :
    moments_siteChar q (r + s) =
      moments_siteChar q r * moments_siteChar q s := by
  change
    ZMod.stdAddChar (q.1 * (r.1 + s.1)) *
        ZMod.stdAddChar (q.2 * (r.2 + s.2)) =
      (ZMod.stdAddChar (q.1 * r.1) *
        ZMod.stdAddChar (q.2 * r.2)) *
      (ZMod.stdAddChar (q.1 * s.1) *
        ZMod.stdAddChar (q.2 * s.2))
  rw [mul_add, mul_add, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul]
  ring

/-- Reduction modulo an even period preserves a parity sign. -/
private theorem moments_neg_one_pow_mod (hL : Even L) (m : ℕ) :
    (-1 : ℝ) ^ (m % L) = (-1 : ℝ) ^ m := by
  have hpow : (-1 : ℝ) ^ L = 1 := hL.neg_one_pow
  have h := congrArg (fun k : ℕ => (-1 : ℝ) ^ k) (Nat.mod_add_div m L)
  simpa only [pow_add, pow_mul, hpow, one_pow, mul_one] using h

/-- The staggered sign is a character when the side length is even. -/
private theorem moments_stag_add (hL : Even L) (i j : Site L) :
    stag (i + j) = stag i * stag j := by
  change
    (-1 : ℝ) ^ ((i.1 + j.1).val + (i.2 + j.2).val) =
      (-1 : ℝ) ^ (i.1.val + i.2.val) *
        (-1 : ℝ) ^ (j.1.val + j.2.val)
  simp only [pow_add, ZMod.val_add, moments_neg_one_pow_mod hL]
  ring

/-- The square of a staggered sign is one. -/
private theorem moments_stag_square (i : Site L) :
    stag i * stag i = 1 := by
  unfold stag
  rw [← mul_pow]
  norm_num

/-- Negation preserves the staggered sign on an even torus. -/
private theorem moments_stag_neg (hL : Even L) (i : Site L) :
    stag (-i) = stag i := by
  have hi : stag i ≠ 0 := by
    unfold stag
    exact pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ hi
  rw [← moments_stag_add hL, add_neg_cancel, moments_stag_square]
  simp [stag]

/-- Negating a coordinate representative preserves its parity sign. -/
private theorem moments_neg_one_pow_val_neg (hL : Even L) (x : ZMod L) :
    (-1 : ℝ) ^ (-x).val = (-1 : ℝ) ^ x.val := by
  simpa [stag] using moments_stag_neg hL (x, 0)

/-- A product character has unit modulus. -/
private theorem moments_siteChar_star_mul (q r : Site L) :
    star (moments_siteChar q r) * moments_siteChar q r = 1 := by
  simp only [← moments_planeWave_eq_siteChar]
  change (starRingEnd ℂ) (planeWave q r) * planeWave q r = 1
  unfold planeWave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  calc
    _ = Complex.exp 0 := by
      congr 1
      simp [-ZMod.natCast_val, Complex.conj_natCast]
    _ = 1 := Complex.exp_zero

/-- Conjugating a product character negates its displacement. -/
private theorem moments_siteChar_star (q r : Site L) :
    star (moments_siteChar q r) = moments_siteChar q (-r) := by
  have hprod :
      moments_siteChar q r * moments_siteChar q (-r) = 1 := by
    rw [← moments_siteChar_add, add_neg_cancel]
    simp [moments_siteChar, AddChar.map_zero_eq_one]
  calc
    star (moments_siteChar q r) =
        star (moments_siteChar q r) *
          (moments_siteChar q r * moments_siteChar q (-r)) := by
      rw [hprod, mul_one]
    _ = moments_siteChar q (-r) := by
      rw [← mul_assoc, moments_siteChar_star_mul, one_mul]

/-- Translation invariance reduces a staggered double sum to a displacement sum. -/
private theorem moments_weighted_translation_sum
    (hL : Even L)
    (F : Site L → Site L → ℂ)
    (htranslation : ∀ i j t, F (i + t) (j + t) = F i j)
    (q : Site L) :
    (1 / L : ℂ) ^ 2 *
        ∑ i : Site L, ∑ j : Site L,
          (star (moments_siteChar q i * (stag i : ℂ)) *
            (moments_siteChar q j * (stag j : ℂ))) * F i j =
      ∑ r : Site L,
        moments_siteChar q (-r) * ((stag r : ℂ) * F r 0) := by
  classical
  have hreal (a : ℝ) : star (a : ℂ) = (a : ℂ) := by
    exact Complex.conj_ofReal a
  have hterm (r j : Site L) :
      (star (moments_siteChar q (r + j) * (stag (r + j) : ℂ)) *
          (moments_siteChar q j * (stag j : ℂ))) * F (r + j) j =
        moments_siteChar q (-r) * ((stag r : ℂ) * F r 0) := by
    have hF : F (r + j) j = F r 0 := by
      simpa only [zero_add] using htranslation r 0 j
    have hs : (stag j : ℂ) * (stag j : ℂ) = 1 := by
      exact_mod_cast moments_stag_square j
    rw [hF, moments_siteChar_add, moments_stag_add hL]
    simp only [Complex.ofReal_mul, star_mul, hreal]
    calc
      _ = (star (moments_siteChar q j) * moments_siteChar q j) *
          ((stag j : ℂ) * (stag j : ℂ)) *
          (star (moments_siteChar q r) * ((stag r : ℂ) * F r 0)) := by
        ring
      _ = _ := by
        rw [moments_siteChar_star_mul, hs, moments_siteChar_star,
          one_mul, one_mul]
  have hsum :
      (∑ i : Site L, ∑ j : Site L,
          (star (moments_siteChar q i * (stag i : ℂ)) *
            (moments_siteChar q j * (stag j : ℂ))) * F i j) =
        (L : ℂ) ^ 2 *
          ∑ r : Site L,
            moments_siteChar q (-r) * ((stag r : ℂ) * F r 0) := by
    calc
      _ = ∑ j : Site L, ∑ i : Site L,
          (star (moments_siteChar q i * (stag i : ℂ)) *
            (moments_siteChar q j * (stag j : ℂ))) * F i j :=
        Finset.sum_comm
      _ = ∑ j : Site L, ∑ r : Site L,
          (star (moments_siteChar q (r + j) * (stag (r + j) : ℂ)) *
            (moments_siteChar q j * (stag j : ℂ))) * F (r + j) j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact (Equiv.sum_comp (Equiv.addRight j)
          (fun i : Site L =>
            (star (moments_siteChar q i * (stag i : ℂ)) *
              (moments_siteChar q j * (stag j : ℂ))) * F i j)).symm
      _ = _ := by
        simp_rw [hterm]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          ZMod.card, nsmul_eq_mul, Nat.cast_mul, pow_two]
  have hLc : (L : ℂ) ≠ 0 := by
    exact_mod_cast (NeZero.ne L)
  have hscale : (1 / (L : ℂ)) ^ 2 * (L : ℂ) ^ 2 = 1 := by
    rw [← mul_pow]
    simp [hLc]
  rw [hsum, ← mul_assoc, hscale, one_mul]

/-- Cosine inversion averages the four signed values of a function. -/
private theorem moments_cosine_character_inversion
    (l : ℕ × ℕ) (f : Site L → ℂ) :
    zoneMean (L := L) Set.univ (fun q =>
      Real.cos (l.1 * (angle q).1) *
        Real.cos (l.2 * (angle q).2) *
        (∑ r : Site L, moments_siteChar q (-r) * f r).re) =
      ((f ((l.1 : ZMod L), (l.2 : ZMod L))).re +
        (f (-(l.1 : ZMod L), (l.2 : ZMod L))).re +
        (f ((l.1 : ZMod L), -(l.2 : ZMod L))).re +
        (f (-(l.1 : ZMod L), -(l.2 : ZMod L))).re) / 4 := by
  classical
  have hS : ∀ q : Site L, ∑ r : Site L, moments_siteChar q (-r) * f r = ∑ d : Site L, planeWave q d * f (-d) := by
    intro q
    rw [← Equiv.sum_comp (Equiv.neg (Site L)) (fun d => planeWave q d * f (-d))]
    exact Finset.sum_congr rfl fun r _ => by simp only [Equiv.neg_apply, neg_neg, moments_planeWave_eq_siteChar]
  have hmean : ∀ s : Site L, (1 / (L : ℂ) ^ 2) * ∑ q : Site L, planeWave q s * ∑ d : Site L, planeWave q d * f (-d) = f s := by
    intro s
    have h := Moments.mean_planeWave_mul (fun d => f (-d)) s
    rwa [neg_neg] at h
  have hcomplex : (1 / (L : ℂ) ^ 2) * ∑ q : Site L, ((Real.cos (l.1 * (angle q).1) * Real.cos (l.2 * (angle q).2) : ℝ) : ℂ) *
      ∑ r : Site L, moments_siteChar q (-r) * f r =
        (1 / 4) * (f ((l.1 : ZMod L), (l.2 : ZMod L)) + f ((l.1 : ZMod L), -(l.2 : ZMod L)) + f (-(l.1 : ZMod L), (l.2 : ZMod L)) +
          f (-(l.1 : ZMod L), -(l.2 : ZMod L))) := by
    have hq : ∀ q : Site L, ((Real.cos (l.1 * (angle q).1) * Real.cos (l.2 * (angle q).2) : ℝ) : ℂ) * ∑ r : Site L, moments_siteChar q (-r) * f r =
        (1 / 4) * (planeWave q ((l.1 : ZMod L), (l.2 : ZMod L)) * (∑ d : Site L, planeWave q d * f (-d)) +
          planeWave q ((l.1 : ZMod L), -(l.2 : ZMod L)) * (∑ d : Site L, planeWave q d * f (-d)) +
          planeWave q (-(l.1 : ZMod L), (l.2 : ZMod L)) * (∑ d : Site L, planeWave q d * f (-d)) +
          planeWave q (-(l.1 : ZMod L), -(l.2 : ZMod L)) * (∑ d : Site L, planeWave q d * f (-d))) := by
      intro q
      rw [Moments.cos_mul_cos_eq_planeWave, hS]
      ring
    simp only [hq]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← hmean ((l.1 : ZMod L), (l.2 : ZMod L)),
      ← hmean ((l.1 : ZMod L), -(l.2 : ZMod L)), ← hmean (-(l.1 : ZMod L), (l.2 : ZMod L)), ← hmean (-(l.1 : ZMod L), -(l.2 : ZMod L))]
    ring
  have hre := congrArg Complex.re hcomplex
  have hL2 : (1 / (L : ℂ) ^ 2) = ((1 / (L : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hL2, Complex.re_ofReal_mul, Complex.re_sum, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul] at hre
  simp only [Complex.re_ofReal_mul, Complex.add_re] at hre
  simp only [zoneMean, Set.mem_univ, if_true]
  rw [hre]
  ring

/-- Cosine Fourier inversion averages the four signed displacements. -/
private theorem moments_scalar_fourier_displacements
    (hL : Even L) (l : ℕ × ℕ)
    (F : Site L → Site L → ℂ)
    (htranslation : ∀ i j t, F (i + t) (j + t) = F i j) :
    zoneMean (L := L) Set.univ (fun q =>
      Real.cos (l.1 * (angle q).1) *
        Real.cos (l.2 * (angle q).2) *
        ((1 / L : ℂ) ^ 2 *
          ∑ i : Site L, ∑ j : Site L,
            (star (planeWave q i * (stag i : ℂ)) *
              (planeWave q j * (stag j : ℂ))) * F i j).re) =
      ((-1 : ℝ) ^ (l.1 + l.2) / 4) *
        ((F ((l.1 : ZMod L), (l.2 : ZMod L)) 0).re +
          (F (-(l.1 : ZMod L), (l.2 : ZMod L)) 0).re +
          (F ((l.1 : ZMod L), -(l.2 : ZMod L)) 0).re +
          (F (-(l.1 : ZMod L), -(l.2 : ZMod L)) 0).re) := by
  simp_rw [moments_planeWave_eq_siteChar,
    moments_weighted_translation_sum hL F htranslation]
  rw [moments_cosine_character_inversion]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, stag, pow_add,
    moments_neg_one_pow_val_neg hL, ZMod.val_natCast,
    moments_neg_one_pow_mod hL]
  ring

/-- Cosine Fourier inversion selects the displacement of a lattice-invariant kernel. -/
private theorem moments_scalar_fourier_orthogonality
    (hL : Even L) (l : ℕ × ℕ)
    (F : Site L → Site L → ℂ)
    (htranslation : ∀ i j t, F (i + t) (j + t) = F i j)
    (hreflection : ∀ i j,
      F (-i.1, i.2) (-j.1, j.2) = F i j)
    (hswap : ∀ i j, F (i.2, i.1) (j.2, j.1) = F i j) :
    zoneMean (L := L) Set.univ (fun q =>
      Real.cos (l.1 * (angle q).1) *
        Real.cos (l.2 * (angle q).2) *
        ((1 / L : ℂ) ^ 2 *
          ∑ i : Site L, ∑ j : Site L,
            (star (planeWave q i * (stag i : ℂ)) *
              (planeWave q j * (stag j : ℂ))) * F i j).re) =
      (-1) ^ (l.1 + l.2) *
        (F ((l.1 : ZMod L), (l.2 : ZMod L)) 0).re := by
  rw [moments_scalar_fourier_displacements hL l F htranslation,
    moments_reflected_kernel_average F hreflection hswap]
  ring

/-- The local mean is the torus mean of the placed operator. -/
private theorem moments_boxMean_eq_groundMean (A : Op Box) :
    boxMean L g A = groundMean (hamiltonian L g) (place A 0) := by
  rfl

/-- Fourier orthogonality and lattice symmetries select the local correlation. -/
private theorem moments_fourier_correlation
    (hL : Even L) (n : ℕ) (l : ℕ × ℕ) :
    zoneMean (L := L) Set.univ (fun q =>
      Real.cos (l.1 * (angle q).1) *
        Real.cos (l.2 * (angle q).2) *
        (groundMean (hamiltonian L g)
          ((fourierMode q)ᴴ *
            (hamiltonian L g -
              (groundEnergy (hamiltonian L g) : ℂ) • 1) ^ n *
            fourierMode q)).re) =
      (-1) ^ (l.1 + l.2) *
        (groundMean (hamiltonian L g)
          (spin 2 ((l.1 : ZMod L), (l.2 : ZMod L)) *
            (hamiltonian L g -
              (groundEnergy (hamiltonian L g) : ℂ) • 1) ^ n *
            spin 2 ((0 : ZMod L), (0 : ZMod L)))).re := by
  simp_rw [moments_fourier_expansion]
  exact moments_scalar_fourier_orthogonality hL l
    (moments_spinCorrelation g n)
    (moments_spinCorrelation_translation g n)
    (moments_spinCorrelation_reflection g n)
    (moments_spinCorrelation_swap g n)

/-- The coefficient of `m_n` at the harmonic `ℓ` is the correlation `(-1)^(ℓ_1 + ℓ_2) ⟨S_ℓ^z Ω, (H - E)^n S_0^z Ω⟩`: expand the Fourier modes,
sum over the momenta, and use the translations and the reflections of the coordinates. -/
theorem momentCoeff_eq_correlation (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) (n : ℕ) (l : ℕ × ℕ) :
    momentCoeff L g n l = (-1) ^ (l.1 + l.2) *
      (groundMean (hamiltonian L g) (spin 2 ((l.1 : ZMod L), (l.2 : ZMod L)) *
        (hamiltonian L g - (groundEnergy (hamiltonian L g) : ℂ) • 1) ^ n * spin 2 ((0 : ZMod L), (0 : ZMod L)))).re := by
  unfold momentCoeff
  simp_rw [moments_moment_eq_groundMean hL h4 hg hg' n]
  exact moments_fourier_correlation hL n l

/-- **The moments are local.** -/
theorem boxMean_momentOp (hL : Even L) (h42 : 42 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) {n : ℕ} (hn : n ≤ 5) {l : ℕ × ℕ}
    (hl : l.1 + n / 2 ≤ 20 ∧ l.2 + n / 2 ≤ 20) : (boxMean L g (momentOp g n l)).re = momentCoeff L g n l := by
  have h4 : 4 ≤ L := by omega
  have hp : n / 2 ≤ 20 := by omega
  have hq : (n + 1) / 2 ≤ 20 := by omega
  have hpq : n / 2 + (n + 1) / 2 = n := by omega
  have hzero :
      (0 : ℕ) + (n + 1) / 2 ≤ 20 ∧
        (0 : ℕ) + (n + 1) / 2 ≤ 20 := by
    constructor <;> omega
  have hs :
      (spin 2 ((l.1 : ZMod L), (l.2 : ZMod L)))ᴴ =
        spin 2 ((l.1 : ZMod L), (l.2 : ZMod L)) :=
    spin_isHermitian _ _
  have hsign :
      (-1 : ℂ) ^ (l.1 + l.2) =
        (((-1 : ℝ) ^ (l.1 + l.2) : ℝ) : ℂ) := by
    norm_cast
  rw [momentCoeff_eq_correlation hL h4 hg hg' n l]
  rw [moments_boxMean_eq_groundMean]
  unfold momentOp
  rw [place_box_smul, place_box_mul h42, place_box_conjTranspose]
  rw [← commutator_iterate_boxSpin h42 g (l := l) hp hl]
  rw [← commutator_iterate_boxSpin h42 g (l := (0, 0)) hq hzero]
  rw [moments_groundMean_smul,
    moments_groundMean_iterates (hamiltonian_isHermitian g)]
  rw [hpq, hs, hsign]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Nat.cast_zero]

/-- The exponential of an integral multiple of `π i` is its parity sign. -/
private theorem moments_exp_pi_nat (m : ℕ) :
    Complex.exp (I * ((Real.pi : ℂ) * (m : ℂ))) = (-1 : ℂ) ^ m := by
  have hpi : Complex.exp (I * (Real.pi : ℂ)) = (-1 : ℂ) := by
    simpa only [mul_comm] using Complex.exp_pi_mul_I
  induction m with
  | zero =>
      simp
  | succ m ih =>
      simp only [Nat.cast_succ, mul_add, mul_one, Complex.exp_add,
        ih, hpi, pow_succ]

/-- At the antipodal momentum the angles are `π` and the staggered mode is the total spin. -/
private theorem moments_antipodal_mode (hL : Even L) (h4 : 4 ≤ L) :
    angle (((L / 2 : ℕ) : ZMod L), ((L / 2 : ℕ) : ZMod L)) =
        (Real.pi, Real.pi) ∧
      fourierMode (((L / 2 : ℕ) : ZMod L), ((L / 2 : ℕ) : ZMod L)) =
        (1 / L : ℂ) • (totalSpin 2 : Op (Site L)) := by
  classical
  have htwo : 2 * (L / 2) = L := by
    rcases hL with ⟨k, hk⟩
    omega
  have hlt : L / 2 < L := by omega
  have hval :
      (((L / 2 : ℕ) : ZMod L)).valMinAbs = ((L / 2 : ℕ) : ℤ) := by
    rw [ZMod.valMinAbs_def_pos, ZMod.val_natCast_of_lt hlt,
      if_pos (le_refl _)]
  have hhalf :
      (2 : ℝ) * ((((L / 2 : ℕ) : ZMod L)).valMinAbs : ℝ) = (L : ℝ) := by
    rw [hval]
    exact_mod_cast htwo
  have hLreal : (L : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne L)
  have heq :
      2 * Real.pi * ((((L / 2 : ℕ) : ZMod L)).valMinAbs : ℝ) /
          (L : ℝ) = Real.pi := by
    apply (div_eq_iff hLreal).mpr
    calc
      2 * Real.pi * ((((L / 2 : ℕ) : ZMod L)).valMinAbs : ℝ) =
          Real.pi *
            (2 * ((((L / 2 : ℕ) : ZMod L)).valMinAbs : ℝ)) := by
        ring
      _ = Real.pi * (L : ℝ) := by rw [hhalf]
  have ha :
      angle (((L / 2 : ℕ) : ZMod L), ((L / 2 : ℕ) : ZMod L)) =
        (Real.pi, Real.pi) := by
    exact Prod.ext heq heq
  refine ⟨ha, ?_⟩
  unfold fourierMode totalSpin
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hw :
      planeWave (((L / 2 : ℕ) : ZMod L), ((L / 2 : ℕ) : ZMod L)) i =
        (-1 : ℂ) ^ (i.1.val + i.2.val) := by
    calc
      planeWave (((L / 2 : ℕ) : ZMod L), ((L / 2 : ℕ) : ZMod L)) i =
          Complex.exp
            (I * ((Real.pi : ℂ) * ((i.1.val + i.2.val : ℕ) : ℂ))) := by
        unfold planeWave
        rw [ha]
        congr 1
        push_cast
        ring
      _ = (-1 : ℂ) ^ (i.1.val + i.2.val) :=
        moments_exp_pi_nat _
  have hs : (stag i : ℂ) = (-1 : ℂ) ^ (i.1.val + i.2.val) := by
    simp [stag]
  rw [hw, hs, ← mul_pow]
  simp

/-- **The conservation law at the momentum `(π, π)`.** There the staggered mode is the total spin, which annihilates the ground state. So for
odd `n` the polynomial `m_n` vanishes at `(π, π)`. -/
theorem momentCoeff_conservation (hL : Even L) (h42 : 42 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) {n : ℕ} (hn : n = 1 ∨ n = 3 ∨ n = 5) :
    ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      (if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * (-1) ^ (i + j) * momentCoeff L g n (i, j) = 0 := by
  classical
  have h4 : 4 ≤ L := by omega
  have hLn : 2 * n + 1 < L := by
    rcases hn with rfl | rfl | rfl <;> omega
  have hn0 : n ≠ 0 := by
    rcases hn with rfl | rfl | rfl <;> omega
  let q : Site L :=
    (((L / 2 : ℕ) : ZMod L), ((L / 2 : ℕ) : ZMod L))
  obtain ⟨ha, hm⟩ := moments_antipodal_mode (L := L) hL h4
  have hangle : angle q = (Real.pi, Real.pi) := ha
  have hmode :
      fourierMode q = (1 / L : ℂ) • (totalSpin 2 : Op (Site L)) := hm
  have hmoment : moment g n q = 0 := by
    unfold moment
    have hcomm :
        hamiltonian L g * fourierMode q =
          fourierMode q * hamiltonian L g := by
      rw [hmode, Matrix.mul_smul, Matrix.smul_mul,
        totalSpin_commute_hamiltonian (L := L) 2 g]
    exact moments_spectralIntegral_pow_eq_zero_of_commute
      (hamiltonian_isHermitian g) hcomm hn0
  have hpoly :=
    moment_odd_eq_momentPoly hL h4 hg hg' hn hLn q
  rw [hmoment, hangle] at hpoly
  calc
    (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        (if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) *
          (-1) ^ (i + j) * momentCoeff L g n (i, j)) =
        momentPoly n (momentCoeff L g n) (Real.pi, Real.pi) := by
      unfold momentPoly
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Real.cos_nat_mul_pi, pow_add]
      ring
    _ = 0 := hpoly.symm

end J1J2NeelLRO
