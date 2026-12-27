-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import J1J2NeelLRO.Main.T1Infrared
public import J1J2NeelLRO.Main.T1Unique

/-!
# Uniform bounds and locality of the spectral moments, Section 3.2

The moments are Fourier sums over the correlations `ω(S_0^z f(H - E) S_d^z)`, which have the symmetries of the torus. For
odd `n` such a correlation is the mean of a commutator with a nested commutator of the Hamiltonian. The nested commutator
is a sum of operators on few sites near the first spin, and this gives both the bounds and the locality. The auxiliary
statements are in the namespace `Moments`.
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {g b : ℝ}

namespace Moments

section GeneralMean
variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

/-! ### The ground state mean as a linear functional -/

theorem groundMean_add (H B C : Matrix n n ℂ) : groundMean H (B + C) = groundMean H B + groundMean H C := by
  simp only [groundMean, Matrix.mul_add, Matrix.trace_add, add_div]

theorem groundMean_sub (H B C : Matrix n n ℂ) : groundMean H (B - C) = groundMean H B - groundMean H C := by
  simp only [groundMean, Matrix.mul_sub, Matrix.trace_sub, sub_div]

theorem groundMean_neg (H B : Matrix n n ℂ) : groundMean H (-B) = -groundMean H B := by
  simp only [groundMean, Matrix.mul_neg, Matrix.trace_neg, neg_div]

theorem groundMean_smul (H B : Matrix n n ℂ) (c : ℂ) : groundMean H (c • B) = c * groundMean H B := by
  simp only [groundMean, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

theorem groundMean_zero (H : Matrix n n ℂ) : groundMean H 0 = 0 := by
  simp [groundMean]

theorem groundMean_sum (H : Matrix n n ℂ) {ι : Type*} (s : Finset ι) (B : ι → Matrix n n ℂ) :
    groundMean H (∑ i ∈ s, B i) = ∑ i ∈ s, groundMean H (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [groundMean_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, groundMean_add, ih]

variable [Nonempty n]

theorem groundMean_conjTranspose (hH : H.IsHermitian) (B : Matrix n n ℂ) :
    groundMean H Bᴴ = star (groundMean H B) := by
  have hP := groundProj_isHermitian hH
  have h1 : (groundProj H * Bᴴ).trace = star (groundProj H * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hP.eq, Matrix.trace_mul_comm]
  have h2 : (groundProj H).trace = star (groundProj H).trace := by
    rw [← Matrix.trace_conjTranspose, hP.eq]
  rw [groundMean, groundMean, star_div₀, h1, ← h2]

/-- The shifted Hamiltonian `H - E` vanishes on the ground states, on the right side of a mean. -/
theorem groundMean_mul_shift (hH : H.IsHermitian) (B : Matrix n n ℂ) :
    groundMean H (B * (H - (groundEnergy H : ℂ) • 1)) = 0 := by
  have h : (groundProj H * (B * (H - (groundEnergy H : ℂ) • 1))).trace = 0 := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.sub_mul, mul_groundProj hH]
    simp
  rw [groundMean, h, zero_div]

theorem groundMean_shift_mul (hH : H.IsHermitian) (B : Matrix n n ℂ) :
    groundMean H ((H - (groundEnergy H : ℂ) • 1) * B) = 0 := by
  have h : (groundProj H * ((H - (groundEnergy H : ℂ) • 1) * B)).trace = 0 := by
    rw [← Matrix.mul_assoc, Matrix.mul_sub, groundProj_mul hH]
    simp
  rw [groundMean, h, zero_div]

/-- The commutator with `H`. -/
@[expose] def adj (H X : Matrix n n ℂ) : Matrix n n ℂ := H * X - X * H

omit [Nonempty n] in
theorem adj_eq (H X : Matrix n n ℂ) (c : ℂ) : adj H X = (H - c • 1) * X - X * (H - c • 1) := by
  simp only [adj, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  abel

/-- `ω(Y (H-E)^j X) = ω(Y ad^j(X))`. -/
theorem groundMean_mul_pow_mul (hH : H.IsHermitian) (Y : Matrix n n ℂ) (j : ℕ) (X : Matrix n n ℂ) :
    groundMean H (Y * (H - (groundEnergy H : ℂ) • 1) ^ j * X) = groundMean H (Y * (adj H)^[j] X) := by
  induction j generalizing X with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ← ih, adj_eq H X (groundEnergy H), Matrix.mul_sub, groundMean_sub]
    have h := groundMean_mul_shift hH (Y * (H - (groundEnergy H : ℂ) • 1) ^ j * X)
    rw [← Matrix.mul_assoc _ X, h, sub_zero, pow_succ]
    simp only [Matrix.mul_assoc]

/-- `ω(ad^j(X) Y) = (-1)^j ω(X (H-E)^j Y)`. -/
theorem groundMean_iterate_adj_mul (hH : H.IsHermitian) (Y : Matrix n n ℂ) (j : ℕ) (X : Matrix n n ℂ) :
    groundMean H ((adj H)^[j] X * Y) = (-1) ^ j * groundMean H (X * (H - (groundEnergy H : ℂ) • 1) ^ j * Y) := by
  induction j generalizing X with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, adj_eq H X (groundEnergy H), Matrix.sub_mul, Matrix.sub_mul, groundMean_sub]
    have h := groundMean_shift_mul hH (X * (H - (groundEnergy H : ℂ) • 1) ^ j * Y)
    simp only [Matrix.mul_assoc] at h ⊢
    rw [h, pow_succ' (H - _)]
    simp only [Matrix.mul_assoc]
    ring

omit [Nonempty n] in
open scoped Matrix.Norms.L2Operator MatrixOrder in
theorem posSemidef_one_sub_of_norm_le {B : Matrix n n ℂ} (hB : ‖B‖ ≤ 1) : (1 - Bᴴ * B).PosSemidef := by
  have h0 : (0 : Matrix n n ℂ) ≤ Bᴴ * B :=
    Matrix.nonneg_iff_posSemidef.2 (Matrix.posSemidef_conjTranspose_mul_self B)
  have h1 : ‖Bᴴ * B‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose_mul_self]
    nlinarith [norm_nonneg B]
  exact Matrix.le_iff.1 ((CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).1 h1)

open scoped Matrix.Norms.L2Operator in
/-- The ground state mean is bounded by the operator norm. -/
theorem norm_groundMean_le_opNorm (hH : H.IsHermitian) (B : Matrix n n ℂ) : ‖groundMean H B‖ ≤ ‖B‖ := by
  rcases eq_or_ne B 0 with rfl | hB
  · simp [groundMean_zero]
  have hpos : 0 < ‖B‖ := norm_pos_iff.2 hB
  have h1 : ‖((‖B‖⁻¹ : ℝ) : ℂ) • B‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
  have h2 := norm_groundMean_le hH (posSemidef_one_sub_of_norm_le h1)
  rw [groundMean_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
    inv_mul_le_iff₀ hpos, mul_one] at h2
  exact h2

/-- The variance of a Hermitian matrix is nonnegative. -/
theorem groundMean_sq_le (hH : H.IsHermitian) {B : Matrix n n ℂ} (hB : B.IsHermitian) :
    (groundMean H B).re ^ 2 ≤ (groundMean H (B * B)).re := by
  set x : ℝ := (groundMean H B).re with hx
  have hC : (B - (x : ℂ) • 1).IsHermitian := by
    apply hB.sub
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul]
    simp
  have h1 := groundMean_nonneg hH (Matrix.posSemidef_conjTranspose_mul_self (B - (x : ℂ) • 1))
  rw [hC.eq] at h1
  have h2 : (B - (x : ℂ) • 1) * (B - (x : ℂ) • 1) = B * B - (2 * x : ℂ) • B + ((x ^ 2 : ℝ) : ℂ) • 1 := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      ]
    push_cast
    module
  rw [h2, groundMean_add, groundMean_sub, groundMean_smul, groundMean_smul, groundMean_one hH] at h1
  have h3 := (Complex.le_def.1 h1).1
  have h4 : (2 * (x : ℂ) * groundMean H B).re = 2 * x * x := by
    rw [show (2 * (x : ℂ)) = ((2 * x : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, h4, mul_one, Complex.ofReal_re] at h3
  nlinarith

omit [Nonempty n] in
/-- A matrix that commutes with `H` commutes with every function of `H`. -/
theorem commute_cfc_of_commute (hH : H.IsHermitian) {U : Matrix n n ℂ} (hU : U * H = H * U) (f : ℝ → ℝ) :
    U * cfc f H = cfc f H * U := by
  have h : Commute H U := hU.symm
  exact (IsSelfAdjoint.commute_cfc (show IsSelfAdjoint H from hH) h f).symm

/-- A projection onto a unique ground state: `P B P = ω(B) P`. -/
theorem groundProj_mul_mul_groundProj (hH : H.IsHermitian) (h1 : Module.finrank ℂ (groundSpace H) = 1)
    (B : Matrix n n ℂ) : groundProj H * B * groundProj H = groundMean H B • groundProj H := by
  obtain ⟨v, hv0, hv⟩ := exists_ground_vector hH
  have hc : 0 < star v ⬝ᵥ v := Matrix.dotProduct_star_self_pos_iff.2 hv0
  set c : ℝ := (star v ⬝ᵥ v).re with hcdef
  have hcc : star v ⬝ᵥ v = (c : ℂ) := by
    apply Complex.ext
    · simp [hcdef]
    · simpa using (Complex.lt_def.1 hc).2.symm
  have hc0 : 0 < c := by simpa using (Complex.lt_def.1 hc).1
  set ψ : n → ℂ := ((√c)⁻¹ : ℂ) • v with hψdef
  have hψ : ψ ∈ groundSpace H := (groundSpace H).smul_mem _ hv
  have hn : star ψ ⬝ᵥ ψ = 1 := by
    have h2 : (√c : ℂ) * (√c : ℂ) = c := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc0.le]
    have h3 : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    have h4 : (√c : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hc0).ne'
    rw [hψdef, star_smul, smul_dotProduct, dotProduct_smul, hcc]
    simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
    field_simp
    rw [← h2]; ring
  have hP := groundProj_eq_vecMulVec hH h1 hψ hn
  have ht : (vecMulVec ψ (star ψ)).trace = 1 := by
    rw [Matrix.trace_vecMulVec, dotProduct_comm, hn]
  rw [groundMean, hP, ht, div_one, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm ψ, Matrix.vecMulVec_smul]

end GeneralMean

/-! ### Plane waves and staggered signs -/

theorem planeWave_eq_stdAddChar (q i : Site L) :
    planeWave q i = ZMod.stdAddChar (q.1 * i.1) * ZMod.stdAddChar (q.2 * i.2) := by
  have h (a c : ZMod L) : (ZMod.stdAddChar (a * c) : ℂ) =
      Complex.exp (I * ((2 * Real.pi * a.valMinAbs / L : ℝ) * (c.val : ℂ))) := by
    have h1 : a * c = ((a.valMinAbs * (c.val : ℤ) : ℤ) : ZMod L) := by simp
    rw [h1, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [h, h, ← Complex.exp_add, planeWave, angle]
  congr 1
  ring

/-- The plane wave at a site with given integer coordinates. -/
theorem planeWave_intCast (q : Site L) (z : ℤ × ℤ) :
    planeWave q ((z.1 : ZMod L), (z.2 : ZMod L)) =
      Complex.exp (I * ((angle q).1 * z.1 + (angle q).2 * z.2)) := by
  have h (a : ZMod L) (c : ℤ) : (ZMod.stdAddChar (a * (c : ZMod L)) : ℂ) =
      Complex.exp (I * ((2 * Real.pi * a.valMinAbs / L : ℝ) * (c : ℂ))) := by
    have h1 : a * (c : ZMod L) = ((a.valMinAbs * c : ℤ) : ZMod L) := by simp
    rw [h1, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [planeWave_eq_stdAddChar, h, h, ← Complex.exp_add, angle]
  congr 1
  ring

theorem planeWave_add (q i j : Site L) : planeWave q (i + j) = planeWave q i * planeWave q j := by
  simp only [planeWave_eq_stdAddChar, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

theorem planeWave_zero_right (q : Site L) : planeWave q 0 = 1 := by
  simp [planeWave_eq_stdAddChar]

theorem star_stdAddChar (a : ZMod L) : star (ZMod.stdAddChar a : ℂ) = ZMod.stdAddChar (-a) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rfl

theorem star_planeWave (q i : Site L) : star (planeWave q i) = planeWave q (-i) := by
  simp only [planeWave_eq_stdAddChar, star_mul', star_stdAddChar, Prod.fst_neg, Prod.snd_neg, mul_neg]

omit [NeZero L] in
theorem norm_planeWave (q i : Site L) : ‖planeWave q i‖ = 1 := by
  rw [planeWave, show I * ((angle q).1 * i.1.val + (angle q).2 * i.2.val : ℂ) =
    (((angle q).1 * i.1.val + (angle q).2 * i.2.val : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Orthogonality of the plane waves. -/
theorem sum_planeWave (i : Site L) : ∑ q : Site L, planeWave q i = if i = 0 then (L : ℂ) ^ 2 else 0 := by
  have h (t : ZMod L) : ∑ a : ZMod L, (ZMod.stdAddChar (a * t) : ℂ) = if t = 0 then (L : ℂ) else 0 := by
    have := AddChar.sum_mulShift (R := ZMod L) (R' := ℂ) t (ZMod.isPrimitive_stdAddChar L)
    rw [this]
    simp [ZMod.card]
  simp only [planeWave_eq_stdAddChar, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, h]
  by_cases h1 : i.1 = 0 <;> by_cases h2 : i.2 = 0 <;> simp [h1, h2, Prod.ext_iff, sq]

theorem neg_one_pow_val_add (hL : Even L) (a c : ZMod L) :
    (-1 : ℝ) ^ (a + c).val = (-1) ^ a.val * (-1) ^ c.val := by
  rw [ZMod.val_add, ← pow_add, neg_one_pow_eq_pow_mod_two, Nat.mod_mod_of_dvd _ hL.two_dvd,
    ← neg_one_pow_eq_pow_mod_two]

theorem stag_add (hL : Even L) (i j : Site L) : stag (i + j) = stag i * stag j := by
  simp only [stag, pow_add, Prod.fst_add, Prod.snd_add, neg_one_pow_val_add hL]
  ring

omit [NeZero L] in
theorem stag_mul_self (i : Site L) : stag i * stag i = 1 := by
  rw [stag, ← mul_pow]; simp

omit [NeZero L] in
theorem stag_zero : stag (0 : Site L) = 1 := by simp [stag]

theorem stag_neg (hL : Even L) (i : Site L) : stag (-i) = stag i := by
  have h : stag (-i) * stag i = 1 := by rw [← stag_add hL, neg_add_cancel, stag_zero]
  calc stag (-i) = stag (-i) * (stag i * stag i) := by rw [stag_mul_self, mul_one]
    _ = stag i := by rw [← mul_assoc, h, one_mul]

omit [NeZero L] in
theorem abs_stag (i : Site L) : |stag i| = 1 := by rw [stag, abs_pow]; simp

/-! ### Symmetries of the correlations -/

theorem groundMean_perm {π : Equiv.Perm (Site L)}
    (hπ : permOp π * hamiltonian L g = hamiltonian L g * permOp π) {G : Op (Site L)}
    (hG : permOp π * G = G * permOp π) (a c : Fin 3) (i j : Site L) :
    groundMean (hamiltonian L g) (spin a (π i) * G * spin c (π j)) =
      groundMean (hamiltonian L g) (spin a i * G * spin c j) := by
  have hU := permOp_unitary π
  rw [← groundMean_conj hU.1 hπ (hamiltonian_isHermitian g) (spin a i * G * spin c j)]
  congr 1
  rw [← permOp_spin π a i, ← permOp_spin π c j]
  have h : (permOp π)ᴴ * G * permOp π = G := by
    rw [Matrix.mul_assoc, ← hG, ← Matrix.mul_assoc, hU.2, Matrix.one_mul]
  calc _ = permOp π * spin a i * ((permOp π)ᴴ * G * permOp π) * spin c j * (permOp π)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [Matrix.mul_assoc]

theorem groundMean_axis (g : ℝ) (a c : Fin 3) (i j : Site L) :
    groundMean (hamiltonian L g) (spin a i * spin a j) = groundMean (hamiltonian L g) (spin c i * spin c j) := by
  obtain ⟨U, hU, hU', hs, he⟩ := exists_axis_rotation (V := Site L)
  have hH : U * hamiltonian L g = hamiltonian L g * U := by
    simp only [hamiltonian, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
      Matrix.sum_mul, he]
  have hstep (a : Fin 3) : groundMean (hamiltonian L g) (spin (a + 1) i * spin (a + 1) j) =
      groundMean (hamiltonian L g) (spin a i * spin a j) := by
    rw [← groundMean_conj hU hH (hamiltonian_isHermitian g) (spin a i * spin a j), ← hs, ← hs]
    congr 1
    calc _ = U * spin a i * (Uᴴ * U) * spin a j * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU', Matrix.mul_one, Matrix.mul_assoc U]
  have h0 (a : Fin 3) : groundMean (hamiltonian L g) (spin a i * spin a j) =
      groundMean (hamiltonian L g) (spin 0 i * spin 0 j) := by
    fin_cases a
    · rfl
    · exact hstep 0
    · exact (hstep 1).trans (hstep 0)
  rw [h0 a, h0 c]

end Moments

open Moments

/-- The ground state is invariant under translations, the reflection of a coordinate, the exchange of the coordinates, and
the rotation of the spin axes. So a correlation of two spins depends on the difference of the sites only, up to signs and
order, and is the same for the three components. -/
theorem groundMean_spin_spin_symm (g : ℝ) (a b' : Fin 3) (i j t : Site L) :
    groundMean (hamiltonian L g) (spin a (i + t) * spin a (j + t)) =
      groundMean (hamiltonian L g) (spin b' i * spin b' j) := by
  have h := groundMean_perm (hamiltonian_translation g t) (G := 1) (by simp) a a i j
  simp only [Matrix.mul_one, Equiv.coe_addRight] at h
  rw [h, groundMean_axis g a b']

namespace Moments

/-- The function `f` of the excitation energy, and zero on the ground states, as an operator. -/
@[expose] noncomputable def excitation (L : ℕ) [NeZero L] (g : ℝ) (f : ℝ → ℝ) : Op (Site L) :=
  cfc (fun E : ℝ => if E = groundEnergy (hamiltonian L g) then 0 else f (E - groundEnergy (hamiltonian L g)))
    (hamiltonian L g)

theorem excitation_isHermitian (g : ℝ) (f : ℝ → ℝ) : (excitation L g f).IsHermitian :=
  cfc_predicate (p := IsSelfAdjoint) _ _

/-- The correlation `ω(S_0^z f(H - E) S_d^z)`. -/
@[expose] noncomputable def siteCorr (g : ℝ) (f : ℝ → ℝ) (d : Site L) : ℂ :=
  groundMean (hamiltonian L g) (spin 2 0 * excitation L g f * spin 2 d)

theorem siteCorr_sub (g : ℝ) (f : ℝ → ℝ) (i j : Site L) :
    groundMean (hamiltonian L g) (spin 2 i * excitation L g f * spin 2 j) = siteCorr g f (j - i) := by
  have h := groundMean_perm (hamiltonian_translation g i) (G := excitation L g f)
    (commute_cfc_of_commute (hamiltonian_isHermitian g) (hamiltonian_translation g i) _) 2 2 0 (j - i)
  simp only [Equiv.coe_addRight, zero_add, sub_add_cancel] at h
  exact h

theorem siteCorr_neg_fst (g : ℝ) (f : ℝ → ℝ) (d : Site L) : siteCorr g f (-d.1, d.2) = siteCorr g f d := by
  have h := groundMean_perm (hamiltonian_reflection (L := L) g) (G := excitation L g f)
    (commute_cfc_of_commute (hamiltonian_isHermitian g) (hamiltonian_reflection g) _) 2 2 0 d
  have h0 : ((Equiv.neg (ZMod L)).prodCongr (Equiv.refl (ZMod L))) (0 : Site L) = 0 := by
    ext <;> simp
  rw [h0] at h
  exact h

theorem siteCorr_swap (g : ℝ) (f : ℝ → ℝ) (d : Site L) : siteCorr g f (d.2, d.1) = siteCorr g f d := by
  have h := groundMean_perm (hamiltonian_swap (L := L) g) (G := excitation L g f)
    (commute_cfc_of_commute (hamiltonian_isHermitian g) (hamiltonian_swap g) _) 2 2 0 d
  exact h

theorem siteCorr_neg_snd (g : ℝ) (f : ℝ → ℝ) (d : Site L) : siteCorr g f (d.1, -d.2) = siteCorr g f d := by
  rw [← siteCorr_swap g f (d.1, -d.2), ← siteCorr_swap g f d]
  exact siteCorr_neg_fst g f (d.2, d.1)

theorem siteCorr_neg (g : ℝ) (f : ℝ → ℝ) (d : Site L) : siteCorr g f (-d) = siteCorr g f d := by
  rw [← siteCorr_neg_fst g f d]
  exact siteCorr_neg_snd g f (-d.1, d.2)

theorem star_siteCorr (g : ℝ) (f : ℝ → ℝ) (d : Site L) : star (siteCorr g f d) = siteCorr g f d := by
  rw [siteCorr, ← groundMean_conjTranspose (hamiltonian_isHermitian g), Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, (excitation_isHermitian g f).eq, (spin_isHermitian 2 _).eq, (spin_isHermitian 2 _).eq,
    ← Matrix.mul_assoc, siteCorr_sub, zero_sub, siteCorr_neg]
  rfl

/-! ### The spectral integrals as sums over the sites -/

/-- The spectral integral as a double sum, for all sides. -/
theorem spectralIntegral_eq_double_sum (g : ℝ) (f : ℝ → ℝ) (q : Site L) :
    spectralIntegral (hamiltonian L g) (fourierMode q) f = ((1 / (L : ℂ) ^ 2) * ∑ i : Site L, ∑ j : Site L,
      star (planeWave q i * stag i) * (planeWave q j * stag j) * siteCorr g f (j - i)).re := by
  have h1 : (fourierMode q)ᴴ * excitation L g f * fourierMode q = (1 / (L : ℂ) ^ 2) • ∑ i : Site L, ∑ j : Site L,
      (star (planeWave q i * stag i) * (planeWave q j * stag j)) •
        (spin 2 i * excitation L g f * spin 2 j) := by
    simp only [fourierMode, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, (spin_isHermitian 2 _).eq,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum, smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [star_mul', Complex.star_def, map_div₀, map_one, Complex.conj_natCast]
    ring
  have h2 : spectralIntegral (hamiltonian L g) (fourierMode q) f =
      (groundMean (hamiltonian L g) ((fourierMode q)ᴴ * excitation L g f * fourierMode q)).re := rfl
  rw [h2, h1, groundMean_smul, groundMean_sum]
  simp only [groundMean_sum, groundMean_smul, siteCorr_sub]

/-- For even sides the spectral integral is a Fourier sum over the sites. -/
theorem spectralIntegral_eq_site_sum (hL : Even L) (g : ℝ) (f : ℝ → ℝ) (q : Site L) :
    ((spectralIntegral (hamiltonian L g) (fourierMode q) f : ℝ) : ℂ) =
      ∑ d : Site L, planeWave q d * stag d * siteCorr g f d := by
  have h1 (i : Site L) : ∑ j : Site L, star (planeWave q i * stag i) * (planeWave q j * stag j) *
      siteCorr g f (j - i) = ∑ d : Site L, planeWave q d * stag d * siteCorr g f d := by
    refine (Fintype.sum_equiv (Equiv.addRight i) _ _ fun d => ?_).symm
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [planeWave_add, stag_add hL, star_mul', star_planeWave]
    have h2 : planeWave q (-i) * planeWave q i = 1 := by
      rw [← planeWave_add, neg_add_cancel, planeWave_zero_right]
    have h3 : (stag i : ℂ) * stag i = 1 := by exact_mod_cast stag_mul_self i
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    linear_combination (-(planeWave q d * stag d * siteCorr g f d) * (stag i * stag i)) * h2 -
      (planeWave q d * stag d * siteCorr g f d) * h3
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have h4 : (1 / (L : ℂ) ^ 2) * ∑ i : Site L, ∑ j : Site L,
      star (planeWave q i * stag i) * (planeWave q j * stag j) * siteCorr g f (j - i) =
      ∑ d : Site L, planeWave q d * stag d * siteCorr g f d := by
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    field_simp
  rw [spectralIntegral_eq_double_sum, h4]
  apply Complex.conj_eq_iff_re.1
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.neg (Site L)) _ _ fun d => ?_
  simp only [Equiv.neg_apply, map_mul, Complex.conj_ofReal]
  rw [stag_neg hL, siteCorr_neg, ← star_planeWave, ← Complex.star_def, star_siteCorr]

end Moments

/-- The spectral moments are nonnegative. -/
theorem moment_nonneg (g : ℝ) (n : ℕ) (q : Site L) : 0 ≤ moment g n q := by
  have h := spectralIntegral_const_mul (hamiltonian_isHermitian (L := L) g) (fourierMode q) 0 (fun ω => ω ^ n)
  have h1 := spectralIntegral_mono (hamiltonian_isHermitian (L := L) g) (fourierMode q)
    (f₁ := fun ω => 0 * ω ^ n) (f₂ := fun ω => ω ^ n) (fun ω hω => by simpa using pow_nonneg hω.le n)
  rw [h, zero_mul] at h1
  exact h1

namespace Moments

end Moments

namespace Moments

/-! ### The Hamiltonian as a sum over the bonds -/

/-- One representative of each of the four directions of the bonds. -/
@[expose] def bondDir (L : ℕ) (e : Fin 4) : Site L := ![(1, 0), (0, 1), (1, 1), (1, -1)] e

/-- The weights of the four directions. -/
@[expose] def bondWeight (g : ℝ) (e : Fin 4) : ℝ := ![1, 1, g, g] e

theorem hamiltonian_eq_sum_bonds (g : ℝ) : hamiltonian L g =
    ∑ e : Fin 4, ∑ i : Site L, (bondWeight g e : ℂ) • exchange i (i + bondDir L e) := by
  simp [hamiltonian, Fin.sum_univ_four, bondDir, bondWeight, Finset.sum_add_distrib, Finset.smul_sum, add_assoc]

theorem bondWeight_nonneg (hg : 0 ≤ g) (e : Fin 4) : 0 ≤ bondWeight g e := by
  fin_cases e <;> simp [bondWeight, hg]

theorem sum_bondWeight (g : ℝ) : ∑ e, bondWeight g e = 2 + 2 * g := by
  simp [Fin.sum_univ_four, bondWeight]; ring

omit [NeZero L] in
theorem bondDir_ne_zero (h4 : 4 ≤ L) (e : Fin 4) : bondDir L e ≠ 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  fin_cases e <;> simp [bondDir, Prod.ext_iff]

/-! ### Commutators with the exchanges -/

theorem exchange_commute_of_commute {V : Type*} [Fintype V] [DecidableEq V] {i j : V} {Y : Op V}
    (hi : ∀ a, Y * spin a i = spin a i * Y) (hj : ∀ a, Y * spin a j = spin a j * Y) :
    exchange i j * Y - Y * exchange i j = 0 := by
  rw [exchange, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.mul_assoc, ← hj, ← Matrix.mul_assoc, ← hi, Matrix.mul_assoc, sub_self]

theorem exchange_commute_spin {V : Type*} [Fintype V] [DecidableEq V] {i j k : V} (hi : k ≠ i) (hj : k ≠ j) (a : Fin 3) :
    exchange i j * spin a k = spin a k * exchange i j := by
  rw [exchange, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_assoc, spin_commute hj.symm, ← Matrix.mul_assoc, spin_commute hi.symm, Matrix.mul_assoc]

section Locality

open scoped Matrix.Norms.L2Operator

theorem norm_le_one_of_unitary {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) :
    ‖U‖ ≤ 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [hU] at h1
  have h2 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    have h3 := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix n n ℂ)
    rw [Matrix.conjTranspose_one, Matrix.one_mul] at h3
    nlinarith [norm_nonneg (1 : Matrix n n ℂ)]
  nlinarith [norm_nonneg U]

theorem norm_exchange_commutator_le {V : Type*} [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j) (Y : Op V) :
    ‖exchange i j * Y - Y * exchange i j‖ ≤ ‖Y‖ := by
  have hP : ‖permOp (Equiv.swap i j)‖ ≤ 1 := norm_le_one_of_unitary (permOp_unitary _).2
  have h1 : exchange i j * Y - Y * exchange i j =
      (1 / 2 : ℂ) • (permOp (Equiv.swap i j) * Y - Y * permOp (Equiv.swap i j)) := by
    rw [exchange_eq_swap hij]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_sub]
    abel
  rw [h1, norm_smul]
  have h2 : ‖permOp (Equiv.swap i j) * Y - Y * permOp (Equiv.swap i j)‖ ≤ ‖Y‖ + ‖Y‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)
    · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hP)
  have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [h3]
  linarith

theorem norm_spin_le {V : Type*} [Fintype V] [DecidableEq V] (a : Fin 3) (i : V) : ‖spin a i‖ ≤ 1 / 2 := by
  have h : ((2 : ℂ) • spin a i)ᴴ * ((2 : ℂ) • spin a i) = 1 := by
    rw [Matrix.conjTranspose_smul, (spin_isHermitian a i).eq, Matrix.smul_mul, Matrix.mul_smul, spin_sq]
    simp only [smul_smul]
    norm_num
  have h1 := norm_le_one_of_unitary h
  rw [norm_smul, Complex.norm_ofNat] at h1
  linarith

/-! ### Local sums -/

/-- The site `i` is at most `m` steps away from `j` in each coordinate. -/
@[expose] def Near (j : Site L) (m : ℕ) (i : Site L) : Prop :=
  ∃ z : ℤ × ℤ, |z.1| ≤ m ∧ |z.2| ≤ m ∧ i = j + ((z.1 : ZMod L), (z.2 : ZMod L))

/-- `X` is a sum of operators with total norm at most `c`; each of them commutes with the spins outside a set of at most
`m + 1` sites, which are near `j`. -/
@[expose] def IsLocalSum (j : Site L) (m : ℕ) (c : ℝ) (X : Op (Site L)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Y : ι → Op (Site L)) (T : ι → Finset (Site L)), X = ∑ k, Y k ∧ ∑ k, ‖Y k‖ ≤ c ∧
    ∀ k, (T k).card ≤ m + 1 ∧ (∀ i ∈ T k, Near j m i) ∧ ∀ i ∉ T k, ∀ a, Y k * spin a i = spin a i * Y k

theorem isLocalSum_spin (j : Site L) : IsLocalSum j 0 (1 / 2) (spin 2 j) := by
  refine ⟨Unit, inferInstance, fun _ => spin 2 j, fun _ => {j}, by simp, by simpa using norm_spin_le 2 j, fun _ => ?_⟩
  refine ⟨by simp, fun i hi => ⟨(0, 0), by simp, by simp, by
    rw [mem_singleton.1 hi]; ext <;> simp⟩, fun i hi a => ?_⟩
  exact spin_commute (fun h => hi (by simp [h])) 2 a

omit [NeZero L] in
theorem Near.step {j i : Site L} {m : ℕ} (h : Near j m i) (e : Fin 4) :
    Near j (m + 1) i ∧ Near j (m + 1) (i + bondDir L e) ∧ Near j (m + 1) (i - bondDir L e) := by
  obtain ⟨⟨z₁, z₂⟩, h1, h2, rfl⟩ := h
  have key (w : ℤ × ℤ) (hw1 : |w.1| ≤ 1) (hw2 : |w.2| ≤ 1) :
      Near j (m + 1) (j + ((z₁ : ZMod L), (z₂ : ZMod L)) + ((w.1 : ZMod L), (w.2 : ZMod L))) := by
    refine ⟨(z₁ + w.1, z₂ + w.2), ?_, ?_, ?_⟩
    · push_cast; exact (abs_add_le _ _).trans (add_le_add h1 hw1)
    · push_cast; exact (abs_add_le _ _).trans (add_le_add h2 hw2)
    · push_cast; rw [add_assoc]; rfl
  refine ⟨?_, ?_, ?_⟩
  · have h0 := key (0, 0) (by simp) (by simp)
    rwa [show (((0 : ℤ) : ZMod L), ((0 : ℤ) : ZMod L)) = (0 : Site L) by ext <;> simp, add_zero] at h0
  · fin_cases e
    · simpa [bondDir] using key (1, 0) (by simp) (by simp)
    · simpa [bondDir] using key (0, 1) (by simp) (by simp)
    · simpa [bondDir] using key (1, 1) (by simp) (by simp)
    · simpa [bondDir] using key (1, -1) (by simp) (by simp)
  · rw [sub_eq_add_neg]
    fin_cases e
    · simpa [bondDir] using key (-1, 0) (by simp) (by simp)
    · simpa [bondDir] using key (0, -1) (by simp) (by simp)
    · simpa [bondDir] using key (-1, -1) (by simp) (by simp)
    · simpa [bondDir] using key (-1, 1) (by simp) (by simp)

/-- One more commutator with the Hamiltonian: one more site, and a factor `4 (1 + g) (m + 1)`. -/
theorem IsLocalSum.adj (h4 : 4 ≤ L) (hg : 0 ≤ g) {j : Site L} {m : ℕ} {c : ℝ} {X : Op (Site L)}
    (h : IsLocalSum j m c X) : IsLocalSum j (m + 1) (4 * (1 + g) * (m + 1) * c) (adj (hamiltonian L g) X) := by
  classical
  obtain ⟨ι, hι, Y, T, hX, hc, hT⟩ := h
  let hit (p : ι × Fin 4 × Site L) : Prop := p.2.2 ∈ T p.1 ∨ p.2.2 + bondDir L p.2.1 ∈ T p.1
  let C (p : ι × Fin 4 × Site L) : Op (Site L) :=
    exchange p.2.2 (p.2.2 + bondDir L p.2.1) * Y p.1 - Y p.1 * exchange p.2.2 (p.2.2 + bondDir L p.2.1)
  refine ⟨ι × Fin 4 × Site L, inferInstance, fun p => (bondWeight g p.2.1 : ℂ) • C p,
    fun p => if hit p then insert p.2.2 (insert (p.2.2 + bondDir L p.2.1) (T p.1)) else T p.1, ?_, ?_, ?_⟩
  · have h1 (k : ι) : Moments.adj (hamiltonian L g) (Y k) =
        ∑ p : Fin 4 × Site L, (bondWeight g p.1 : ℂ) • C (k, p) := by
      rw [Moments.adj, hamiltonian_eq_sum_bonds, Fintype.sum_prod_type]
      simp only [Matrix.sum_mul, Matrix.mul_sum, C, smul_sub, Finset.sum_sub_distrib, Matrix.smul_mul,
        Matrix.mul_smul]
    rw [hX, Fintype.sum_prod_type, ← Finset.sum_congr rfl fun k _ => h1 k]
    simp only [Moments.adj, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_sub_distrib]
  · have h1 (p : ι × Fin 4 × Site L) : ‖(bondWeight g p.2.1 : ℂ) • C p‖ ≤
        if hit p then bondWeight g p.2.1 * ‖Y p.1‖ else 0 := by
      split_ifs with hp
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (bondWeight_nonneg hg _)]
        refine mul_le_mul_of_nonneg_left (norm_exchange_commutator_le ?_ _) (bondWeight_nonneg hg _)
        intro h0
        exact bondDir_ne_zero h4 p.2.1 (by simpa using h0.symm)
      · have h2 : C p = 0 := by
          simp only [hit, not_or] at hp
          exact exchange_commute_of_commute ((hT p.1).2.2 _ hp.1) ((hT p.1).2.2 _ hp.2)
        rw [h2]; simp
    refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
    have h3 (k : ι) (e : Fin 4) : ∑ i : Site L, (if hit (k, e, i) then bondWeight g e * ‖Y k‖ else 0) ≤
        bondWeight g e * (2 * (m + 1) * ‖Y k‖) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h5 : (univ.filter fun i : Site L => hit (k, e, i)).card ≤ (m + 1) + (m + 1) := by
        have h6 : (univ.filter fun i : Site L => hit (k, e, i)) ⊆
            T k ∪ (T k).image (fun i => i - bondDir L e) := by
          intro i hi
          simp only [hit, mem_filter, mem_univ, true_and] at hi
          rcases hi with hi | hi
          · exact mem_union_left _ hi
          · exact mem_union_right _ (mem_image.2 ⟨_, hi, by simp⟩)
        exact (card_le_card h6).trans ((card_union_le _ _).trans
          (add_le_add (hT k).1 (card_image_le.trans (hT k).1)))
      have h7 : ((univ.filter fun i : Site L => hit (k, e, i)).card : ℝ) ≤ 2 * (m + 1) := by
        have : ((univ.filter fun i : Site L => hit (k, e, i)).card : ℝ) ≤ ((m + 1) + (m + 1) : ℕ) := by
          exact_mod_cast h5
        push_cast at this
        linarith
      calc _ ≤ 2 * ((m : ℝ) + 1) * (bondWeight g e * ‖Y k‖) :=
            mul_le_mul_of_nonneg_right h7 (mul_nonneg (bondWeight_nonneg hg _) (norm_nonneg _))
        _ = _ := by ring
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun k _ => Fintype.sum_prod_type _]
    calc _ ≤ ∑ k, ∑ e, bondWeight g e * (2 * (m + 1) * ‖Y k‖) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun e _ => h3 k e
      _ = 4 * (1 + g) * (m + 1) * ∑ k, ‖Y k‖ := by
          simp only [← Finset.sum_mul, sum_bondWeight, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
  · intro p
    obtain ⟨hT1, hT2, hT3⟩ := hT p.1
    by_cases hp : hit p
    · simp only [hp, ite_true]
      refine ⟨?_, ?_, ?_⟩
      · rcases hp with hp | hp
        · rw [insert_eq_of_mem (mem_insert_of_mem hp)]
          exact (card_insert_le _ _).trans (by omega)
        · rw [insert_eq_of_mem hp]
          exact (card_insert_le _ _).trans (by omega)
      · intro i hi
        rw [mem_insert, mem_insert] at hi
        rcases hi with rfl | rfl | hi
        · rcases hp with hp | hp
          · exact ((hT2 _ hp).step 0).1
          · simpa using ((hT2 _ hp).step p.2.1).2.2
        · rcases hp with hp | hp
          · exact ((hT2 _ hp).step p.2.1).2.1
          · exact ((hT2 _ hp).step 0).1
        · exact ((hT2 _ hi).step 0).1
      · intro i hi a
        simp only [mem_insert, not_or] at hi
        have h1 := exchange_commute_spin hi.1 hi.2.1 a
        have h2 := hT3 i hi.2.2 a
        simp only [C, Matrix.smul_mul, Matrix.mul_smul]
        congr 1
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc,
          Matrix.mul_assoc (Y p.1), h1, ← Matrix.mul_assoc (Y p.1), h2, Matrix.mul_assoc]
    · simp only [hp, ite_false]
      refine ⟨by omega, fun i hi => ((hT2 _ hi).step 0).1, fun i _ a => ?_⟩
      have h2 : C p = 0 := by
        simp only [hit, not_or] at hp
        exact exchange_commute_of_commute (hT3 _ hp.1) (hT3 _ hp.2)
      rw [h2]; simp

theorem isLocalSum_iterate_adj (h4 : 4 ≤ L) (hg : 0 ≤ g) (j : Site L) (n : ℕ) :
    IsLocalSum j n (n.factorial * (4 * (1 + g)) ^ n / 2) ((adj (hamiltonian L g))^[n] (spin 2 j)) := by
  induction n with
  | zero => simpa using isLocalSum_spin j
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := ih.adj h4 hg
    have h1 : 4 * (1 + g) * (n + 1) * (n.factorial * (4 * (1 + g)) ^ n / 2) =
        (n + 1).factorial * (4 * (1 + g)) ^ (n + 1) / 2 := by
      rw [Nat.factorial_succ]; push_cast; ring
    rwa [h1] at h

/-- The commutators of a local sum with all spins. -/
theorem IsLocalSum.sum_commutator_le (g : ℝ) {j : Site L} {m : ℕ} {c : ℝ} {X : Op (Site L)}
    (h : IsLocalSum j m c X) (u : Site L → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) :
    ‖∑ i, u i * groundMean (hamiltonian L g) (spin 2 i * X - X * spin 2 i)‖ ≤ (m + 1) * c := by
  classical
  obtain ⟨ι, hι, Y, T, hX, hc, hT⟩ := h
  have h1 (i : Site L) : groundMean (hamiltonian L g) (spin 2 i * X - X * spin 2 i) =
      ∑ k, groundMean (hamiltonian L g) (spin 2 i * Y k - Y k * spin 2 i) := by
    rw [hX, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib, groundMean_sum]
  have h2 (k : ι) (i : Site L) : ‖u i * groundMean (hamiltonian L g) (spin 2 i * Y k - Y k * spin 2 i)‖ ≤
      if i ∈ T k then ‖Y k‖ else 0 := by
    split_ifs with hi
    · rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hu i)).trans ?_
      refine (norm_groundMean_le_opNorm (hamiltonian_isHermitian g) _).trans ?_
      have h3 := norm_spin_le 2 i
      have h5 := norm_mul_le (spin 2 i) (Y k)
      have h6 := norm_mul_le (Y k) (spin 2 i)
      have h7 := norm_sub_le (spin 2 i * Y k) (Y k * spin 2 i)
      nlinarith [norm_nonneg (Y k)]
    · rw [(hT k).2.2 i hi 2, sub_self, groundMean_zero]; simp
  calc _ = ‖∑ k, ∑ i, u i * groundMean (hamiltonian L g) (spin 2 i * Y k - Y k * spin 2 i)‖ := by
        rw [Finset.sum_comm]
        simp only [h1, Finset.mul_sum]
    _ ≤ ∑ k, ∑ i, ‖u i * groundMean (hamiltonian L g) (spin 2 i * Y k - Y k * spin 2 i)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_sum_le _ _)
    _ ≤ ∑ k, (m + 1) * ‖Y k‖ := by
        refine Finset.sum_le_sum fun k _ => (Finset.sum_le_sum fun i _ => h2 k i).trans ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast (hT k).1
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hc (by positivity)

/-- A local sum commutes with the spins that are not near. -/
theorem IsLocalSum.commutator_eq_zero {j i : Site L} {m : ℕ} {c : ℝ} {X : Op (Site L)}
    (h : IsLocalSum j m c X) (hi : ¬ Near j m i) : spin 2 i * X - X * spin 2 i = 0 := by
  obtain ⟨ι, hι, Y, T, hX, hc, hT⟩ := h
  rw [hX, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [(hT k).2.2 i (fun h => hi ((hT k).2.1 i h)) 2, sub_self]

end Locality

/-! ### The powers of the excitation energy -/

theorem excitation_pow (g : ℝ) {n : ℕ} (hn : n ≠ 0) : excitation L g (fun ω => ω ^ n) =
    (hamiltonian L g - (groundEnergy (hamiltonian L g) : ℂ) • 1) ^ n := by
  have hH : IsSelfAdjoint (hamiltonian L g) := hamiltonian_isHermitian g
  have h1 : (fun E : ℝ => if E = groundEnergy (hamiltonian L g) then 0 else
      (E - groundEnergy (hamiltonian L g)) ^ n) = fun E => (E - groundEnergy (hamiltonian L g)) ^ n := by
    funext E
    split_ifs with h
    · rw [h, sub_self, zero_pow hn]
    · rfl
  rw [excitation, h1, cfc_pow (fun E : ℝ => E - groundEnergy (hamiltonian L g)) n (hamiltonian L g),
    cfc_sub (fun E : ℝ => E) (fun _ : ℝ => groundEnergy (hamiltonian L g)) (hamiltonian L g), cfc_id' ℝ (hamiltonian L g),
    cfc_const _ (hamiltonian L g)]
  congr 2
  rw [Algebra.algebraMap_eq_smul_one]
  ext x y
  simp [Matrix.smul_apply]

theorem excitation_pow_zero (g : ℝ) :
    excitation L g (fun ω => ω ^ 0) = 1 - groundProj (hamiltonian L g) := by
  have hH : IsSelfAdjoint (hamiltonian L g) := hamiltonian_isHermitian g
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ (hamiltonian L g)) :=
    (Matrix.finite_real_spectrum).continuousOn f
  have h1 : (fun E : ℝ => if E = groundEnergy (hamiltonian L g) then 0 else
      (E - groundEnergy (hamiltonian L g)) ^ 0) =
      fun E => (1 : ℝ) - (if E = groundEnergy (hamiltonian L g) then 1 else 0) := by
    funext E
    split_ifs with h <;> simp
  rw [excitation, h1, cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun E : ℝ => if E = groundEnergy (hamiltonian L g) then 1 else 0)
    (hamiltonian L g) (hc _) (hc _), cfc_const_one ℝ (hamiltonian L g)]
  rfl

/-- For odd `n` the correlation is a mean of a commutator. -/
theorem siteCorr_odd (g : ℝ) {n : ℕ} (hn : Odd n) (d : Site L) : siteCorr g (fun ω => ω ^ n) d =
    (1 / 2) * groundMean (hamiltonian L g) (spin 2 d * (adj (hamiltonian L g))^[n] (spin 2 0) -
      (adj (hamiltonian L g))^[n] (spin 2 0) * spin 2 d) := by
  have hH := hamiltonian_isHermitian (L := L) g
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have h1 : groundMean (hamiltonian L g) (spin 2 d * (adj (hamiltonian L g))^[n] (spin 2 0)) =
      siteCorr g (fun ω => ω ^ n) d := by
    rw [← groundMean_mul_pow_mul hH, ← excitation_pow g hn0, siteCorr_sub, zero_sub, siteCorr_neg]
  have h2 : groundMean (hamiltonian L g) ((adj (hamiltonian L g))^[n] (spin 2 0) * spin 2 d) =
      -siteCorr g (fun ω => ω ^ n) d := by
    rw [groundMean_iterate_adj_mul hH, ← excitation_pow g hn0, hn.neg_one_pow, siteCorr]
    ring
  rw [groundMean_sub, h1, h2]
  ring

/-- For odd `n` the correlation vanishes beyond `n` steps. -/
theorem siteCorr_odd_eq_zero (h4 : 4 ≤ L) (hg : 0 ≤ g) {n : ℕ} (hn : Odd n) {d : Site L} (hd : ¬ Near 0 n d) :
    siteCorr g (fun ω => ω ^ n) d = 0 := by
  rw [siteCorr_odd g hn, (isLocalSum_iterate_adj h4 hg 0 n).commutator_eq_zero hd, groundMean_zero, mul_zero]

theorem moment_odd_le_momentBound (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) {n : ℕ} (hn : Odd n) (q : Site L) :
    moment g n q ≤ momentBound g n := by
  have h1 := spectralIntegral_eq_site_sum hL g (fun ω => ω ^ n) q
  have h2 := (isLocalSum_iterate_adj h4 hg (0 : Site L) n).sum_commutator_le g
    (fun d => planeWave q d * stag d) (fun d => by
      rw [norm_mul, norm_planeWave, Complex.norm_real, Real.norm_eq_abs, abs_stag, one_mul])
  have h3 : ((moment g n q : ℝ) : ℂ) = (1 / 2) * ∑ d : Site L, planeWave q d * stag d *
      groundMean (hamiltonian L g) (spin 2 d * (adj (hamiltonian L g))^[n] (spin 2 0) -
        (adj (hamiltonian L g))^[n] (spin 2 0) * spin 2 d) := by
    rw [moment, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [siteCorr_odd g hn]
    ring
  have h5 : |moment g n q| ≤ 1 / 2 * ((n + 1) * (n.factorial * (4 * (1 + g)) ^ n / 2)) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h3, norm_mul]
    have h6 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [h6]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  refine (le_abs_self _).trans (h5.trans (le_of_eq ?_))
  rw [momentBound, Nat.factorial_succ]
  push_cast
  ring

theorem momentBound_mono (hg : 0 ≤ g) (hgb : g ≤ b) (n : ℕ) : momentBound g n ≤ momentBound b n := by
  unfold momentBound
  gcongr

theorem momentBound_nonneg (hb : 0 ≤ b) (n : ℕ) : 0 ≤ momentBound b n := by
  unfold momentBound
  positivity

end Moments

/-- The odd moments are bounded uniformly in `L` and `k`, by counting commutators. -/
theorem moment_odd_le (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hgb : g ≤ b) (hb : b ≤ 1 / 2) {n : ℕ}
    (hn : n = 1 ∨ n = 3 ∨ n = 5) (q : Site L) : moment g n q ≤ momentBound b n := by
  have h : Odd n := by rcases hn with rfl | rfl | rfl <;> decide
  exact (moment_odd_le_momentBound hL h4 hg h q).trans (momentBound_mono hg hgb n)

namespace Moments

/-! ### Zero mean of the spins -/

/-- The mean of every spin vanishes in the unique singlet. -/
theorem groundMean_spin (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) (a : Fin 3) (i : Site L) :
    groundMean (hamiltonian L g) (spin a i) = 0 := by
  have hH := hamiltonian_isHermitian (L := L) g
  have h1 (j : Site L) : groundMean (hamiltonian L g) (spin a j) = groundMean (hamiltonian L g) (spin a i) := by
    have h := groundMean_conj (permOp_unitary (Equiv.addRight (j - i))).1 (hamiltonian_translation g (j - i)) hH
      (spin a i)
    rw [permOp_spin] at h
    simpa using h
  have h2 : totalSpin a * groundProj (hamiltonian L g) = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    simpa using (theorem_1_1_unique_ground_state_proof hL h4 hg hg').2.1 _ (groundProj_mulVec_mem hH v) a
  have h3 : groundMean (hamiltonian L g) (totalSpin a) = 0 := by
    rw [groundMean, Matrix.trace_mul_comm, h2]; simp
  rw [totalSpin, groundMean_sum, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const, nsmul_eq_mul] at h3
  refine (mul_eq_zero.1 h3).resolve_left ?_
  exact_mod_cast (Finset.card_pos.2 ⟨i, mem_univ i⟩).ne'

/-- For `n = 0` the ground states do not contribute. -/
theorem siteCorr_pow_zero (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) (d : Site L) :
    siteCorr g (fun ω => ω ^ 0) d = groundMean (hamiltonian L g) (spin 2 0 * spin 2 d) := by
  have hH := hamiltonian_isHermitian (L := L) g
  have h1 : groundMean (hamiltonian L g) (spin 2 0 * groundProj (hamiltonian L g) * spin 2 d) = 0 := by
    have h2 := groundProj_mul_mul_groundProj hH (theorem_1_1_unique_ground_state_proof hL h4 hg hg').1 (spin 2 0)
    rw [groundMean_spin hL h4 hg hg', zero_smul] at h2
    rw [groundMean, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]
    simp
  rw [siteCorr, excitation_pow_zero, Matrix.mul_sub, Matrix.sub_mul, groundMean_sub, h1, sub_zero, Matrix.mul_one]

end Moments

/-- The mean over the momenta of `m_0` is `1/4`. -/
theorem zoneMean_moment_zero (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) :
    zoneMean (L := L) Set.univ (fun q => moment g 0 q) = 1 / 4 := by
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have h1 : ((zoneMean (L := L) Set.univ (fun q => moment g 0 q) : ℝ) : ℂ) = 1 / 4 := by
    simp only [zoneMean, Set.mem_univ, ite_true]
    push_cast
    simp only [moment, spectralIntegral_eq_site_sum hL g]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.sum_mul, sum_planeWave, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [siteCorr_pow_zero hL h4 hg hg', spin_sq, groundMean_smul, groundMean_one (hamiltonian_isHermitian g), stag_zero]
    push_cast
    field_simp
  have h2 : (((1 / 4 : ℝ)) : ℂ) = 1 / 4 := by push_cast; rfl
  exact_mod_cast h1.trans h2.symm

namespace Moments

section Generic
variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Products of two components at one site -/

theorem spin_two_zero (i : V) : spin 2 i * spin 0 i = (I / 2) • spin 1 i := spin_mul_cyclic 2 i

theorem spin_zero_two (i : V) : spin 0 i * spin 2 i = (-(I / 2)) • spin 1 i := by
  rw [spin_anticommute (by decide), spin_two_zero, neg_smul]

theorem spin_one_two (i : V) : spin 1 i * spin 2 i = (I / 2) • spin 0 i := spin_mul_cyclic 1 i

theorem spin_two_one (i : V) : spin 2 i * spin 1 i = (-(I / 2)) • spin 0 i := by
  rw [spin_anticommute (by decide), spin_one_two, neg_smul]

theorem spin_zero_one (i : V) : spin 0 i * spin 1 i = (I / 2) • spin 2 i := spin_mul_cyclic 0 i

theorem spin_one_zero (i : V) : spin 1 i * spin 0 i = (-(I / 2)) • spin 2 i := by
  rw [spin_anticommute (by decide), spin_zero_one, neg_smul]

/-- The spin current `i (S_i^x S_j^y - S_i^y S_j^x)` of a pair. -/
@[expose] noncomputable def current (i j : V) : Op V := I • (spin 0 i * spin 1 j) - I • (spin 1 i * spin 0 j)

theorem exchange_commutator_left {i j : V} (hij : i ≠ j) :
    exchange i j * spin 2 i - spin 2 i * exchange i j = current i j := by
  have e (c : Fin 3) : spin c i * spin c j * spin 2 i = (spin c i * spin 2 i) * spin c j := by
    rw [Matrix.mul_assoc, spin_commute hij.symm, ← Matrix.mul_assoc]
  have e' (c : Fin 3) : spin 2 i * (spin c i * spin c j) = (spin 2 i * spin c i) * spin c j :=
    (Matrix.mul_assoc _ _ _).symm
  rw [exchange, Fin.sum_univ_three, current]
  simp only [Matrix.add_mul, Matrix.mul_add, e, e', spin_two_zero, spin_zero_two, spin_one_two, spin_two_one,
    Matrix.smul_mul]
  module

theorem exchange_commutator_right {i j : V} (hij : i ≠ j) :
    exchange i j * spin 2 j - spin 2 j * exchange i j = -current i j := by
  have e (c : Fin 3) : spin c i * spin c j * spin 2 j = spin c i * (spin c j * spin 2 j) := Matrix.mul_assoc _ _ _
  have e' (c : Fin 3) : spin 2 j * (spin c i * spin c j) = spin c i * (spin 2 j * spin c j) := by
    rw [← Matrix.mul_assoc, spin_commute hij.symm, Matrix.mul_assoc]
  rw [exchange, Fin.sum_univ_three, current]
  simp only [Matrix.add_mul, Matrix.mul_add, e, e', spin_two_zero, spin_zero_two, spin_one_two, spin_two_one,
    Matrix.mul_smul]
  module

theorem current_commutator_left {i j : V} (hij : i ≠ j) :
    spin 2 i * current i j - current i j * spin 2 i = -(spin 0 i * spin 0 j + spin 1 i * spin 1 j) := by
  have e (a c : Fin 3) : spin a i * spin c j * spin 2 i = (spin a i * spin 2 i) * spin c j := by
    rw [Matrix.mul_assoc, spin_commute hij.symm, ← Matrix.mul_assoc]
  have e' (a c : Fin 3) : spin 2 i * (spin a i * spin c j) = (spin 2 i * spin a i) * spin c j :=
    (Matrix.mul_assoc _ _ _).symm
  rw [current]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, e, e', spin_two_zero, spin_zero_two,
    spin_one_two, spin_two_one, smul_smul, mul_neg, ← mul_div_assoc, I_mul_I]
  module

theorem current_commutator_right {i j : V} (hij : i ≠ j) :
    spin 2 j * current i j - current i j * spin 2 j = spin 0 i * spin 0 j + spin 1 i * spin 1 j := by
  have e (a c : Fin 3) : spin a i * spin c j * spin 2 j = spin a i * (spin c j * spin 2 j) := Matrix.mul_assoc _ _ _
  have e' (a c : Fin 3) : spin 2 j * (spin a i * spin c j) = spin a i * (spin 2 j * spin c j) := by
    rw [← Matrix.mul_assoc, spin_commute hij.symm, Matrix.mul_assoc]
  rw [current]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, e, e', spin_two_zero, spin_zero_two,
    spin_one_two, spin_two_one, smul_smul, mul_neg, ← mul_div_assoc, I_mul_I]
  module

theorem current_commutator_other {i j k : V} (hi : k ≠ i) (hj : k ≠ j) :
    spin 2 k * current i j - current i j * spin 2 k = 0 := by
  have e (a c : Fin 3) : spin a i * spin c j * spin 2 k = spin 2 k * (spin a i * spin c j) := by
    rw [Matrix.mul_assoc, spin_commute hj.symm, ← Matrix.mul_assoc, spin_commute hi.symm, Matrix.mul_assoc]
  rw [current]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, e, sub_self]

/-- A central spin with the sum `T` of some other spins: `(S · T)² = T²/4 - (S · T)/2`. -/
theorem central_sq {κ : Type*} [Fintype κ] [DecidableEq κ] {c : V} {v : κ → V} (hv : Function.Injective v)
    (hc : ∀ k, v k ≠ c) : (∑ k, exchange c (v k)) * (∑ k, exchange c (v k)) =
      (1 / 4 : ℂ) • ∑ k, ∑ l, exchange (v k) (v l) - (1 / 2 : ℂ) • ∑ k, exchange c (v k) := by
  set t : Fin 3 → Op V := fun a => ∑ k, spin a (v k) with ht
  have h1 : ∑ k, exchange c (v k) = ∑ a, spin a c * t a := by
    simp only [exchange, ht, Matrix.mul_sum]
    exact Finset.sum_comm
  have h2 : ∑ k, ∑ l, exchange (v k) (v l) = ∑ a, t a * t a := by
    simp only [exchange, ht, Matrix.mul_sum, Matrix.sum_mul]
    calc _ = ∑ k, ∑ a, ∑ l, spin a (v k) * spin a (v l) := Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ a, ∑ k, ∑ l, spin a (v k) * spin a (v l) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h3 (a d : Fin 3) : t a * spin d c = spin d c * t a := by
    simp only [ht, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun k _ => spin_commute (hc k) a d
  have h4 (a : Fin 3) : t a * t (a + 1) - t (a + 1) * t a = I • t (a + 2) := by
    have h5 (k l : κ) : spin a (v k) * spin (a + 1) (v l) - spin (a + 1) (v l) * spin a (v k) =
        if l = k then I • spin (a + 2) (v k) else 0 := by
      split_ifs with h
      · subst h
        have h6 : spin (a + 1) (v l) * spin a (v l) = -(spin a (v l) * spin (a + 1) (v l)) :=
          spin_anticommute (by fin_cases a <;> decide) _
        rw [h6, spin_mul_cyclic]
        module
      · rw [spin_commute (fun h' => h (hv h').symm), sub_self]
    calc t a * t (a + 1) - t (a + 1) * t a = ∑ k, ∑ l, (spin a (v k) * spin (a + 1) (v l) -
          spin (a + 1) (v l) * spin a (v k)) := by
          simp only [ht, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_comm
      _ = _ := by
          simp only [h5, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ht, Finset.smul_sum]
  have h01 : t 0 * t 1 - t 1 * t 0 = I • t 2 := h4 0
  have h12 : t 1 * t 2 - t 2 * t 1 = I • t 0 := h4 1
  have h20 : t 2 * t 0 - t 0 * t 2 = I • t 1 := h4 2
  have h7 (a d : Fin 3) : spin a c * t a * (spin d c * t d) = (spin a c * spin d c) * (t a * t d) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (t a), h3, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h1, h2]
  simp only [Fin.sum_univ_three, Matrix.add_mul, Matrix.mul_add, h7, spin_sq, spin_two_zero, spin_zero_two,
    spin_one_two, spin_two_one, spin_zero_one, spin_one_zero, Matrix.smul_mul, Matrix.one_mul]
  have k2 : spin 2 c * (t 0 * t 1) = spin 2 c * (t 1 * t 0) + I • (spin 2 c * t 2) := by
    rw [← Matrix.mul_smul, ← h01, ← Matrix.mul_add]; congr 1; abel
  have k0 : spin 0 c * (t 1 * t 2) = spin 0 c * (t 2 * t 1) + I • (spin 0 c * t 0) := by
    rw [← Matrix.mul_smul, ← h12, ← Matrix.mul_add]; congr 1; abel
  have k1 : spin 1 c * (t 2 * t 0) = spin 1 c * (t 0 * t 2) + I • (spin 1 c * t 1) := by
    rw [← Matrix.mul_smul, ← h20, ← Matrix.mul_add]; congr 1; abel
  rw [k0, k1, k2]
  simp only [smul_add, smul_smul, div_mul_eq_mul_div, I_mul_I]
  module

end Generic

/-! ### The lower bound of the neighbor correlations -/

open scoped Matrix.Norms.L2Operator in
theorem groundMean_exchange_le (g : ℝ) {i j : Site L} (hij : i ≠ j) :
    (groundMean (hamiltonian L g) (exchange i j)).re ≤ 1 / 4 := by
  have hH := hamiltonian_isHermitian (L := L) g
  have h1 : ‖groundMean (hamiltonian L g) (permOp (Equiv.swap i j))‖ ≤ 1 :=
    (norm_groundMean_le_opNorm hH _).trans (norm_le_one_of_unitary (permOp_unitary _).2)
  have h2 := (Complex.re_le_norm _).trans h1
  rw [exchange_eq_swap hij, groundMean_sub, groundMean_smul, groundMean_smul, groundMean_one hH,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl,
    Complex.sub_re, Complex.re_ofReal_mul, mul_one, Complex.ofReal_re]
  linarith

theorem groundMean_exchange_self (g : ℝ) (i : Site L) :
    (groundMean (hamiltonian L g) (exchange i i)).re = 3 / 4 := by
  have h : exchange i i = (3 / 4 : ℂ) • (1 : Op (Site L)) := by
    simp only [exchange, spin_sq, Fin.sum_univ_three]
    module
  rw [h, groundMean_smul, groundMean_one (hamiltonian_isHermitian g),
    show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; rfl, mul_one, Complex.ofReal_re]

theorem groundMean_exchange (g : ℝ) (i j : Site L) :
    groundMean (hamiltonian L g) (exchange i j) = 3 * groundMean (hamiltonian L g) (spin 2 i * spin 2 j) := by
  rw [exchange, groundMean_sum, Fin.sum_univ_three, groundMean_axis g 0 2, groundMean_axis g 1 2]
  ring

/-- A central spin with four equivalent partners has a correlation of at least `-1/8` with each of them. -/
theorem corr_ge_of_four (g : ℝ) {v : Fin 4 → Site L} (hv : Function.Injective v) (h0 : ∀ k, v k ≠ 0) {c : ℝ}
    (hc : ∀ k, (groundMean (hamiltonian L g) (spin 2 0 * spin 2 (v k))).re = c) : -(1 / 8) ≤ c := by
  have hH := hamiltonian_isHermitian (L := L) g
  have hD : (∑ k, exchange 0 (v k)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => (exchange_isHermitian 0 (v k)).eq
  have h1 : (groundMean (hamiltonian L g) (∑ k, exchange 0 (v k))).re = 12 * c := by
    rw [groundMean_sum, Complex.re_sum]
    have h (k : Fin 4) : (groundMean (hamiltonian L g) (exchange 0 (v k))).re = 3 * c := by
      rw [groundMean_exchange, ← hc k, show (3 : ℂ) = ((3 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have h2 := groundMean_sq_le hH hD
  have h3 : (groundMean (hamiltonian L g) (∑ k, ∑ l, exchange (v k) (v l))).re ≤ 6 := by
    simp only [groundMean_sum, Complex.re_sum]
    calc _ ≤ ∑ k : Fin 4, ∑ l : Fin 4, (if l = k then (3 / 4 : ℝ) else 1 / 4) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          split_ifs with h
          · rw [h, groundMean_exchange_self]
          · exact groundMean_exchange_le g fun h' => h (hv h').symm
      _ = 6 := by simp only [Fin.sum_univ_four]; norm_num [Fin.ext_iff]
  rw [central_sq hv h0, groundMean_sub, groundMean_smul, groundMean_smul,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl,
    Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h1] at h2
  nlinarith

theorem spinCorr_neg_fst (g : ℝ) (d : Site L) : groundMean (hamiltonian L g) (spin 2 0 * spin 2 (-d.1, d.2)) =
    groundMean (hamiltonian L g) (spin 2 0 * spin 2 d) := by
  have h := groundMean_perm (hamiltonian_reflection (L := L) g) (G := 1) (by simp) 2 2 0 d
  have h0 : ((Equiv.neg (ZMod L)).prodCongr (Equiv.refl (ZMod L))) (0 : Site L) = 0 := by
    ext <;> simp
  rw [h0, Matrix.mul_one] at h
  exact h

theorem spinCorr_swap (g : ℝ) (d : Site L) : groundMean (hamiltonian L g) (spin 2 0 * spin 2 (d.2, d.1)) =
    groundMean (hamiltonian L g) (spin 2 0 * spin 2 d) := by
  have h := groundMean_perm (hamiltonian_swap (L := L) g) (G := 1) (by simp) 2 2 0 d
  rw [Matrix.mul_one, Matrix.mul_one] at h
  exact h

theorem spinCorr_neg_snd (g : ℝ) (d : Site L) : groundMean (hamiltonian L g) (spin 2 0 * spin 2 (d.1, -d.2)) =
    groundMean (hamiltonian L g) (spin 2 0 * spin 2 d) := by
  rw [← spinCorr_swap g (d.1, -d.2), ← spinCorr_swap g d]
  exact spinCorr_neg_fst g (d.2, d.1)

omit [NeZero L] in
/-- A symmetric function on the sites, which is at least `-1/8` if it has the same value at four different sites, is at
least `-1/8` at the neighbors of either kind. -/
theorem ge_bondDir_of_symm (h4 : 4 ≤ L) (C : Site L → ℝ) (h1 : ∀ x y, C (-x, y) = C (x, y))
    (h2 : ∀ x y, C (x, -y) = C (x, y)) (h3 : C (0, 1) = C (1, 0))
    (h : ∀ v : Fin 4 → Site L, Function.Injective v → (∀ k, v k ≠ 0) → ∀ c, (∀ k, C (v k) = c) → -(1 / 8) ≤ c)
    (e : Fin 4) : -(1 / 8) ≤ C (bondDir L e) := by
  have hL1 : Fact (1 < L) := ⟨by omega⟩
  have k1 : (1 : ZMod L) ≠ 0 := one_ne_zero
  have k2 : (1 : ZMod L) ≠ -1 := by
    intro h
    have h3 : ((2 : ℕ) : ZMod L) = 0 := by push_cast; linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h3
    exact absurd (Nat.le_of_dvd (by norm_num) h3) (by omega)
  have k3 : (-1 : ZMod L) ≠ 1 := k2.symm
  have hN : -(1 / 8) ≤ C (1, 0) := by
    refine h ![(1, 0), (-1, 0), (0, 1), (0, -1)] ?_ ?_ _ ?_
    · intro k l hkl
      fin_cases k <;> fin_cases l <;> simp [k2, k3] at hkl ⊢
    · intro k
      fin_cases k <;> simp
    · intro k
      fin_cases k <;> simp [h1, h2, h3]
  have hD : -(1 / 8) ≤ C (1, 1) := by
    refine h ![(1, 1), (1, -1), (-1, 1), (-1, -1)] ?_ ?_ _ ?_
    · intro k l hkl
      fin_cases k <;> fin_cases l <;> simp [k2, k3] at hkl ⊢
    · intro k
      fin_cases k <;> simp
    · intro k
      fin_cases k <;> simp [h1, h2]
  fin_cases e
  · simpa [bondDir] using hN
  · simpa [bondDir, h3] using hN
  · simpa [bondDir] using hD
  · simpa [bondDir, h2] using hD

/-- The correlations of the neighbors of either kind are at least `-1/8`. -/
theorem bondCorr_ge (h4 : 4 ≤ L) (g : ℝ) (e : Fin 4) :
    -(1 / 8) ≤ (groundMean (hamiltonian L g) (spin 2 0 * spin 2 (bondDir L e))).re :=
  ge_bondDir_of_symm h4 (fun d => (groundMean (hamiltonian L g) (spin 2 0 * spin 2 d)).re)
    (fun x y => congrArg Complex.re (spinCorr_neg_fst g (x, y)))
    (fun x y => congrArg Complex.re (spinCorr_neg_snd g (x, y)))
    (congrArg Complex.re (spinCorr_swap g (1, 0)))
    (fun _ hv h0 _ hc => corr_ge_of_four g hv h0 hc) e

/-! ### The first moment -/

theorem sum_current_commutator (g : ℝ) (u : Site L → ℂ) {i j : Site L} (hij : i ≠ j) :
    ∑ d, u d * groundMean (hamiltonian L g) (spin 2 d * current i j - current i j * spin 2 d) =
      (u j - u i) * (2 * groundMean (hamiltonian L g) (spin 2 0 * spin 2 (j - i))) := by
  have h1 (a : Fin 3) : groundMean (hamiltonian L g) (spin a i * spin a j) =
      groundMean (hamiltonian L g) (spin 2 0 * spin 2 (j - i)) := by
    rw [← groundMean_spin_spin_symm g a 2 0 (j - i) i]
    simp
  have h2 (d : Site L) : u d * groundMean (hamiltonian L g) (spin 2 d * current i j - current i j * spin 2 d) =
      (if d = j then u j * (2 * groundMean (hamiltonian L g) (spin 2 0 * spin 2 (j - i))) else 0) -
      (if d = i then u i * (2 * groundMean (hamiltonian L g) (spin 2 0 * spin 2 (j - i))) else 0) := by
    by_cases hi : d = i
    · subst hi
      rw [current_commutator_left hij, ite_eq_right hij, ite_eq_left rfl, groundMean_neg, groundMean_add, h1, h1]
      ring
    · by_cases hj : d = j
      · subst hj
        rw [current_commutator_right hij, ite_eq_right hi, ite_eq_left rfl, groundMean_add, h1, h1]
        ring
      · rw [current_commutator_other hi hj, ite_eq_right hi, ite_eq_right hj, groundMean_zero]
        ring
  simp only [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The first moment as a sum over the four directions. -/
theorem moment_one_eq (hL : Even L) (h4 : 4 ≤ L) (g : ℝ) (q : Site L) : moment g 1 q =
    ∑ e, bondWeight g e * (2 * (groundMean (hamiltonian L g) (spin 2 0 * spin 2 (bondDir L e))).re *
      (stag (bondDir L e) * (planeWave q (bondDir L e)).re - 1)) := by
  set u : Site L → ℂ := fun d => planeWave q d * stag d with hu
  have h1 := spectralIntegral_eq_site_sum hL g (fun ω => ω ^ 1) q
  have h3 : ((moment g 1 q : ℝ) : ℂ) = (1 / 2) * ∑ d : Site L, u d *
      groundMean (hamiltonian L g) (spin 2 d * adj (hamiltonian L g) (spin 2 0) -
        adj (hamiltonian L g) (spin 2 0) * spin 2 d) := by
    rw [moment, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [siteCorr_odd g odd_one, Function.iterate_one]
    ring
  let W (e : Fin 4) (i : Site L) : Op (Site L) :=
    exchange i (i + bondDir L e) * spin 2 0 - spin 2 0 * exchange i (i + bondDir L e)
  have h5 : adj (hamiltonian L g) (spin 2 0) = ∑ e, ∑ i, (bondWeight g e : ℂ) • W e i := by
    rw [adj, hamiltonian_eq_sum_bonds]
    simp only [Matrix.sum_mul, Matrix.mul_sum, W, smul_sub, Finset.sum_sub_distrib, Matrix.smul_mul,
      Matrix.mul_smul]
  have h6 (e : Fin 4) (i : Site L) :
      ∑ d, u d * groundMean (hamiltonian L g) (spin 2 d * W e i - W e i * spin 2 d) =
      (if i = 0 then (u (bondDir L e) - u 0) *
          (2 * groundMean (hamiltonian L g) (spin 2 0 * spin 2 (bondDir L e))) else 0) +
        (if i = -bondDir L e then (u (-bondDir L e) - u 0) *
          (2 * groundMean (hamiltonian L g) (spin 2 0 * spin 2 (bondDir L e))) else 0) := by
    have he := bondDir_ne_zero h4 e
    by_cases hi : i = 0
    · subst hi
      have hW : W e 0 = current 0 (bondDir L e) := by
        simp only [W, zero_add]
        exact exchange_commutator_left he.symm
      rw [hW, sum_current_commutator g u he.symm, ite_eq_left rfl, ite_eq_right (by simpa using he), sub_zero, add_zero]
    · by_cases hi' : i = -bondDir L e
      · subst hi'
        have hW : W e (-bondDir L e) = -current (-bondDir L e) 0 := by
          simp only [W, neg_add_cancel]
          exact exchange_commutator_right hi
        have h := sum_current_commutator g u hi
        rw [zero_sub, neg_neg] at h
        rw [ite_eq_right hi, ite_eq_left rfl, zero_add, hW]
        simp only [Matrix.neg_mul, ← neg_sub', groundMean_neg, mul_neg, Finset.sum_neg_distrib]
        rw [h]
        ring
      · have hW : W e i = 0 := by
          simp only [W]
          rw [exchange_commute_spin (Ne.symm hi) (fun h => hi' (eq_neg_of_add_eq_zero_left h.symm)), sub_self]
        rw [ite_eq_right hi, ite_eq_right hi', hW]
        simp [groundMean_zero]
  have h7 : ∑ d : Site L, u d * groundMean (hamiltonian L g) (spin 2 d * adj (hamiltonian L g) (spin 2 0) -
        adj (hamiltonian L g) (spin 2 0) * spin 2 d) = ∑ e, (bondWeight g e : ℂ) * ∑ i, ∑ d,
        u d * groundMean (hamiltonian L g) (spin 2 d * W e i - W e i * spin 2 d) := by
    rw [h5]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_sub_distrib,
      ← smul_sub, groundMean_sum, groundMean_smul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  have h8 : ((moment g 1 q : ℝ) : ℂ) = ∑ e, (bondWeight g e : ℂ) *
      (groundMean (hamiltonian L g) (spin 2 0 * spin 2 (bondDir L e)) *
        (stag (bondDir L e) * (planeWave q (bondDir L e) + star (planeWave q (bondDir L e))) - 2)) := by
    rw [h3, h7, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [h6, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [hu, stag_neg hL, stag_zero, planeWave_zero_right, star_planeWave]
    push_cast
    ring
  have h9 (e : Fin 4) : groundMean (hamiltonian L g) (spin 2 0 * spin 2 (bondDir L e)) =
      ((groundMean (hamiltonian L g) (spin 2 0 * spin 2 (bondDir L e))).re : ℂ) := by
    refine (Complex.conj_eq_iff_re.1 ?_).symm
    have h := groundMean_conjTranspose (hamiltonian_isHermitian (L := L) g) (spin 2 0 * spin 2 (bondDir L e))
    rw [← Complex.star_def, ← h, Matrix.conjTranspose_mul, (spin_isHermitian 2 _).eq, (spin_isHermitian 2 _).eq,
      spin_commute (bondDir_ne_zero h4 e)]
  have h10 : ((moment g 1 q : ℝ) : ℂ) = ((∑ e, bondWeight g e *
      (2 * (groundMean (hamiltonian L g) (spin 2 0 * spin 2 (bondDir L e))).re *
      (stag (bondDir L e) * (planeWave q (bondDir L e)).re - 1)) : ℝ) : ℂ) := by
    rw [h8]
    push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Complex.star_def, Complex.add_conj, ← h9]
    push_cast
    ring
  exact_mod_cast h10

theorem planeWave_re_intCast (q : Site L) (z : ℤ × ℤ) :
    (planeWave q ((z.1 : ZMod L), (z.2 : ZMod L))).re = Real.cos ((angle q).1 * z.1 + (angle q).2 * z.2) := by
  rw [planeWave_intCast, show I * ((angle q).1 * z.1 + (angle q).2 * z.2 : ℂ) =
    (((angle q).1 * z.1 + (angle q).2 * z.2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

omit [NeZero L] in
theorem stag_one_zero (h4 : 4 ≤ L) : stag ((1, 0) : Site L) = -1 := by
  have hL1 : Fact (1 < L) := ⟨by omega⟩
  simp [stag, ZMod.val_one]

omit [NeZero L] in
theorem stag_zero_one (h4 : 4 ≤ L) : stag ((0, 1) : Site L) = -1 := by
  have hL1 : Fact (1 < L) := ⟨by omega⟩
  simp [stag, ZMod.val_one]

end Moments

/-- The first moment, from the double commutator and `ω(S_0 · S_j) ≥ -3/8` for the neighbors of either kind. -/
theorem moment_one_le (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) (q : Site L) : moment g 1 q ≤ 1 := by
  have hs0 := stag_one_zero h4
  have hs1 := stag_zero_one h4
  have hs2 : stag ((1, 1) : Site L) = 1 := by
    have h := stag_add hL ((1, 0) : Site L) (0, 1)
    rw [hs0, hs1] at h
    simpa using h
  have hs3 : stag ((1, -1) : Site L) = 1 := by
    have h := stag_add hL ((1, 0) : Site L) (-(0, 1))
    rw [stag_neg hL, hs0, hs1] at h
    simpa using h
  have hp0 := planeWave_re_intCast q (1, 0)
  have hp1 := planeWave_re_intCast q (0, 1)
  have hp2 := planeWave_re_intCast q (1, 1)
  have hp3 := planeWave_re_intCast q (1, -1)
  simp only [Int.cast_one, Int.cast_zero, Int.cast_neg, mul_one, mul_zero, add_zero, zero_add, mul_neg] at hp0 hp1 hp2 hp3
  rw [Real.cos_add] at hp2 hp3
  rw [Real.cos_neg, Real.sin_neg] at hp3
  have hc (e : Fin 4) := bondCorr_ge h4 g e
  have key (c s : ℝ) (h1 : -(1 / 8) ≤ c) (h2 : s ≤ 1) : 2 * c * (s - 1) ≤ (1 - s) / 4 := by nlinarith
  have c1 := Real.cos_le_one (angle q).1
  have c2 := Real.cos_le_one (angle q).2
  have c1' := Real.neg_one_le_cos (angle q).1
  have c2' := Real.neg_one_le_cos (angle q).2
  have hb (e : Fin 4) : stag (bondDir L e) * (planeWave q (bondDir L e)).re ≤ 1 := by
    have h1 : |stag (bondDir L e) * (planeWave q (bondDir L e)).re| ≤ 1 := by
      rw [abs_mul, abs_stag, one_mul]
      exact (Complex.abs_re_le_norm _).trans (norm_planeWave _ _).le
    exact (le_abs_self _).trans h1
  rw [moment_one_eq hL h4]
  calc _ ≤ ∑ e, bondWeight g e * ((1 - stag (bondDir L e) * (planeWave q (bondDir L e)).re) / 4) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (key _ _ (hc e) (hb e)) (bondWeight_nonneg hg e)
    _ = (2 + Real.cos (angle q).1 + Real.cos (angle q).2 +
          2 * g * (1 - Real.cos (angle q).1 * Real.cos (angle q).2)) / 4 := by
        simp only [Fin.sum_univ_four, bondWeight, bondDir, Matrix.cons_val]
        rw [hs0, hs1, hs2, hs3, hp0, hp1, hp2, hp3]
        ring
    _ ≤ 1 := by
        have h1 : 0 ≤ 1 - Real.cos (angle q).1 * Real.cos (angle q).2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hg' h1, mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 c2)]

namespace Moments

/-! ### Bounds of the even moments by Cauchy-Schwarz -/

end Moments

theorem moment_two_le (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hgb : g ≤ b) (hb : b ≤ 1 / 2) (q : Site L) :
    moment g 2 q ≤ √(momentBound b 3) := by
  have hH := hamiltonian_isHermitian (L := L) g
  have h := spectralIntegral_cauchy_schwarz hH (fourierMode q) (fun ω => √ω) (fun ω => ω * √ω)
  have e1 : spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => √ω * (ω * √ω)) = moment g 2 q :=
    spectralIntegral_congr hH _ fun ω hω => by
      have := Real.mul_self_sqrt hω.le
      calc √ω * (ω * √ω) = ω * (√ω * √ω) := by ring
        _ = ω ^ 2 := by rw [this]; ring
  have e2 : spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => √ω ^ 2) = moment g 1 q :=
    spectralIntegral_congr hH _ fun ω hω => by rw [Real.sq_sqrt hω.le, pow_one]
  have e3 : spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => (ω * √ω) ^ 2) = moment g 3 q :=
    spectralIntegral_congr hH _ fun ω hω => by rw [mul_pow, Real.sq_sqrt hω.le]; ring
  rw [e1, e2, e3] at h
  have h1 := moment_one_le hL h4 hg (hgb.trans hb) q
  have h3 := moment_odd_le hL h4 hg hgb hb (Or.inr (Or.inl rfl)) q
  exact Real.le_sqrt_of_sq_le (h.trans ((mul_le_of_le_one_left (moment_nonneg g 3 q) h1).trans h3))

theorem moment_four_le (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hgb : g ≤ b) (hb : b ≤ 1 / 2) (q : Site L) :
    moment g 4 q ≤ √(momentBound b 3 * momentBound b 5) := by
  have hH := hamiltonian_isHermitian (L := L) g
  have h := spectralIntegral_cauchy_schwarz hH (fourierMode q) (fun ω => ω * √ω) (fun ω => ω ^ 2 * √ω)
  have e1 : spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => ω * √ω * (ω ^ 2 * √ω)) = moment g 4 q :=
    spectralIntegral_congr hH _ fun ω hω => by
      have := Real.mul_self_sqrt hω.le
      calc ω * √ω * (ω ^ 2 * √ω) = ω ^ 3 * (√ω * √ω) := by ring
        _ = ω ^ 4 := by rw [this]; ring
  have e2 : spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => (ω * √ω) ^ 2) = moment g 3 q :=
    spectralIntegral_congr hH _ fun ω hω => by rw [mul_pow, Real.sq_sqrt hω.le]; ring
  have e3 : spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => (ω ^ 2 * √ω) ^ 2) = moment g 5 q :=
    spectralIntegral_congr hH _ fun ω hω => by rw [mul_pow, Real.sq_sqrt hω.le]; ring
  rw [e1, e2, e3] at h
  have h3 := moment_odd_le hL h4 hg hgb hb (Or.inr (Or.inl rfl)) q
  have h5 := moment_odd_le hL h4 hg hgb hb (Or.inr (Or.inr rfl)) q
  exact Real.le_sqrt_of_sq_le (h.trans (mul_le_mul h3 h5 (moment_nonneg g 5 q)
    (momentBound_nonneg (hg.trans hgb) 3)))

/-- The equal-time weight away from momentum zero, from the infrared bound and the first moment. -/
theorem moment_zero_le (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) (q : Site L)
    (hq : 0 < dispersion g (angle q)) : moment g 0 q ≤ (√(2 * dispersion g (angle q)))⁻¹ := by
  have hH := hamiltonian_isHermitian (L := L) g
  have h := spectralIntegral_cauchy_schwarz hH (fourierMode q) (fun ω => √ω⁻¹) (fun ω => √ω)
  have e1 : spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => √ω⁻¹ * √ω) = moment g 0 q :=
    spectralIntegral_congr hH _ fun ω hω => by
      rw [Real.sqrt_inv, inv_mul_cancel₀ (Real.sqrt_pos.2 hω).ne', pow_zero]
  have e2 : spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => √ω⁻¹ ^ 2) =
      spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => ω⁻¹) :=
    spectralIntegral_congr hH _ fun ω hω => by rw [Real.sq_sqrt (inv_nonneg.2 hω.le)]
  have e3 : spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => √ω ^ 2) = moment g 1 q :=
    spectralIntegral_congr hH _ fun ω hω => by rw [Real.sq_sqrt hω.le, pow_one]
  rw [e1, e2, e3] at h
  have h1 := moment_one_le hL h4 hg hg' q
  have h2 := (theorem_1_1_infrared_bound_proof hL h4 hg hg' q hq).2
  have h3 : spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => ω⁻¹) ≤ (2 * dispersion g (angle q))⁻¹ := by
    have h5 : (2 * dispersion g (angle q))⁻¹ = 1 / dispersion g (angle q) / 2 := by field_simp
    rw [h5]
    linarith
  have h5 : 0 ≤ (2 * dispersion g (angle q))⁻¹ := by positivity
  rw [← Real.sqrt_inv]
  refine Real.le_sqrt_of_sq_le (h.trans ?_)
  calc _ ≤ (2 * dispersion g (angle q))⁻¹ * moment g 1 q := mul_le_mul_of_nonneg_right h3 (moment_nonneg g 1 q)
    _ ≤ _ := mul_le_of_le_one_right h5 h1

namespace Moments

/-! ### Fourier coefficients of the moments -/

theorem mean_planeWave_mul (F : Site L → ℂ) (s : Site L) :
    (1 / (L : ℂ) ^ 2) * ∑ q : Site L, planeWave q s * ∑ d : Site L, planeWave q d * F d = F (-s) := by
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have h1 : ∑ q : Site L, planeWave q s * ∑ d : Site L, planeWave q d * F d =
      ∑ d : Site L, (∑ q : Site L, planeWave q (s + d)) * F d := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun q _ => ?_
    rw [planeWave_add]; ring
  have h2 (d : Site L) : (s + d = 0) = (d = -s) := by
    rw [add_comm, eq_neg_iff_add_eq_zero]
  rw [h1]
  simp only [sum_planeWave, h2, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

theorem cos_mul_cos_eq_planeWave (q : Site L) (l : ℕ × ℕ) :
    ((Real.cos (l.1 * (angle q).1) * Real.cos (l.2 * (angle q).2) : ℝ) : ℂ) = (1 / 4) *
      (planeWave q ((l.1 : ZMod L), (l.2 : ZMod L)) + planeWave q ((l.1 : ZMod L), -(l.2 : ZMod L)) +
        planeWave q (-(l.1 : ZMod L), (l.2 : ZMod L)) + planeWave q (-(l.1 : ZMod L), -(l.2 : ZMod L))) := by
  have h1 := planeWave_intCast q ((l.1 : ℤ), (l.2 : ℤ))
  have h2 := planeWave_intCast q ((l.1 : ℤ), -(l.2 : ℤ))
  have h3 := planeWave_intCast q (-(l.1 : ℤ), (l.2 : ℤ))
  have h5 := planeWave_intCast q (-(l.1 : ℤ), -(l.2 : ℤ))
  simp only [Int.cast_neg, Int.cast_natCast] at h1 h2 h3 h5
  rw [h1, h2, h3, h5]
  have c (x : ℂ) : Complex.cos x = (Complex.exp (x * I) + Complex.exp (-x * I)) / 2 := rfl
  push_cast
  rw [c, c]
  generalize (((angle q).1 : ℝ) : ℂ) = x
  generalize (((angle q).2 : ℝ) : ℂ) = y
  rw [show I * (x * l.1 + y * l.2) = l.1 * x * I + l.2 * y * I by ring,
    show I * (x * l.1 + y * -l.2) = l.1 * x * I + -(l.2 * y) * I by ring,
    show I * (x * -l.1 + y * l.2) = -(l.1 * x) * I + l.2 * y * I by ring,
    show I * (x * -l.1 + y * -l.2) = -(l.1 * x) * I + -(l.2 * y) * I by ring]
  simp only [Complex.exp_add]
  ring

/-- The staggered correlation, the Fourier coefficient of the moment. -/
@[expose] noncomputable def stagCorr (g : ℝ) (n : ℕ) (d : Site L) : ℂ := stag d * siteCorr g (fun ω => ω ^ n) d

theorem moment_eq_sum_stagCorr (hL : Even L) (g : ℝ) (n : ℕ) (q : Site L) :
    ((moment g n q : ℝ) : ℂ) = ∑ d : Site L, planeWave q d * stagCorr g n d := by
  rw [moment, spectralIntegral_eq_site_sum hL]
  simp only [stagCorr, mul_assoc]

theorem stagCorr_neg_fst (hL : Even L) (g : ℝ) (n : ℕ) (x y : ZMod L) :
    stagCorr g n ((-x, y) : Site L) = stagCorr g n (x, y) := by
  have h1 : stag ((-x, y) : Site L) = stag ((x, y) : Site L) := by
    have e1 := stag_add hL ((-x, 0) : Site L) (0, y)
    have e2 := stag_add hL ((x, 0) : Site L) (0, y)
    have e3 := stag_neg hL ((x, 0) : Site L)
    simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.neg_mk, neg_zero] at e1 e2 e3
    rw [e1, e2, e3]
  rw [stagCorr, stagCorr, h1]
  exact congrArg (((stag ((x, y) : Site L) : ℝ) : ℂ) * ·) (siteCorr_neg_fst g (fun ω => ω ^ n) (x, y))

theorem stagCorr_neg_snd (hL : Even L) (g : ℝ) (n : ℕ) (x y : ZMod L) :
    stagCorr g n ((x, -y) : Site L) = stagCorr g n (x, y) := by
  have h1 : stag ((x, -y) : Site L) = stag ((x, y) : Site L) := by
    have e1 := stag_add hL ((x, 0) : Site L) (0, -y)
    have e2 := stag_add hL ((x, 0) : Site L) (0, y)
    have e3 := stag_neg hL ((0, y) : Site L)
    simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.neg_mk, neg_zero] at e1 e2 e3
    rw [e1, e2, e3]
  rw [stagCorr, stagCorr, h1]
  exact congrArg (((stag ((x, y) : Site L) : ℝ) : ℂ) * ·) (siteCorr_neg_snd g (fun ω => ω ^ n) (x, y))

/-- The coefficients of the moments are the staggered correlations. -/
theorem momentCoeff_eq_stagCorr (hL : Even L) (g : ℝ) (n : ℕ) (l : ℕ × ℕ) :
    ((momentCoeff L g n l : ℝ) : ℂ) = stagCorr g n ((l.1 : ZMod L), (l.2 : ZMod L)) := by
  have h1 : ((momentCoeff L g n l : ℝ) : ℂ) = (1 / (L : ℂ) ^ 2) * ∑ q : Site L,
      ((Real.cos (l.1 * (angle q).1) * Real.cos (l.2 * (angle q).2) : ℝ) : ℂ) * ((moment g n q : ℝ) : ℂ) := by
    simp only [momentCoeff, zoneMean, Set.mem_univ, ite_true]
    push_cast
    rfl
  rw [h1]
  simp only [cos_mul_cos_eq_planeWave, moment_eq_sum_stagCorr hL, mul_assoc, add_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib]
  rw [mul_left_comm]
  simp only [mul_add, mean_planeWave_mul, Prod.neg_mk, neg_neg, stagCorr_neg_fst hL, stagCorr_neg_snd hL]
  ring

theorem cos_add_eq_planeWave (q : Site L) (l : ℤ × ℤ) :
    ((Real.cos (l.1 * (angle q).1 + l.2 * (angle q).2) : ℝ) : ℂ) =
      (1 / 2) * (planeWave q ((l.1 : ZMod L), (l.2 : ZMod L)) +
        planeWave q (-(l.1 : ZMod L), -(l.2 : ZMod L))) := by
  have h1 := planeWave_intCast q (l.1, l.2)
  have h2 := planeWave_intCast q (-l.1, -l.2)
  simp only [Int.cast_neg] at h1 h2
  rw [h1, h2]
  have hc (x : ℂ) : Complex.cos x = (Complex.exp (x * I) + Complex.exp (-x * I)) / 2 := rfl
  push_cast
  rw [hc]
  generalize (((angle q).1 : ℝ) : ℂ) = x
  generalize (((angle q).2 : ℝ) : ℂ) = y
  rw [show I * (x * (l.1 : ℂ) + y * (l.2 : ℂ)) = ((l.1 : ℂ) * x + (l.2 : ℂ) * y) * I by ring,
    show I * (x * -(l.1 : ℂ) + y * -(l.2 : ℂ)) = -((l.1 : ℂ) * x + (l.2 : ℂ) * y) * I by ring]
  ring

theorem sin_add_eq_planeWave (q : Site L) (l : ℤ × ℤ) :
    ((Real.sin (l.1 * (angle q).1 + l.2 * (angle q).2) : ℝ) : ℂ) =
      (I / 2) * (planeWave q (-(l.1 : ZMod L), -(l.2 : ZMod L)) -
        planeWave q ((l.1 : ZMod L), (l.2 : ZMod L))) := by
  have h1 := planeWave_intCast q (l.1, l.2)
  have h2 := planeWave_intCast q (-l.1, -l.2)
  simp only [Int.cast_neg] at h1 h2
  rw [h1, h2]
  have hs (x : ℂ) : Complex.sin x = (Complex.exp (-x * I) - Complex.exp (x * I)) * I / 2 := rfl
  push_cast
  rw [hs]
  generalize (((angle q).1 : ℝ) : ℂ) = x
  generalize (((angle q).2 : ℝ) : ℂ) = y
  rw [show I * (x * (l.1 : ℂ) + y * (l.2 : ℂ)) = ((l.1 : ℂ) * x + (l.2 : ℂ) * y) * I by ring,
    show I * (x * -(l.1 : ℂ) + y * -(l.2 : ℂ)) = -((l.1 : ℂ) * x + (l.2 : ℂ) * y) * I by ring]
  ring

theorem stagCorr_intCast_eq_natAbs (hL : Even L) (g : ℝ) (n : ℕ) (l : ℤ × ℤ) :
    stagCorr g n ((l.1 : ZMod L), (l.2 : ZMod L)) =
      stagCorr g n ((l.1.natAbs : ZMod L), (l.2.natAbs : ZMod L)) := by
  have h1 : ∀ (z : ℤ) (y : ZMod L),
      stagCorr g n ((z : ZMod L), y) = stagCorr g n ((z.natAbs : ZMod L), y) := by
    intro z y
    rcases Int.natAbs_eq z with hz | hz
    · conv_lhs => rw [hz]
      simp
    · conv_lhs => rw [hz]
      simp [stagCorr_neg_fst hL]
  have h2 : ∀ (x : ZMod L) (z : ℤ),
      stagCorr g n (x, (z : ZMod L)) = stagCorr g n (x, (z.natAbs : ZMod L)) := by
    intro x z
    rcases Int.natAbs_eq z with hz | hz
    · conv_lhs => rw [hz]
      simp
    · conv_lhs => rw [hz]
      simp [stagCorr_neg_snd hL]
  exact (h1 l.1 _).trans (h2 _ l.2)

theorem zoneMean_univ_cos_add_mul (hL : Even L) (g : ℝ) (n : ℕ) (l : ℤ × ℤ) :
    zoneMean (L := L) Set.univ
        (fun q => Real.cos (l.1 * (angle q).1 + l.2 * (angle q).2) * moment g n q) =
      momentCoeff L g n (l.1.natAbs, l.2.natAbs) := by
  apply Complex.ofReal_injective
  rw [momentCoeff_eq_stagCorr hL]
  have h1 : ((zoneMean (L := L) Set.univ
        (fun q => Real.cos (l.1 * (angle q).1 + l.2 * (angle q).2) * moment g n q) : ℝ) : ℂ) =
      (1 / (L : ℂ) ^ 2) * ∑ q : Site L,
        ((Real.cos (l.1 * (angle q).1 + l.2 * (angle q).2) : ℝ) : ℂ) * ((moment g n q : ℝ) : ℂ) := by
    simp only [zoneMean, Set.mem_univ, ite_true]
    push_cast
    rfl
  rw [h1]
  simp only [cos_add_eq_planeWave, moment_eq_sum_stagCorr hL, mul_assoc, add_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib]
  rw [mul_left_comm]
  simp only [mul_add, mean_planeWave_mul, Prod.neg_mk, neg_neg, stagCorr_neg_fst hL, stagCorr_neg_snd hL]
  rw [stagCorr_intCast_eq_natAbs hL]
  ring

theorem zoneMean_univ_sin_add_mul (hL : Even L) (g : ℝ) (n : ℕ) (l : ℤ × ℤ) :
    zoneMean (L := L) Set.univ
        (fun q => Real.sin (l.1 * (angle q).1 + l.2 * (angle q).2) * moment g n q) = 0 := by
  apply Complex.ofReal_injective
  have h1 : ((zoneMean (L := L) Set.univ
        (fun q => Real.sin (l.1 * (angle q).1 + l.2 * (angle q).2) * moment g n q) : ℝ) : ℂ) =
      (1 / (L : ℂ) ^ 2) * ∑ q : Site L,
        ((Real.sin (l.1 * (angle q).1 + l.2 * (angle q).2) : ℝ) : ℂ) * ((moment g n q : ℝ) : ℂ) := by
    simp only [zoneMean, Set.mem_univ, ite_true]
    push_cast
    rfl
  rw [h1, Complex.ofReal_zero]
  simp only [sin_add_eq_planeWave, moment_eq_sum_stagCorr hL, mul_assoc, sub_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib]
  rw [mul_left_comm]
  simp only [mul_sub, mean_planeWave_mul, Prod.neg_mk, neg_neg, stagCorr_neg_fst hL, stagCorr_neg_snd hL]
  ring

theorem zoneMean_univ_realTrigPoly_mul (hL : Even L) (g : ℝ) (n : ℕ) (c : ℤ × ℤ →₀ ℝ × ℝ) :
    zoneMean (L := L) Set.univ (fun q => realTrigPoly c (angle q) * moment g n q) =
      c.sum fun l a => a.1 * momentCoeff L g n (l.1.natAbs, l.2.natAbs) := by
  unfold realTrigPoly Finsupp.sum
  have hsplit : zoneMean (L := L) Set.univ (fun q =>
      (∑ l ∈ c.support, ((c l).1 * Real.cos (l.1 * (angle q).1 + l.2 * (angle q).2) +
        (c l).2 * Real.sin (l.1 * (angle q).1 + l.2 * (angle q).2))) * moment g n q) =
      ∑ l ∈ c.support,
        ((c l).1 * zoneMean (L := L) Set.univ
            (fun q => Real.cos (l.1 * (angle q).1 + l.2 * (angle q).2) * moment g n q) +
         (c l).2 * zoneMean (L := L) Set.univ
            (fun q => Real.sin (l.1 * (angle q).1 + l.2 * (angle q).2) * moment g n q)) := by
    unfold zoneMean
    simp only [Set.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [hsplit]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [zoneMean_univ_cos_add_mul hL, zoneMean_univ_sin_add_mul hL]
  ring

/-! ### The odd moments are trigonometric polynomials -/

theorem sum_Icc_exp_mul_even (θ : ℝ) (a : ℤ → ℂ) (ha : ∀ z, a (-z) = a z) (n : ℕ) :
    ∑ z ∈ Finset.Icc (-(n : ℤ)) n, Complex.exp (I * (θ * z)) * a z =
      ∑ i ∈ range (n + 1), (if i = 0 then 1 else 2) * a i * (Real.cos (i * θ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.cast_add, Nat.cast_one, Finset.Icc_succ_succ, Finset.sum_union (by simp),
      Finset.sum_pair (by omega)]
    congr 1
    have h1 : ((-((n : ℤ) + 1) : ℤ)) = -(((n + 1 : ℕ)) : ℤ) := by push_cast; rfl
    have h2 : ((n : ℤ) + 1) = (((n + 1 : ℕ)) : ℤ) := by push_cast; rfl
    rw [h1, h2, ha, ite_eq_right (Nat.succ_ne_zero n), Complex.ofReal_cos, mul_right_comm, Complex.two_cos]
    push_cast
    rw [show I * ((θ : ℂ) * -((n : ℂ) + 1)) = -((n + 1) * θ) * I by ring,
      show I * ((θ : ℂ) * ((n : ℂ) + 1)) = (n + 1) * θ * I by ring]
    ring

omit [NeZero L] in
theorem intCast_injOn_box {n : ℕ} (hLn : 2 * n + 1 < L) :
    Set.InjOn (fun z : ℤ × ℤ => (((z.1 : ZMod L), (z.2 : ZMod L)) : Site L))
      (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n : Finset (ℤ × ℤ)) := by
  have key (x y : ℤ) (hx : -(n : ℤ) ≤ x ∧ x ≤ n) (hy : -(n : ℤ) ≤ y ∧ y ≤ n) (h : (x : ZMod L) = (y : ZMod L)) :
      x = y := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    have h1 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
    omega
  intro z hz w hw h
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc] at hz hw
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (key _ _ hz.1 hw.1 h.1) (key _ _ hz.2 hw.2 h.2)

end Moments

/-- For odd `n` and `L > 2n + 1` the moment `m_n` is a trigonometric polynomial with harmonics at most `n`, because
`m_n(k) = (1/2) ω([A(k)*, ad^n A(k)])` and the nested commutator of a spin is supported within `n` steps. -/
theorem moment_odd_eq_momentPoly (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) {n : ℕ}
    (hn : n = 1 ∨ n = 3 ∨ n = 5) (hLn : 2 * n + 1 < L) (q : Site L) :
    moment g n q = momentPoly n (momentCoeff L g n) (angle q) := by
  have hodd : Odd n := by rcases hn with rfl | rfl | rfl <;> decide
  set c : ℤ × ℤ → Site L := fun z => ((z.1 : ZMod L), (z.2 : ZMod L)) with hc
  set B : Finset ℤ := Finset.Icc (-(n : ℤ)) n with hB
  have h1 : ((moment g n q : ℝ) : ℂ) = ∑ z ∈ B ×ˢ B, planeWave q (c z) * stagCorr g n (c z) := by
    rw [moment_eq_sum_stagCorr hL, ← Finset.sum_image (f := fun d => planeWave q d * stagCorr g n d)
      (intCast_injOn_box hLn)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun d _ hd => ?_).symm
    have h2 : ¬ Near 0 n d := by
      rintro ⟨z, hz1, hz2, hz⟩
      refine hd (Finset.mem_image.2 ⟨z, ?_, by rw [hz, zero_add]⟩)
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨abs_le.1 hz1, abs_le.1 hz2⟩
    rw [stagCorr, siteCorr_odd_eq_zero h4 hg hodd h2, mul_zero, mul_zero]
  have h2 (z₁ : ℤ) : ∑ z₂ ∈ B, planeWave q (c (z₁, z₂)) * stagCorr g n (c (z₁, z₂)) =
      Complex.exp (I * ((angle q).1 * z₁)) * ∑ j ∈ range (n + 1), (if j = 0 then 1 else 2) *
        stagCorr g n (((z₁ : ZMod L), ((j : ℤ) : ZMod L)) : Site L) * (Real.cos (j * (angle q).2) : ℂ) := by
    rw [← sum_Icc_exp_mul_even (angle q).2 (fun z => stagCorr g n (((z₁ : ZMod L), (z : ZMod L)) : Site L))
      (fun z => by rw [Int.cast_neg, stagCorr_neg_snd hL]) n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [hc, planeWave_intCast q (z₁, z₂), mul_add, Complex.exp_add, mul_assoc]
  have h3 : ((moment g n q : ℝ) : ℂ) = ((momentPoly n (momentCoeff L g n) (angle q) : ℝ) : ℂ) := by
    rw [h1, Finset.sum_product, Finset.sum_congr rfl fun z₁ _ => h2 z₁,
      sum_Icc_exp_mul_even (angle q).1 (fun z => ∑ j ∈ range (n + 1), (if j = 0 then 1 else 2) *
        stagCorr g n (((z : ZMod L), ((j : ℤ) : ZMod L)) : Site L) * (Real.cos (j * (angle q).2) : ℂ))
        (fun z => by simp only [Int.cast_neg, stagCorr_neg_fst hL]) n, momentPoly]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [momentCoeff_eq_stagCorr hL]
    split_ifs <;> push_cast <;> ring
  exact_mod_cast h3

/-- The coefficients of the moments `m_0, …, m_5` are bounded uniformly in `L`. -/
theorem abs_momentCoeff_le (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) {n : ℕ} (hn : n ≤ 5) (l : ℕ × ℕ) :
    |momentCoeff L g n l| ≤ 1 + momentBound (1 / 2) 5 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have m3 : momentBound (1 / 2) 3 = 1296 := by norm_num [momentBound, Nat.factorial]
  have m5 : momentBound (1 / 2) 5 = 1399680 := by norm_num [momentBound, Nat.factorial]
  have h1 : |momentCoeff L g n l| ≤ zoneMean (L := L) Set.univ (fun q => moment g n q) := by
    simp only [momentCoeff, zoneMean, Set.mem_univ, ite_true]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ) ^ 2)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun q _ => ?_)) (by positivity)
    rw [abs_mul, abs_mul, abs_of_nonneg (moment_nonneg g n q)]
    exact mul_le_of_le_one_left (moment_nonneg g n q)
      ((mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  refine h1.trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [zoneMean_moment_zero hL h4 hg hg', m5]
    norm_num
  have h2 (q : Site L) : moment g n q ≤ 1 + momentBound (1 / 2) 5 := by
    rw [m5]
    interval_cases n
    · linarith [moment_one_le hL h4 hg hg' q]
    · refine (moment_two_le hL h4 hg hg' le_rfl q).trans ?_
      rw [m3, Real.sqrt_le_left (by norm_num)]
      norm_num
    · linarith [moment_odd_le hL h4 hg hg' le_rfl (n := 3) (by simp) q]
    · refine (moment_four_le hL h4 hg hg' le_rfl q).trans ?_
      rw [m3, m5, Real.sqrt_le_left (by norm_num)]
      norm_num
    · linarith [moment_odd_le hL h4 hg hg' le_rfl (n := 5) (by simp) q]
  simp only [zoneMean, Set.mem_univ, ite_true]
  calc _ ≤ 1 / (L : ℝ) ^ 2 * ∑ _q : Site L, (1 + momentBound (1 / 2) 5) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => h2 q) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast
        field_simp

end J1J2NeelLRO
