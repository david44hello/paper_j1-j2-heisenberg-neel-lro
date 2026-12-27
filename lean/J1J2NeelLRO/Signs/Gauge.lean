-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Signs.Frame
public import J1J2NeelLRO.Spin.Algebra
public import J1J2NeelLRO.Spin.Ground
import all J1J2NeelLRO.Signs.Frame
import all J1J2NeelLRO.Spin.Algebra

/-!
# The Marshall gauge, and the frame of a packing on the torus
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L]

/-- Copies of the core `C` at the sites `t 0, …, t (n-1)` of the torus, with the nearest neighbor bonds. The bond `(i, false)` goes from `i` to `i + (1, 0)`,
the bond `(i, true)` to `i + (0, 1)`. -/
noncomputable def packingFrame (C : Finset (ℤ × ℤ)) (f : Conf C → Conf C) {n : ℕ} (t : Fin n → Site L) : Frame (Site L) (Site L × Bool) (Fin n) where
  fst e := e.1
  snd e := e.1 + (if e.2 then (0, 1) else (1, 0))
  core k := C.image (shift (t k))
  flip k x := fun j => if h : ∃ c : C, shift (t k) c = j then f (fun c => x (shift (t k) c)) h.choose else x j

/-- The Marshall sign squares to `1`. -/
private theorem gaugeSign_sq (x : Conf (Site L)) : gaugeSign x * gaugeSign x = 1 := by
  unfold gaugeSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  split_ifs <;> norm_num

/-- The diagonal matrix of Marshall signs. -/
private noncomputable def gaugeDiag : Op (Site L) :=
  diagonal (fun x : Conf (Site L) => (gaugeSign x : ℂ))

/-- The diagonal gauge matrix is Hermitian. -/
private theorem gaugeDiag_conjTranspose : (gaugeDiag (L := L))ᴴ = gaugeDiag := by
  ext x y
  simp only [gaugeDiag, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

/-- The diagonal gauge matrix is an involution. -/
private theorem gaugeDiag_mul_self : (gaugeDiag (L := L)) * gaugeDiag = 1 := by
  ext x y
  simp only [gaugeDiag, Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · rw [← Complex.ofReal_mul, gaugeSign_sq, Complex.ofReal_one]
  · simp

/-- Conjugation by the diagonal gauge matrix agrees with `gauge`. -/
private theorem gauge_eq_diag_mul (B : Op (Site L)) :
    gauge B = gaugeDiag * B * gaugeDiag := by
  ext x y
  simp only [gauge, gaugeDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_mul]
  ring

theorem gauge_mul (A B : Op (Site L)) : gauge (A * B) = gauge A * gauge B := by
  rw [gauge_eq_diag_mul, gauge_eq_diag_mul, gauge_eq_diag_mul]
  calc gaugeDiag * (A * B) * gaugeDiag
      = gaugeDiag * A * (1 * B) * gaugeDiag := by simp [Matrix.mul_assoc]
    _ = gaugeDiag * A * (gaugeDiag * gaugeDiag * B) * gaugeDiag := by rw [← gaugeDiag_mul_self]
    _ = gaugeDiag * A * gaugeDiag * (gaugeDiag * B * gaugeDiag) := by simp [Matrix.mul_assoc]

theorem gauge_gauge (A : Op (Site L)) : gauge (gauge A) = A := by
  rw [gauge_eq_diag_mul, gauge_eq_diag_mul]
  calc gaugeDiag * (gaugeDiag * A * gaugeDiag) * gaugeDiag
      = (gaugeDiag * gaugeDiag) * A * (gaugeDiag * gaugeDiag) := by simp [Matrix.mul_assoc]
    _ = A := by rw [gaugeDiag_mul_self, Matrix.one_mul, Matrix.mul_one]

theorem trace_mul_gauge (ρ A : Op (Site L)) : (ρ * gauge A).trace = (gauge ρ * A).trace := by
  rw [gauge_eq_diag_mul A, gauge_eq_diag_mul ρ]
  calc (ρ * (gaugeDiag * A * gaugeDiag)).trace
      = ((ρ * gaugeDiag * A) * gaugeDiag).trace := by simp [Matrix.mul_assoc]
    _ = (gaugeDiag * (ρ * gaugeDiag * A)).trace := Matrix.trace_mul_comm _ _
    _ = (gaugeDiag * ρ * gaugeDiag * A).trace := by simp [Matrix.mul_assoc]

theorem gauge_isState {ρ : Op (Site L)} (hρ : IsState ρ) : IsState (gauge ρ) := by
  refine ⟨?_, ?_⟩
  · rw [gauge_eq_diag_mul]
    simpa [gaugeDiag_conjTranspose] using hρ.1.mul_mul_conjTranspose_same gaugeDiag
  · rw [gauge_eq_diag_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, gaugeDiag_mul_self,
      Matrix.one_mul, hρ.2]

/-- On an even torus of side at least `4`, adding `1` in `ZMod L` flips parity. -/
private theorem zmod_val_add_one_mod_two (hL : Even L) (h4 : 4 ≤ L) (a : ZMod L) :
    (a + 1).val % 2 = (a.val + 1) % 2 := by
  rcases hL with ⟨k, hk⟩
  have h1 : (1 : ZMod L).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [ZMod.val_add, h1]
  have ha : a.val < L := ZMod.val_lt a
  have ha1 : a.val + 1 ≤ L := by omega
  rcases lt_or_eq_of_le ha1 with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt]
  · rw [heq, Nat.mod_self]; omega

/-- Horizontal neighbors on an even torus lie on opposite sublattices. -/
private theorem parity_add_fst (hL : Even L) (h4 : 4 ≤ L) (i : Site L) :
    ((i + (1, 0)).1.val + (i + (1, 0)).2.val) % 2 ≠ (i.1.val + i.2.val) % 2 := by
  have h := zmod_val_add_one_mod_two hL h4 i.1
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  omega

/-- Vertical neighbors on an even torus lie on opposite sublattices. -/
private theorem parity_add_snd (hL : Even L) (h4 : 4 ≤ L) (i : Site L) :
    ((i + (0, 1)).1.val + (i + (0, 1)).2.val) % 2 ≠ (i.1.val + i.2.val) % 2 := by
  have h := zmod_val_add_one_mod_two hL h4 i.2
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  omega

/-- Exchanging opposite spins on opposite sublattices negates the Marshall sign. -/
private theorem gaugeSign_mul_swap {u v : Site L}
    (hp : (u.1.val + u.2.val) % 2 ≠ (v.1.val + v.2.val) % 2)
    {x : Conf (Site L)} (hx : x u ≠ x v) :
    gaugeSign x * gaugeSign (x ∘ Equiv.swap u v) = -1 := by
  have huv : u ≠ v := fun h => hp (by rw [h])
  unfold gaugeSign
  rw [← Finset.prod_mul_distrib]
  have hsub : ∏ i : Site L,
      (if (i.1.val + i.2.val) % 2 = 1 ∧ x i = true then (-1 : ℝ) else 1) *
      (if (i.1.val + i.2.val) % 2 = 1 ∧ (x ∘ Equiv.swap u v) i = true then (-1 : ℝ) else 1) =
      ∏ i ∈ ({u, v} : Finset (Site L)),
      (if (i.1.val + i.2.val) % 2 = 1 ∧ x i = true then (-1 : ℝ) else 1) *
      (if (i.1.val + i.2.val) % 2 = 1 ∧ (x ∘ Equiv.swap u v) i = true then (-1 : ℝ) else 1) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]
    split_ifs <;> norm_num
  rw [hsub, Finset.prod_pair huv]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  cases hxu : x u <;> cases hxv : x v
  · exact absurd (hxu.trans hxv.symm) hx
  · by_cases hpu : (u.1.val + u.2.val) % 2 = 1
    · have hpv : (v.1.val + v.2.val) % 2 ≠ 1 := by omega
      simp [hpu, hpv]
    · have hpv : (v.1.val + v.2.val) % 2 = 1 := by omega
      simp [hpu, hpv]
  · by_cases hpu : (u.1.val + u.2.val) % 2 = 1
    · have hpv : (v.1.val + v.2.val) % 2 ≠ 1 := by omega
      simp [hpu, hpv]
    · have hpv : (v.1.val + v.2.val) % 2 = 1 := by omega
      simp [hpu, hpv]
  · exact absurd (hxu.trans hxv.symm) hx

/-- On a pair of sites from opposite sublattices, `1/4 - gauge (S_u · S_v)` is the bond projector. -/
private theorem bond_map_eq_sub_gauge_exchange {u v : Site L}
    (hp : (u.1.val + u.2.val) % 2 ≠ (v.1.val + v.2.val) % 2) :
    (fun x y : Conf (Site L) =>
      ((if x u ≠ x v ∧ (y = x ∨ y = x ∘ Equiv.swap u v) then (1 / 2 : ℝ) else 0) : ℂ)) =
      (1 / 4 : ℂ) • (1 : Op (Site L)) - gauge (exchange u v) := by
  have huv : u ≠ v := fun h => hp (by rw [h])
  ext x y
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, gauge, exchange_eq_swap huv]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, permOp, smul_eq_mul]
  by_cases hxy_eq : x u = x v
  · have hswap : x ∘ Equiv.swap u v = x := by
      funext j
      simp only [Function.comp_apply]
      by_cases hju : j = u
      · subst hju; rw [Equiv.swap_apply_left, hxy_eq]
      · by_cases hjv : j = v
        · subst hjv; rw [Equiv.swap_apply_right, hxy_eq]
        · rw [Equiv.swap_apply_of_ne_of_ne hju hjv]
    rw [hswap]
    by_cases hyx : y = x
    · subst y
      simp [hxy_eq, gaugeSign_sq]
      norm_num
    · have hxy' : x ≠ y := Ne.symm hyx
      simp [hxy_eq, hyx, hxy']
  · have hswap_ne : x ∘ Equiv.swap u v ≠ x := by
      intro h
      have := congr_fun h u
      simp only [Function.comp_apply, Equiv.swap_apply_left] at this
      exact hxy_eq this.symm
    have hne_swap : x ≠ x ∘ Equiv.swap u v := Ne.symm hswap_ne
    by_cases hyx : y = x
    · subst y
      simp [hxy_eq, hne_swap, gaugeSign_sq]
      norm_num
    · have hxy' : x ≠ y := Ne.symm hyx
      by_cases hys : y = x ∘ Equiv.swap u v
      · subst y
        have hgs : gaugeSign x * gaugeSign (x ∘ Equiv.swap u v) = -1 :=
          gaugeSign_mul_swap hp hxy_eq
        simp [hxy_eq, hne_swap, hgs]
      · simp [hxy_eq, hyx, hxy', hys]

/-- **(4.1).** In the Marshall gauge `-S_i · S_j + 1/4` is the bond projector for neighbors, so the generator is `N/2 - H_(0,L)`. -/
theorem gen_eq_gauge_hamiltonian (hL : Even L) (h4 : 4 ≤ L) (C : Finset (ℤ × ℤ)) (f : Conf C → Conf C) {n : ℕ} (t : Fin n → Site L) :
    ((packingFrame C f t).gen univ).map (Complex.ofReal : ℝ → ℂ) = ((L : ℂ) ^ 2 / 2) • 1 - gauge (hamiltonian L 0) := by
  have hham : hamiltonian L 0 = ∑ i : Site L, (exchange i (i + (1, 0)) + exchange i (i + (0, 1))) := by
    simp [hamiltonian]
  have hgauge_sum : gauge (hamiltonian L 0) =
      ∑ i : Site L, (gauge (exchange i (i + (1, 0))) + gauge (exchange i (i + (0, 1)))) := by
    rw [hham]
    ext x y
    simp only [gauge, Matrix.sum_apply, Matrix.add_apply, Finset.mul_sum, mul_add]
  have hcard : (Fintype.card (Site L) : ℂ) = (L : ℂ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  have hconst : ((L : ℂ) ^ 2 / 2) • (1 : Op (Site L)) =
      ∑ _i : Site L, ((1 / 4 : ℂ) • (1 : Op (Site L)) + (1 / 4 : ℂ) • (1 : Op (Site L))) := by
    ext x y
    simp only [Matrix.sum_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hgen_lhs : ((packingFrame C f t).gen univ).map (Complex.ofReal : ℝ → ℂ) =
      ∑ i : Site L, ((((packingFrame C f t).bond (i, false)).map (Complex.ofReal : ℝ → ℂ)) +
        (((packingFrame C f t).bond (i, true)).map (Complex.ofReal : ℝ → ℂ))) := by
    ext x y
    simp only [Frame.gen, Matrix.map_apply, Matrix.sum_apply, Matrix.add_apply, Complex.ofReal_sum]
    rw [Fintype.sum_prod_type (f := fun e : Site L × Bool => ((packingFrame C f t).bond e x y : ℂ))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool, add_comm]
  rw [hgen_lhs, hconst, hgauge_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfalse : ((packingFrame C f t).bond (i, false)).map (Complex.ofReal : ℝ → ℂ) =
      (1 / 4 : ℂ) • 1 - gauge (exchange i (i + (1, 0))) := by
    rw [← bond_map_eq_sub_gauge_exchange (parity_add_fst hL h4 i).symm]
    ext x y
    simp [Frame.bond, packingFrame]
    split_ifs <;> simp
  have htrue : ((packingFrame C f t).bond (i, true)).map (Complex.ofReal : ℝ → ℂ) =
      (1 / 4 : ℂ) • 1 - gauge (exchange i (i + (0, 1))) := by
    rw [← bond_map_eq_sub_gauge_exchange (parity_add_snd hL h4 i).symm]
    ext x y
    simp [Frame.bond, packingFrame]
    split_ifs <;> simp
  rw [hfalse, htrue]
  abel

/-- The largest eigenvalue of the generator is `N/2 - E_min`. -/
theorem gen_quadratic_le (hL : Even L) (h4 : 4 ≤ L) (C : Finset (ℤ × ℤ)) (f : Conf C → Conf C) {n : ℕ} (t : Fin n → Site L) (v : Conf (Site L) → ℝ) :
    v ⬝ᵥ (packingFrame C f t).gen univ *ᵥ v ≤ ((L : ℝ) ^ 2 / 2 - groundEnergy (hamiltonian L 0)) * (v ⬝ᵥ v) := by
  set G : ROp (Site L) := (packingFrame C f t).gen univ
  set H : Op (Site L) := hamiltonian L 0
  let vc : Conf (Site L) → ℂ := fun x => (v x : ℂ)
  let w : Conf (Site L) → ℂ := fun x => (gaugeSign x : ℂ) * (v x : ℂ)
  have hgen : G.map (Complex.ofReal : ℝ → ℂ) = ((L : ℂ) ^ 2 / 2) • 1 - gauge H :=
    gen_eq_gauge_hamiltonian hL h4 C f t
  have hG : (star vc ⬝ᵥ G.map (Complex.ofReal : ℝ → ℂ) *ᵥ vc).re = v ⬝ᵥ G *ᵥ v := by
    have h : star vc ⬝ᵥ G.map (Complex.ofReal : ℝ → ℂ) *ᵥ vc = ((v ⬝ᵥ G *ᵥ v : ℝ) : ℂ) := by
      simp [vc, dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_sum, Complex.ofReal_mul]
    rw [h, Complex.ofReal_re]
  have hvv : star vc ⬝ᵥ vc = ((v ⬝ᵥ v : ℝ) : ℂ) := by
    simp [vc, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_sum, Complex.ofReal_mul]
  have hww : star w ⬝ᵥ w = ((v ⬝ᵥ v : ℝ) : ℂ) := by
    simp only [w, dotProduct, Pi.star_apply, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc (v x : ℂ) * (gaugeSign x : ℂ) * ((gaugeSign x : ℂ) * (v x : ℂ))
        = ((gaugeSign x * gaugeSign x : ℝ) : ℂ) * ((v x : ℂ) * (v x : ℂ)) := by
          rw [Complex.ofReal_mul]; ring
      _ = (v x : ℂ) * (v x : ℂ) := by rw [gaugeSign_sq, Complex.ofReal_one, one_mul]
  have hgauge_q : star vc ⬝ᵥ gauge H *ᵥ vc = star w ⬝ᵥ H *ᵥ w := by
    simp only [vc, w, gauge, dotProduct, Matrix.mulVec, Pi.star_apply, star_mul,
      Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.ofReal_mul]
    ring
  have hsplit : star vc ⬝ᵥ G.map (Complex.ofReal : ℝ → ℂ) *ᵥ vc =
      ((L : ℂ) ^ 2 / 2) * ((v ⬝ᵥ v : ℝ) : ℂ) - star w ⬝ᵥ H *ᵥ w := by
    rw [hgen, ← hvv, ← hgauge_q]
    have h1 : (((L : ℂ) ^ 2 / 2) • (1 : Op (Site L)) - gauge H) *ᵥ vc =
        ((L : ℂ) ^ 2 / 2) • vc - gauge H *ᵥ vc := by
      funext x
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Pi.sub_apply, Pi.smul_apply]
      congr 1
      simp
    rw [h1, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hsplit_re : v ⬝ᵥ G *ᵥ v = ((L : ℝ) ^ 2 / 2) * (v ⬝ᵥ v) - (star w ⬝ᵥ H *ᵥ w).re := by
    have h := congr_arg Complex.re hsplit
    rw [hG] at h
    have hc : (((L : ℂ) ^ 2 / 2) * ((v ⬝ᵥ v : ℝ) : ℂ)).re = ((L : ℝ) ^ 2 / 2) * (v ⬝ᵥ v) := by
      have : ((L : ℂ) ^ 2 / 2) * ((v ⬝ᵥ v : ℝ) : ℂ) = ((((L : ℝ) ^ 2 / 2) * (v ⬝ᵥ v) : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [Complex.sub_re, hc] at h
    exact h
  have hray := groundEnergy_le_rayleigh (hamiltonian_isHermitian (L := L) 0) w
  rw [hww, Complex.ofReal_re] at hray
  linarith

/-- The mean of the generator in a state, in terms of the energy defect. -/
theorem gen_mean (hL : Even L) (h4 : 4 ≤ L) (C : Finset (ℤ × ℤ)) (f : Conf C → Conf C) {n : ℕ} (t : Fin n → Site L) {ρ : Op (Site L)} (hρ : IsState ρ) :
    ((L : ℝ) ^ 2 / 2 - groundEnergy (hamiltonian L 0)) - (gauge ρ * ((packingFrame C f t).gen univ).map (Complex.ofReal : ℝ → ℂ)).trace.re =
      (L : ℝ) ^ 2 * energyDefect ρ := by
  rw [gen_eq_gauge_hamiltonian hL h4 C f t]
  have htr : (gauge ρ * (((L : ℂ) ^ 2 / 2) • 1 - gauge (hamiltonian L 0))).trace =
      (L : ℂ) ^ 2 / 2 - (ρ * hamiltonian L 0).trace := by
    rw [mul_sub, mul_smul_comm, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      (gauge_isState hρ).2, smul_eq_mul, mul_one, trace_mul_gauge, gauge_gauge]
  rw [htr, Complex.sub_re]
  have hc : ((L : ℂ) ^ 2 / 2).re = (L : ℝ) ^ 2 / 2 := by
    have : ((L : ℂ) ^ 2 / 2) = (((L : ℝ) ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [hc, energyDefect]
  have hL0 : (L : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne L))
  rw [mul_div_cancel₀ _ hL0]
  ring

theorem energyDefect_nonneg {ρ : Op (Site L)} (hρ : IsState ρ) : 0 ≤ energyDefect ρ := by
  set H : Op (Site L) := hamiltonian L 0
  have hH : H.IsHermitian := hamiltonian_isHermitian 0
  have hρ_herm : ρ.IsHermitian := hρ.1.isHermitian
  let b := hρ_herm.eigenvectorBasis
  have hortho : ∀ i j,
      star (⇑(b i) : Conf (Site L) → ℂ) ⬝ᵥ (⇑(b j) : Conf (Site L) → ℂ) = if i = j then 1 else 0 := by
    intro i j
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    rw [PiLp.inner_apply] at h
    rw [← h]
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RCLike.inner_apply, starRingEnd_apply]
    first | rfl | exact mul_comm _ _
  let U : Op (Site L) := fun x i => b i x
  have hU_left : Uᴴ * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    simpa [U, dotProduct, Pi.star_apply] using hortho i j
  have hU_right : U * Uᴴ = 1 := by
    let f : (Conf (Site L) → ℂ) →ₗ[ℂ] (Conf (Site L) → ℂ) :=
      { toFun := fun v => U *ᵥ v
        map_add' := fun v w => Matrix.mulVec_add U v w
        map_smul' := fun c v => by simp [Matrix.mulVec_smul] }
    have hmulVec_assoc : ∀ (A B : Op (Site L)) (v : Conf (Site L) → ℂ),
        A *ᵥ (B *ᵥ v) = (A * B) *ᵥ v := by
      intro A B v
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hinj : Function.Injective f := by
      intro v w hvw
      have h1 := congr_arg (fun z => Uᴴ *ᵥ z) hvw
      change Uᴴ *ᵥ (U *ᵥ v) = Uᴴ *ᵥ (U *ᵥ w) at h1
      rw [hmulVec_assoc, hmulVec_assoc, hU_left, Matrix.one_mulVec, Matrix.one_mulVec] at h1
      exact h1
    have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hinj
    ext x y
    rcases hsurj (Pi.single y 1) with ⟨v, hv⟩
    change U *ᵥ v = Pi.single y 1 at hv
    have hv' : v = Uᴴ *ᵥ Pi.single y 1 := by
      have h1 := congr_arg (fun z => Uᴴ *ᵥ z) hv
      rw [hmulVec_assoc, hU_left, Matrix.one_mulVec] at h1
      exact h1
    rw [hv', hmulVec_assoc] at hv
    have h2 := congr_fun hv x
    have h3 : ((U * Uᴴ) *ᵥ Pi.single y (1 : ℂ)) x = (U * Uᴴ) x y := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h3] at h2
    rw [h2]
    by_cases hxy : x = y
    · subst hxy; simp [Matrix.one_apply, Pi.single_apply]
    · simp [Matrix.one_apply, Pi.single_apply, hxy, Ne.symm hxy]
  have htrace_conj : ∀ M : Op (Site L), (Uᴴ * M * U).trace = M.trace := fun M => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_right, Matrix.one_mul]
  have hconj_entry : ∀ (M : Op (Site L)) (i j : Conf (Site L)),
      (Uᴴ * M * U) i j =
        star (⇑(b i) : Conf (Site L) → ℂ) ⬝ᵥ (M *ᵥ (⇑(b j) : Conf (Site L) → ℂ)) := by
    intro M i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.mul_apply]
    simp only [U, dotProduct, Matrix.mulVec, Pi.star_apply]
  have hdiag : Uᴴ * ρ * U = diagonal (fun i => (hρ_herm.eigenvalues i : ℂ)) := by
    ext i j
    have hmul : ρ *ᵥ (⇑(b j) : Conf (Site L) → ℂ) =
        (hρ_herm.eigenvalues j : ℂ) • (⇑(b j) : Conf (Site L) → ℂ) := by
      simpa using hρ_herm.mulVec_eigenvectorBasis j
    rw [hconj_entry ρ i j, hmul, dotProduct_smul, smul_eq_mul, hortho i j, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; simp
    · simp
  have htrace_ρH : (ρ * H).trace =
      ∑ i, (hρ_herm.eigenvalues i : ℂ) *
        (star (⇑(b i) : Conf (Site L) → ℂ) ⬝ᵥ H *ᵥ (⇑(b i) : Conf (Site L) → ℂ)) := by
    rw [← htrace_conj (ρ * H)]
    have hsplit : Uᴴ * (ρ * H) * U = (Uᴴ * ρ * U) * (Uᴴ * H * U) := by
      calc Uᴴ * (ρ * H) * U = Uᴴ * ρ * (1 * H) * U := by simp [Matrix.mul_assoc]
        _ = Uᴴ * ρ * (U * Uᴴ * H) * U := by rw [← hU_right]
        _ = (Uᴴ * ρ * U) * (Uᴴ * H * U) := by simp [Matrix.mul_assoc]
    rw [hsplit, hdiag]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hconj_entry H i i]
  have hsum_eig : ∑ i, hρ_herm.eigenvalues i = 1 := by
    have h1 : (∑ i, (hρ_herm.eigenvalues i : ℂ)) = 1 := by
      have h2 := htrace_conj ρ
      rw [hdiag, Matrix.trace_diagonal, hρ.2] at h2
      exact h2
    have h3 := congr_arg Complex.re h1
    simpa [Complex.re_sum] using h3
  have hle : groundEnergy H ≤ (ρ * H).trace.re := by
    rw [htrace_ρH, Complex.re_sum]
    calc groundEnergy H = (∑ i, hρ_herm.eigenvalues i) * groundEnergy H := by rw [hsum_eig, one_mul]
      _ = ∑ i, hρ_herm.eigenvalues i * groundEnergy H := by rw [Finset.sum_mul]
      _ ≤ ∑ i, ((hρ_herm.eigenvalues i : ℂ) *
            (star (⇑(b i) : Conf (Site L) → ℂ) ⬝ᵥ H *ᵥ (⇑(b i) : Conf (Site L) → ℂ))).re := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Complex.mul_re]
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have heig : 0 ≤ hρ_herm.eigenvalues i := hρ.1.eigenvalues_nonneg i
        have hray := groundEnergy_le_rayleigh hH (⇑(b i) : Conf (Site L) → ℂ)
        have hnorm : (star (⇑(b i) : Conf (Site L) → ℂ) ⬝ᵥ (⇑(b i) : Conf (Site L) → ℂ)).re = 1 := by
          rw [hortho i i]; simp
        rw [hnorm, mul_one] at hray
        exact mul_le_mul_of_nonneg_left hray heig
  unfold energyDefect
  exact div_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)

/-- Injectivity of `shift 0` on `C` implies injectivity of every translate `shift u` on `C`. -/
private theorem shift_injOn {C : Finset (ℤ × ℤ)} (hC : Set.InjOn (shift (0 : Site L)) C)
    (u : Site L) : Set.InjOn (shift u) C := by
  intro c₁ hc₁ c₂ hc₂ h
  apply hC hc₁ hc₂
  simp only [shift, Prod.mk.injEq] at h ⊢
  exact ⟨by simpa using add_left_cancel h.1, by simpa using add_left_cancel h.2⟩

/-- On an embedded copy of `C`, the packing-frame flip acts via `f`. -/
private theorem packingFrame_flip_shift {C : Finset (ℤ × ℤ)} (hC : Set.InjOn (shift (0 : Site L)) C)
    (f : Conf C → Conf C) {n : ℕ} (t : Fin n → Site L) (k : Fin n) (x : Conf (Site L)) (c : C) :
    (packingFrame C f t).flip k x (shift (t k) c) = f (fun c' => x (shift (t k) c')) c := by
  simp only [packingFrame]
  have h : ∃ c' : C, shift (t k) c' = shift (t k) c := ⟨c, rfl⟩
  rw [dif_pos h]
  congr 1
  exact Subtype.ext (shift_injOn hC (t k) h.choose.2 c.2 h.choose_spec)

/-- Outside the copy `t k + C`, the packing-frame flip leaves spins unchanged. -/
private theorem packingFrame_flip_outside {C : Finset (ℤ × ℤ)}
    (f : Conf C → Conf C) {n : ℕ} (t : Fin n → Site L) (k : Fin n) (x : Conf (Site L))
    {j : Site L} (hj : ∀ c ∈ C, j ≠ shift (t k) c) :
    (packingFrame C f t).flip k x j = x j := by
  simp only [packingFrame]
  have h : ¬ ∃ c : C, shift (t k) c = j := by
    rintro ⟨c, hc⟩
    exact hj c.1 c.2 hc.symm
  rw [dif_neg h]

theorem place_flipOp_eq (C : Finset (ℤ × ℤ)) (hC : Set.InjOn (shift (0 : Site L)) C) {f : Conf C → Conf C} (hf : IsBalancedFlip f) {n : ℕ} (t : Fin n → Site L)
    (k : Fin n) : place (flipOp f) (t k) = ((packingFrame C f t).flipR k).map (Complex.ofReal : ℝ → ℂ) := by
  ext x y
  simp only [place, flipOp, Matrix.map_apply, Frame.flipR]
  have hiff :
      ((∀ j, (∀ c ∈ C, j ≠ shift (t k) c) → x j = y j) ∧
        ((fun c : C => y (shift (t k) c)) = f (fun c : C => x (shift (t k) c)) ∧
          (fun c : C => x (shift (t k) c)) ≠ (fun c : C => y (shift (t k) c)))) ↔
      (y = (packingFrame C f t).flip k x ∧ (packingFrame C f t).flip k x ≠ x) := by
    constructor
    · rintro ⟨hout, hfy, hne⟩
      have hy : y = (packingFrame C f t).flip k x := by
        funext j
        by_cases hj : ∃ c : C, shift (t k) c = j
        · rcases hj with ⟨c, rfl⟩
          rw [packingFrame_flip_shift hC]
          exact congr_fun hfy c
        · have hj' : ∀ c ∈ C, j ≠ shift (t k) c := fun c hc h => hj ⟨⟨c, hc⟩, h.symm⟩
          rw [packingFrame_flip_outside f t k x hj']
          exact (hout j hj').symm
      refine ⟨hy, fun hfx => hne ?_⟩
      funext c
      rw [hy, hfx]
    · rintro ⟨hy, hne⟩
      refine ⟨fun j hj => ?_, ?_, fun hxy => hne ?_⟩
      · rw [hy, packingFrame_flip_outside f t k x hj]
      · funext c
        rw [hy, packingFrame_flip_shift hC]
      · funext j
        by_cases hj : ∃ c : C, shift (t k) c = j
        · rcases hj with ⟨c, rfl⟩
          rw [← hy]
          exact (congr_fun hxy c).symm
        · have hj' : ∀ c ∈ C, j ≠ shift (t k) c := fun c hc h => hj ⟨⟨c, hc⟩, h.symm⟩
          exact packingFrame_flip_outside f t k x hj'
  by_cases h1 : ∀ j, (∀ c ∈ C, j ≠ shift (t k) c) → x j = y j
  · by_cases h2 : (fun c : C => y (shift (t k) c)) = f (fun c : C => x (shift (t k) c)) ∧
        (fun c : C => x (shift (t k) c)) ≠ (fun c : C => y (shift (t k) c))
    · have h3 : y = (packingFrame C f t).flip k x ∧ (packingFrame C f t).flip k x ≠ x :=
        hiff.mp ⟨h1, h2⟩
      rw [if_pos h1, if_pos h2, if_pos h3, Complex.ofReal_one]
    · have h3 : ¬ (y = (packingFrame C f t).flip k x ∧ (packingFrame C f t).flip k x ≠ x) :=
        fun h => h2 (hiff.mpr h).2
      rw [if_pos h1, if_neg h2, if_neg h3, Complex.ofReal_zero]
  · have h3 : ¬ (y = (packingFrame C f t).flip k x ∧ (packingFrame C f t).flip k x ≠ x) :=
      fun h => h1 (hiff.mpr h).1
    rw [if_neg h1, if_neg h3, Complex.ofReal_zero]

theorem place_activeOp_eq (C : Finset (ℤ × ℤ)) (hC : Set.InjOn (shift (0 : Site L)) C) {f : Conf C → Conf C} (hf : IsBalancedFlip f) {n : ℕ} (t : Fin n → Site L)
    (k : Fin n) : place (activeOp f) (t k) = ((packingFrame C f t).actR k).map (Complex.ofReal : ℝ → ℂ) := by
  ext x y
  simp only [place, activeOp, Matrix.map_apply, Frame.actR]
  have hiff :
      ((∀ j, (∀ c ∈ C, j ≠ shift (t k) c) → x j = y j) ∧
        ((fun c : C => x (shift (t k) c)) = (fun c : C => y (shift (t k) c)) ∧
          f (fun c : C => x (shift (t k) c)) ≠ (fun c : C => x (shift (t k) c)))) ↔
      (y = x ∧ (packingFrame C f t).flip k x ≠ x) := by
    constructor
    · rintro ⟨hout, hxy, hfx⟩
      refine ⟨?_, fun hflip => hfx ?_⟩
      · funext j
        by_cases hj : ∃ c : C, shift (t k) c = j
        · rcases hj with ⟨c, rfl⟩
          exact (congr_fun hxy c).symm
        · have hj' : ∀ c ∈ C, j ≠ shift (t k) c := fun c hc h => hj ⟨⟨c, hc⟩, h.symm⟩
          exact (hout j hj').symm
      · funext c
        rw [← packingFrame_flip_shift hC f t k x c, hflip]
    · rintro ⟨hyx, hne⟩
      refine ⟨fun _ _ => by rw [hyx], by rw [hyx], fun hfx => hne ?_⟩
      funext j
      by_cases hj : ∃ c : C, shift (t k) c = j
      · rcases hj with ⟨c, rfl⟩
        rw [packingFrame_flip_shift hC]
        exact congr_fun hfx c
      · have hj' : ∀ c ∈ C, j ≠ shift (t k) c := fun c hc h => hj ⟨⟨c, hc⟩, h.symm⟩
        exact packingFrame_flip_outside f t k x hj'
  by_cases h1 : ∀ j, (∀ c ∈ C, j ≠ shift (t k) c) → x j = y j
  · by_cases h2 : (fun c : C => x (shift (t k) c)) = (fun c : C => y (shift (t k) c)) ∧
        f (fun c : C => x (shift (t k) c)) ≠ (fun c : C => x (shift (t k) c))
    · have h3 : y = x ∧ (packingFrame C f t).flip k x ≠ x := hiff.mp ⟨h1, h2⟩
      rw [if_pos h1, if_pos h2, if_pos h3, Complex.ofReal_one]
    · have h3 : ¬ (y = x ∧ (packingFrame C f t).flip k x ≠ x) :=
        fun h => h2 (hiff.mpr h).2
      rw [if_pos h1, if_neg h2, if_neg h3, Complex.ofReal_zero]
  · have h3 : ¬ (y = x ∧ (packingFrame C f t).flip k x ≠ x) :=
      fun h => h1 (hiff.mpr h).1
    rw [if_neg h1, if_neg h3, Complex.ofReal_zero]

end J1J2NeelLRO
