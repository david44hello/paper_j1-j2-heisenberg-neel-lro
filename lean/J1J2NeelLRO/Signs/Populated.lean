-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Signs.Average

/-!
# A likely configuration with many spins of both kinds
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L]

/-- The Néel configuration on the torus: spin up on the even sublattice and spin down on the odd sublattice. -/
private def neelConf : Conf (Site L) := fun i =>
  decide ((i.1.val + i.2.val) % 2 = 0)

/-- On a torus of even side `L ≥ 4`, adding `1` in `ZMod L` flips the parity of `.val`. -/
private theorem zmod_val_add_one_mod_two (hL : Even L) (h4 : 4 ≤ L) (a : ZMod L) :
    (a + 1).val % 2 = (a.val + 1) % 2 := by
  haveI : Fact (1 < L) := ⟨by omega⟩
  rw [ZMod.val_add, ZMod.val_one]
  obtain ⟨k, hk⟩ := hL
  exact Nat.mod_mod_of_dvd (a.val + 1) ⟨k, by omega⟩

/-- On a torus of side `L ≥ 4`, each site differs from its horizontal neighbor. -/
private theorem site_ne_add_horiz (h4 : 4 ≤ L) (i : Site L) : i ≠ i + (1, 0) := by
  haveI : Fact (1 < L) := ⟨by omega⟩
  intro h
  have h1 : i.1 = i.1 + 1 := congrArg Prod.fst h
  have h0 : (1 : ZMod L) = 0 := by
    rw [← add_sub_cancel_left i.1 (1 : ZMod L), ← h1, sub_self]
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_one, ZMod.val_zero] at hv
  omega

/-- On a torus of side `L ≥ 4`, each site differs from its vertical neighbor. -/
private theorem site_ne_add_vert (h4 : 4 ≤ L) (i : Site L) : i ≠ i + (0, 1) := by
  haveI : Fact (1 < L) := ⟨by omega⟩
  intro h
  have h2 : i.2 = i.2 + 1 := congrArg Prod.snd h
  have h0 : (1 : ZMod L) = 0 := by
    rw [← add_sub_cancel_left i.2 (1 : ZMod L), ← h2, sub_self]
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_one, ZMod.val_zero] at hv
  omega

/-- Adjacent horizontal sites have opposite spins in the Néel configuration. -/
private theorem neelConf_horiz_ne (hL : Even L) (h4 : 4 ≤ L) (i : Site L) :
    neelConf i ≠ neelConf (i + (1, 0)) := by
  rcases i with ⟨x, y⟩
  have hx := zmod_val_add_one_mod_two hL h4 x
  simp only [Prod.mk_add_mk, add_zero, neelConf, ne_eq, decide_eq_decide]
  omega

/-- Adjacent vertical sites have opposite spins in the Néel configuration. -/
private theorem neelConf_vert_ne (hL : Even L) (h4 : 4 ≤ L) (i : Site L) :
    neelConf i ≠ neelConf (i + (0, 1)) := by
  rcases i with ⟨x, y⟩
  have hy := zmod_val_add_one_mod_two hL h4 y
  simp only [Prod.mk_add_mk, add_zero, neelConf, ne_eq, decide_eq_decide]
  omega

/-- Product of two one-site operators at distinct sites. -/
private theorem siteOp_mul_siteOp_apply {V : Type*} [Fintype V] [DecidableEq V]
    {i j : V} (hij : i ≠ j) (m n : Matrix Bool Bool ℂ) (x y : Conf V) :
    (siteOp i m * siteOp j n) x y =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then m (x i) (y i) * n (x j) (y j) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hxy : ∀ k, k ≠ i → k ≠ j → x k = y k
  · rw [if_pos hxy]
    let z₀ : Conf V := Function.update x i (y i)
    rw [Finset.sum_eq_single z₀]
    · have h1 : ∀ k, k ≠ i → x k = z₀ k := fun k hk => by simp [z₀, hk]
      have h2 : ∀ k, k ≠ j → z₀ k = y k := by
        intro k hk
        by_cases hki : k = i
        · subst hki; simp [z₀]
        · simp [z₀, hki, hxy k hki hk]
      simp only [siteOp, if_pos h1, if_pos h2]
      have hzi : z₀ i = y i := by simp [z₀]
      have hzj : z₀ j = x j := by simp [z₀, hij.symm]
      rw [hzi, hzj]
    · intro z _ hzne
      by_cases h1 : ∀ k, k ≠ i → x k = z k
      · have h2 : ¬(∀ k, k ≠ j → z k = y k) := by
          intro h2
          apply hzne
          funext k
          by_cases hki : k = i
          · rw [hki]; simp [z₀, h2 i hij]
          · simp [z₀, hki, (h1 k hki).symm]
        simp [siteOp, h2]
      · simp [siteOp, h1]
    · intro h; exact absurd (Finset.mem_univ z₀) h
  · rw [if_neg hxy]
    apply Finset.sum_eq_zero
    intro z _
    by_cases h1 : ∀ k, k ≠ i → x k = z k
    · have h2 : ¬(∀ k, k ≠ j → z k = y k) := by
        intro h2
        apply hxy
        intro k hki hkj
        exact (h1 k hki).trans (h2 k hkj)
      simp [siteOp, h2]
    · simp [siteOp, h1]

/-- Sum of the three Pauli tensor-product entries at two sites. -/
private theorem sum_pauli_mul_pauli (s₁ t₁ s₂ t₂ : Bool) :
    ∑ a : Fin 3, (1 / 4 : ℂ) * (pauli a s₁ t₁ * pauli a s₂ t₂) =
      if t₁ = s₂ ∧ t₂ = s₁ then
        (if s₁ = s₂ then (1 / 4 : ℂ) else (1 / 2 : ℂ))
      else if t₁ = s₁ ∧ t₂ = s₂ then -(1 / 4 : ℂ)
      else 0 := by
  rw [Fin.sum_univ_three]
  cases s₁ <;> cases t₁ <;> cases s₂ <;> cases t₂ <;> simp [pauli, Complex.I_mul_I] <;> norm_num

/-- Explicit matrix entries of `exchange i j` for distinct sites `i ≠ j`. -/
private theorem exchange_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {i j : V} (hij : i ≠ j) (x y : Conf V) :
    exchange i j x y =
      if x i = x j then
        if y = x then (1 / 4 : ℂ) else 0
      else
        if y = x then -(1 / 4 : ℂ)
        else if y = x ∘ Equiv.swap i j then (1 / 2 : ℂ)
        else 0 := by
  have hex : exchange i j x y =
      ∑ a : Fin 3, (1 / 4 : ℂ) * (siteOp i (pauli a) * siteOp j (pauli a)) x y := by
    simp only [exchange, Matrix.sum_apply, spin, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hex]
  by_cases hxy : ∀ k, k ≠ i → k ≠ j → x k = y k
  · have hsum : ∑ a : Fin 3, (1 / 4 : ℂ) * (siteOp i (pauli a) * siteOp j (pauli a)) x y =
        ∑ a : Fin 3, (1 / 4 : ℂ) * (pauli a (x i) (y i) * pauli a (x j) (y j)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [siteOp_mul_siteOp_apply hij, if_pos hxy]
    rw [hsum, sum_pauli_mul_pauli]
    have hyx_iff : y = x ↔ y i = x i ∧ y j = x j := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨hi, hj⟩
        funext k
        by_cases hki : k = i
        · rw [hki, hi]
        · by_cases hkj : k = j
          · rw [hkj, hj]
          · exact (hxy k hki hkj).symm
    have hyswap_iff : y = x ∘ Equiv.swap i j ↔ y i = x j ∧ y j = x i := by
      constructor
      · rintro rfl; simp [Function.comp_apply]
      · rintro ⟨hi, hj⟩
        funext k
        simp only [Function.comp_apply]
        by_cases hki : k = i
        · rw [hki, Equiv.swap_apply_left, hi]
        · by_cases hkj : k = j
          · rw [hkj, Equiv.swap_apply_right, hj]
          · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
            exact (hxy k hki hkj).symm
    simp only [hyx_iff, hyswap_iff]
    have hb : ∀ b : Bool, b = false ∨ b = true := fun b => by cases b <;> simp
    rcases hb (x i) with h1 | h1 <;>
    rcases hb (y i) with h2 | h2 <;>
    rcases hb (x j) with h3 | h3 <;>
    rcases hb (y j) with h4 | h4 <;>
    simp [h1, h2, h3, h4]
  · have hzero : ∑ a : Fin 3, (1 / 4 : ℂ) * (siteOp i (pauli a) * siteOp j (pauli a)) x y = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      rw [siteOp_mul_siteOp_apply hij, if_neg hxy, mul_zero]
    rw [hzero]
    have hne1 : y ≠ x := by
      rintro rfl
      exact hxy fun _ _ _ => rfl
    have hne2 : y ≠ x ∘ Equiv.swap i j := by
      rintro rfl
      apply hxy
      intro k hki hkj
      simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
    simp [hne1, hne2]

/-- The Néel configuration gives `E_min(H_(0,L)) ≤ -N/2`. -/
theorem groundEnergy_le_neel (hL : Even L) (h4 : 4 ≤ L) : groundEnergy (hamiltonian L 0) ≤ -((L : ℝ) ^ 2 / 2) := by
  let x₀ : Conf (Site L) := neelConf
  let v : Conf (Site L) → ℂ := fun x => if x = x₀ then 1 else 0
  have hray := groundEnergy_le_rayleigh (hamiltonian_isHermitian (L := L) 0) v
  have hv1 : (star v ⬝ᵥ v).re = 1 := by
    have hdot : star v ⬝ᵥ v = 1 := by
      rw [dotProduct, Finset.sum_eq_single x₀]
      · simp [v]
      · intro x _ hx; simp [v, hx]
      · intro h; exact absurd (Finset.mem_univ x₀) h
    rw [hdot]
    simp
  have hv2 : star v ⬝ᵥ hamiltonian L 0 *ᵥ v = hamiltonian L 0 x₀ x₀ := by
    rw [dotProduct, Finset.sum_eq_single x₀]
    · simp only [Pi.star_apply, v, ↓reduceIte, star_one, one_mul, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single x₀]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ x₀) h
    · intro x _ hx; simp [v, hx]
    · intro h; exact absurd (Finset.mem_univ x₀) h
  have hham : hamiltonian L 0 x₀ x₀ = ((-((L : ℝ) ^ 2 / 2) : ℝ) : ℂ) := by
    have h1 : hamiltonian L 0 =
        ∑ i : Site L, (exchange i (i + (1, 0)) + exchange i (i + (0, 1))) := by
      simp [hamiltonian]
    rw [h1, Matrix.sum_apply]
    have hterm : ∀ i : Site L,
        (exchange i (i + (1, 0)) + exchange i (i + (0, 1))) x₀ x₀ = -(1 / 2 : ℂ) := by
      intro i
      rw [Matrix.add_apply,
        exchange_apply_of_ne (site_ne_add_horiz h4 i),
        exchange_apply_of_ne (site_ne_add_vert h4 i),
        if_neg (neelConf_horiz_ne hL h4 i),
        if_neg (neelConf_vert_ne hL h4 i),
        if_pos rfl, if_pos rfl]
      ring
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    simp only [Finset.sum_const, Finset.card_univ, Site, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  rw [hv1, mul_one, hv2, hham, Complex.ofReal_re] at hray
  exact hray

/-- Swapping two sites with opposite spins yields a distinct configuration. -/
private theorem swap_ne_self {V : Type*} [DecidableEq V] {u v : V} {x : Conf V} (h : x u ≠ x v) :
    x ∘ Equiv.swap u v ≠ x := by
  intro heq
  have := congrFun heq u
  simp at this
  exact h this.symm

/-- The diagonal projection onto configurations with opposite spins at `u` and `v`. -/
private noncomputable def oppOp (u v : Site L) : Op (Site L) := fun x y =>
  if x = y ∧ x u ≠ x v then 1 else 0

/-- For distinct sites `u ≠ v`, the opposite-spin projection dominates the singlet projector `1/4 - S_u · S_v`. -/
private theorem oppOp_sub_singlet_posSemidef {u v : Site L} (huv : u ≠ v) :
    (oppOp u v - ((1 / 4 : ℂ) • (1 : Op (Site L)) - exchange u v)).PosSemidef := by
  let M : Op (Site L) := oppOp u v - ((1 / 4 : ℂ) • (1 : Op (Site L)) - exchange u v)
  have hM : ∀ x y : Conf (Site L), M x y =
      if x u ≠ x v ∧ (y = x ∨ y = x ∘ Equiv.swap u v) then (1 / 2 : ℂ) else 0 := by
    intro x y
    change oppOp u v x y - (((1 / 4 : ℂ) • (1 : Op (Site L))) x y - exchange u v x y) = _
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, exchange_apply_of_ne huv]
    simp only [oppOp]
    by_cases hne : x u = x v
    · simp only [hne, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, Ne.symm hyx]
    · have hswap : x ∘ Equiv.swap u v ≠ x := swap_ne_self hne
      simp only [hne, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
      by_cases hyx : y = x
      · subst hyx
        simp
        norm_num
      · by_cases hys : y = x ∘ Equiv.swap u v
        · subst hys
          simp [hswap, hswap.symm]
        · simp [hyx, Ne.symm hyx, hys]
  have hM_herm : Mᴴ = M := by
    ext x y
    rw [Matrix.conjTranspose_apply, hM y x, hM x y]
    have hiff : (y u ≠ y v ∧ (x = y ∨ x = y ∘ Equiv.swap u v)) ↔
        (x u ≠ x v ∧ (y = x ∨ y = x ∘ Equiv.swap u v)) := by
      have himp : ∀ a b : Conf (Site L),
          a u ≠ a v ∧ (b = a ∨ b = a ∘ Equiv.swap u v) →
          b u ≠ b v ∧ (a = b ∨ a = b ∘ Equiv.swap u v) := by
        intro a b ⟨hab, hcases⟩
        rcases hcases with rfl | rfl
        · exact ⟨hab, Or.inl rfl⟩
        · refine ⟨by simp [Function.comp_apply, Ne.symm hab], Or.inr ?_⟩
          funext k
          simp [Function.comp_apply]
      exact ⟨himp y x, himp x y⟩
    by_cases h : x u ≠ x v ∧ (y = x ∨ y = x ∘ Equiv.swap u v)
    · rw [if_pos (hiff.mpr h), if_pos h]
      simp
    · rw [if_neg (mt hiff.mp h), if_neg h]
      simp
  have hM_sq : M * M = M := by
    ext x y
    rw [Matrix.mul_apply, hM x y]
    by_cases hne : x u ≠ x v
    · let x' : Conf (Site L) := x ∘ Equiv.swap u v
      have hswap : x' ≠ x := swap_ne_self hne
      have hne' : x' u ≠ x' v := by simp [x', Function.comp_apply, Ne.symm hne]
      have hback : x' ∘ Equiv.swap u v = x := by funext k; simp [x', Function.comp_apply]
      have hsum : ∑ z : Conf (Site L), M x z * M z y = M x x * M x y + M x x' * M x' y := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hswap, Finset.mem_univ x'⟩)]
        have hzero : ∑ z ∈ (Finset.univ.erase x).erase x', M x z * M z y = 0 := by
          apply Finset.sum_eq_zero
          intro z hz
          have hz1 : z ≠ x' := (Finset.mem_erase.mp hz).1
          have hz2 : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          have hzx : ¬(x u ≠ x v ∧ (z = x ∨ z = x ∘ Equiv.swap u v)) := by
            intro ⟨_, hc⟩
            exact hc.elim hz2 hz1
          rw [hM x z, if_neg hzx, zero_mul]
        rw [hzero, add_zero]
      rw [hsum, hM x x, hM x x', hM x y, hM x' y]
      have h1 : x u ≠ x v ∧ (x = x ∨ x = x ∘ Equiv.swap u v) := ⟨hne, Or.inl rfl⟩
      have h2 : x u ≠ x v ∧ (x' = x ∨ x' = x ∘ Equiv.swap u v) := ⟨hne, Or.inr rfl⟩
      rw [if_pos h1, if_pos h2, hback]
      by_cases hyx : y = x
      · rw [hyx, if_pos h1, if_pos ⟨hne', Or.inr rfl⟩]
        norm_num
      · by_cases hys : y = x'
        · rw [hys, if_pos h2, if_pos ⟨hne', Or.inl rfl⟩]
          norm_num
        · have h3 : ¬(x u ≠ x v ∧ (y = x ∨ y = x ∘ Equiv.swap u v)) :=
            fun ⟨_, hc⟩ => hc.elim hyx hys
          have h4 : ¬(x' u ≠ x' v ∧ (y = x' ∨ y = x)) :=
            fun ⟨_, hc⟩ => hc.elim hys hyx
          rw [if_neg h3, if_neg h4]
          norm_num
    · rw [if_neg (fun h => hne h.1)]
      apply Finset.sum_eq_zero
      intro z _
      rw [hM x z, if_neg (fun h => hne h.1), zero_mul]
  change M.PosSemidef
  have hM_prod : M = Mᴴ * M := by rw [hM_herm, hM_sq]
  rw [hM_prod]
  exact Matrix.posSemidef_conjTranspose_mul_self M

/-- When `energyDefect ρ ≤ 1 / 2`, the sum of the mean horizontal and vertical opposite-spin probabilities is at least `1 / 2`. -/
private theorem oppOp_avg_ge_half (hL : Even L) (h4 : 4 ≤ L) {ρ : Op (Site L)} (hρ : IsState ρ)
    (hδ : energyDefect ρ ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ (1 / (L : ℝ) ^ 2) * ∑ i : Site L, (ρ * oppOp i (i + (1, 0))).trace.re +
      (1 / (L : ℝ) ^ 2) * ∑ i : Site L, (ρ * oppOp i (i + (0, 1))).trace.re := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL2_pos : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hneel := groundEnergy_le_neel hL h4
  have htr_ham_le : (ρ * hamiltonian L 0).trace.re ≤ 0 := by
    unfold energyDefect at hδ
    rw [div_le_iff₀ hL2_pos] at hδ
    linarith
  have htr_sum : ∀ (s : Finset (Site L)) (g : Site L → Op (Site L)),
      (∑ i ∈ s, g i).trace = ∑ i ∈ s, (g i).trace := by
    intro s g
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
    exact Finset.sum_comm
  have hham0 : hamiltonian L 0 =
      ∑ i : Site L, (exchange i (i + (1, 0)) + exchange i (i + (0, 1))) := by
    simp [hamiltonian]
  have hham_tr : (ρ * hamiltonian L 0).trace.re =
      (∑ i : Site L, (ρ * exchange i (i + (1, 0))).trace.re) +
      (∑ i : Site L, (ρ * exchange i (i + (0, 1))).trace.re) := by
    rw [hham0, Finset.mul_sum, htr_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_add, Matrix.trace_add, Complex.add_re]
  have hbond_le : ∀ u v : Site L, u ≠ v →
      (1 / 4 : ℝ) - (ρ * exchange u v).trace.re ≤ (ρ * oppOp u v).trace.re := by
    intro u v huv
    have hmono := trace_mul_mono hρ.1 (oppOp_sub_singlet_posSemidef huv)
    have hlhs : (ρ * ((1 / 4 : ℂ) • (1 : Op (Site L)) - exchange u v)).trace.re =
        (1 / 4 : ℝ) - (ρ * exchange u v).trace.re := by
      rw [mul_sub, Matrix.trace_sub, Complex.sub_re, hρ.trace_mul_smul_one]
      have hre : ((1 / 4 : ℂ)).re = (1 / 4 : ℝ) := by
        rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
      rw [hre]
    linarith
  have hH_le : (L : ℝ) ^ 2 / 4 - ∑ i : Site L, (ρ * exchange i (i + (1, 0))).trace.re ≤
      ∑ i : Site L, (ρ * oppOp i (i + (1, 0))).trace.re := by
    have hsum : ∑ i : Site L, ((1 / 4 : ℝ) - (ρ * exchange i (i + (1, 0))).trace.re) ≤
        ∑ i : Site L, (ρ * oppOp i (i + (1, 0))).trace.re :=
      Finset.sum_le_sum fun i _ => hbond_le i (i + (1, 0)) (site_ne_add_horiz h4 i)
    rw [Finset.sum_sub_distrib] at hsum
    have hconst : ∑ _i : Site L, (1 / 4 : ℝ) = (L : ℝ) ^ 2 / 4 := by
      simp only [Finset.sum_const, Finset.card_univ, Site, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
      push_cast
      ring
    linarith
  have hV_le : (L : ℝ) ^ 2 / 4 - ∑ i : Site L, (ρ * exchange i (i + (0, 1))).trace.re ≤
      ∑ i : Site L, (ρ * oppOp i (i + (0, 1))).trace.re := by
    have hsum : ∑ i : Site L, ((1 / 4 : ℝ) - (ρ * exchange i (i + (0, 1))).trace.re) ≤
        ∑ i : Site L, (ρ * oppOp i (i + (0, 1))).trace.re :=
      Finset.sum_le_sum fun i _ => hbond_le i (i + (0, 1)) (site_ne_add_vert h4 i)
    rw [Finset.sum_sub_distrib] at hsum
    have hconst : ∑ _i : Site L, (1 / 4 : ℝ) = (L : ℝ) ^ 2 / 4 := by
      simp only [Finset.sum_const, Finset.card_univ, Site, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
      push_cast
      ring
    linarith
  have htot : (L : ℝ) ^ 2 / 2 ≤
      (∑ i : Site L, (ρ * oppOp i (i + (1, 0))).trace.re) +
      (∑ i : Site L, (ρ * oppOp i (i + (0, 1))).trace.re) := by
    linarith
  have hmul : (1 / (L : ℝ) ^ 2) * ((L : ℝ) ^ 2 / 2) ≤
      (1 / (L : ℝ) ^ 2) * ((∑ i : Site L, (ρ * oppOp i (i + (1, 0))).trace.re) +
        (∑ i : Site L, (ρ * oppOp i (i + (0, 1))).trace.re)) :=
    mul_le_mul_of_nonneg_left htot (by positivity)
  have hL2_ne : (L : ℝ) ^ 2 ≠ 0 := ne_of_gt hL2_pos
  have hlhs : (1 / (L : ℝ) ^ 2) * ((L : ℝ) ^ 2 / 2) = 1 / 2 := by
    field_simp <;> ring
  rw [hlhs, mul_add] at hmul
  exact hmul

/-- The Marshall gauge sign squares to `1`. -/
private theorem gaugeSign_mul_self (x : Conf (Site L)) : gaugeSign x * gaugeSign x = 1 := by
  unfold gaugeSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  split_ifs <;> norm_num

/-- Diagonal opposite-spin projections are invariant under the Marshall gauge. -/
private theorem gauge_oppOp (u v : Site L) : gauge (oppOp u v) = oppOp u v := by
  ext x y
  simp only [gauge, oppOp]
  by_cases h : x = y ∧ x u ≠ x v
  · rcases h with ⟨rfl, hne⟩
    simp [hne, gaugeSign_mul_self]
  · simp [h]

/-- Swapping two sites of a core changes a configuration iff the two spins are opposite. -/
private theorem swapConf_ne_iff {C : Finset (ℤ × ℤ)} {c c' : ℤ × ℤ} (hc : c ∈ C) (hc' : c' ∈ C)
    (u : Conf C) :
    u ∘ Equiv.swap (⟨c, hc⟩ : C) ⟨c', hc'⟩ ≠ u ↔ u ⟨c, hc⟩ ≠ u ⟨c', hc'⟩ := by
  constructor
  · intro hne heq
    apply hne
    funext k
    simp only [Function.comp_apply]
    by_cases hk1 : k = ⟨c, hc⟩
    · rw [hk1, Equiv.swap_apply_left]; exact heq.symm
    · by_cases hk2 : k = ⟨c', hc'⟩
      · rw [hk2, Equiv.swap_apply_right]; exact heq
      · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
  · exact swap_ne_self

/-- Placing the active projection of a two-site swap gives the opposite-spin projection on the shifted pair. -/
private theorem place_activeOp_swap {C : Finset (ℤ × ℤ)} {c c' : ℤ × ℤ}
    (hc : c ∈ C) (hc' : c' ∈ C) (t : Site L) :
    place (activeOp (fun u : Conf C => u ∘ Equiv.swap (⟨c, hc⟩ : C) ⟨c', hc'⟩)) t =
      oppOp (shift t c) (shift t c') := by
  ext x y
  simp only [place, activeOp, oppOp]
  by_cases h : x = y ∧ x (shift t c) ≠ x (shift t c')
  · rcases h with ⟨rfl, hne⟩
    have h1 : ∀ j, (∀ a ∈ C, j ≠ shift t a) → x j = x j := fun _ _ => rfl
    have h2 : (fun a : C => x (shift t a)) = (fun a : C => x (shift t a)) ∧
        (fun a : C => x (shift t a)) ∘ Equiv.swap (⟨c, hc⟩ : C) ⟨c', hc'⟩ ≠
          (fun a : C => x (shift t a)) :=
      ⟨rfl, (swapConf_ne_iff hc hc' (fun a : C => x (shift t a))).mpr hne⟩
    rw [if_pos h1, if_pos h2, if_pos ⟨rfl, hne⟩]
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso
      apply h
      rcases h2 with ⟨h2eq, h2ne⟩
      have hxy : x = y := by
        funext j
        by_cases hj : ∃ a ∈ C, j = shift t a
        · rcases hj with ⟨a, ha, rfl⟩
          exact congrFun h2eq ⟨a, ha⟩
        · push_neg at hj
          exact h1 j hj
      exact ⟨hxy, (swapConf_ne_iff hc hc' (fun a : C => x (shift t a))).mp h2ne⟩
    · rfl
    · rfl

/-- Under `meanProb C ρ`, the probability that two sites `c, c' ∈ C` separated by displacement `d` have opposite spins equals the torus average of `oppOp i (i + d)`. -/
private theorem sum_opp_bond_meanProb {C : Finset (ℤ × ℤ)} (hC : Set.InjOn (shift (0 : Site L)) C)
    (ρ : Op (Site L)) {c c' : ℤ × ℤ} (hc : c ∈ C) (hc' : c' ∈ C) (d : Site L)
    (hd : ∀ t : Site L, shift t c' = shift t c + d) :
    ∑ u : Conf C, (if u ⟨c, hc⟩ ≠ u ⟨c', hc'⟩ then (1 : ℝ) else 0) * meanProb C ρ u =
      (1 / (L : ℝ) ^ 2) * ∑ i : Site L, (ρ * oppOp i (i + d)).trace.re := by
  let f : Conf C → Conf C := fun u => u ∘ Equiv.swap (⟨c, hc⟩ : C) ⟨c', hc'⟩
  have h1 : ∑ u : Conf C, (if u ⟨c, hc⟩ ≠ u ⟨c', hc'⟩ then (1 : ℝ) else 0) * meanProb C ρ u =
      meanOver univ ρ (activeOp f) := by
    rw [meanOver_activeOp_eq hC f ρ]
    apply Finset.sum_congr rfl
    intro u _
    have hiff : f u ≠ u ↔ u ⟨c, hc⟩ ≠ u ⟨c', hc'⟩ := swapConf_ne_iff hc hc' u
    by_cases h : u ⟨c, hc⟩ ≠ u ⟨c', hc'⟩
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  have hcard : ((Finset.univ : Finset (Site L)).card : ℝ) = (L : ℝ) ^ 2 := by
    simp only [Finset.card_univ, Site, Fintype.card_prod, ZMod.card]
    push_cast
    ring
  rw [h1, meanOver, hcard]
  congr 1
  have hstep : ∀ t : Site L,
      (ρ * gauge (place (activeOp f) t)).trace.re =
        (ρ * oppOp (shift t c) (shift t c + d)).trace.re := by
    intro t
    rw [place_activeOp_swap hc hc' t, gauge_oppOp, hd t]
  rw [Finset.sum_congr rfl fun t _ => hstep t]
  let e : Site L ≃ Site L := Equiv.addRight ((c.1 : ZMod L), (c.2 : ZMod L))
  have he : ∀ t : Site L, e t = shift t c := fun t => by
    ext <;> simp [e, shift]
  exact Fintype.sum_equiv e _ _ fun t => by rw [he t]

/-- The `w × w` lattice square anchored at `a`. -/
private def square (a : ℤ × ℤ) (w : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico a.1 (a.1 + w) ×ˢ Finset.Ico a.2 (a.2 + w)

/-- Left endpoints of horizontal bonds inside `square a w`. -/
private def horizBonds (a : ℤ × ℤ) (w : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico a.1 (a.1 + (w - 1 : ℕ)) ×ˢ Finset.Ico a.2 (a.2 + w)

/-- Bottom endpoints of vertical bonds inside `square a w`. -/
private def vertBonds (a : ℤ × ℤ) (w : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico a.1 (a.1 + w) ×ˢ Finset.Ico a.2 (a.2 + (w - 1 : ℕ))

private theorem square_card (a : ℤ × ℤ) (w : ℕ) : (square a w).card = w ^ 2 := by
  simp only [square, Finset.card_product, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast, sq]

private theorem horizBonds_card (a : ℤ × ℤ) (w : ℕ) : (horizBonds a w).card = w * (w - 1) := by
  simp only [horizBonds, Finset.card_product, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
  exact Nat.mul_comm _ _

private theorem vertBonds_card (a : ℤ × ℤ) (w : ℕ) : (vertBonds a w).card = w * (w - 1) := by
  simp only [vertBonds, Finset.card_product, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]

private theorem horizBonds_mem_left {a c : ℤ × ℤ} {w : ℕ} (hc : c ∈ horizBonds a w) :
    c ∈ square a w := by
  simp only [horizBonds, square, Finset.mem_product, Finset.mem_Ico] at hc ⊢
  omega

private theorem horizBonds_mem_right {a c : ℤ × ℤ} {w : ℕ} (hw : 1 ≤ w) (hc : c ∈ horizBonds a w) :
    (c.1 + 1, c.2) ∈ square a w := by
  simp only [horizBonds, square, Finset.mem_product, Finset.mem_Ico] at hc ⊢
  omega

private theorem vertBonds_mem_left {a c : ℤ × ℤ} {w : ℕ} (hc : c ∈ vertBonds a w) :
    c ∈ square a w := by
  simp only [vertBonds, square, Finset.mem_product, Finset.mem_Ico] at hc ⊢
  omega

private theorem vertBonds_mem_right {a c : ℤ × ℤ} {w : ℕ} (hw : 1 ≤ w) (hc : c ∈ vertBonds a w) :
    (c.1, c.2 + 1) ∈ square a w := by
  simp only [vertBonds, square, Finset.mem_product, Finset.mem_Ico] at hc ⊢
  omega

/-- A square of side `w < L` embeds injectively into the torus of side `L`. -/
private theorem square_injOn {w : ℕ} (hwL : w < L) (a : ℤ × ℤ) :
    Set.InjOn (shift (0 : Site L)) (square a w) := by
  intro c hc d hd hcd
  simp only [Finset.mem_coe, square, Finset.mem_product, Finset.mem_Ico] at hc hd
  have h1 : ((d.1 - c.1 : ℤ) : ZMod L) = 0 := by
    have := congrArg Prod.fst hcd
    simp only [shift, Prod.fst_zero, zero_add] at this
    push_cast
    rw [this, sub_self]
  have h2 : ((d.2 - c.2 : ℤ) : ZMod L) = 0 := by
    have := congrArg Prod.snd hcd
    simp only [shift, Prod.snd_zero, zero_add] at this
    push_cast
    rw [this, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  have hwL' : (w : ℤ) < (L : ℤ) := by exact_mod_cast hwL
  have hLpos : (0 : ℤ) < (L : ℤ) := by omega
  have hd1 : -(L : ℤ) < d.1 - c.1 ∧ d.1 - c.1 < (L : ℤ) := by omega
  have hd2 : -(L : ℤ) < d.2 - c.2 ∧ d.2 - c.2 < (L : ℤ) := by omega
  have hk1_0 : k1 = 0 := by
    by_contra h
    have : k1 ≤ -1 ∨ 1 ≤ k1 := by omega
    rcases this with h | h <;> nlinarith
  have hk2_0 : k2 = 0 := by
    by_contra h
    have : k2 ≤ -1 ∨ 1 ≤ k2 := by omega
    rcases this with h | h <;> nlinarith
  rw [hk1_0, mul_zero] at hk1
  rw [hk2_0, mul_zero] at hk2
  ext <;> omega

/-- Value of a configuration `u : Conf C` at a lattice point, defaulting to `false` outside `C`. -/
private def spinAt {C : Finset (ℤ × ℤ)} (u : Conf C) (c : ℤ × ℤ) : Bool :=
  if h : c ∈ C then u ⟨c, h⟩ else false

/-- Number of internal nearest-neighbor bonds of `square a w` with opposite spins in `u`. -/
private def oppCount (a : ℤ × ℤ) (w : ℕ) (u : Conf (square a w)) : ℕ :=
  ((horizBonds a w).filter fun c => spinAt u c ≠ spinAt u (c.1 + 1, c.2)).card +
  ((vertBonds a w).filter fun c => spinAt u c ≠ spinAt u (c.1, c.2 + 1)).card

private theorem card_filter_spinAt {C : Finset (ℤ × ℤ)} (u : Conf C) (b : Bool) :
    (C.filter fun c => spinAt u c = b).card = (Finset.univ.filter fun c : C => u c = b).card := by
  refine Finset.card_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).1⟩) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [spinAt, hc.1] using hc.2
  · intro c₁ _ c₂ _ h
    exact congrArg Subtype.val h
  · intro c hc
    rw [Finset.mem_filter] at hc
    refine ⟨c.1, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨c.2, by simpa [spinAt, c.2] using hc.2⟩

private theorem card_filter_false {C : Finset (ℤ × ℤ)} (u : Conf C) :
    (Finset.univ.filter fun c : C => u c = false).card = C.card - upCount u := by
  have hadd : (Finset.univ.filter fun c : C => u c = true).card +
      (Finset.univ.filter fun c : C => u c = false).card = C.card := by
    rw [← Finset.card_union_of_disjoint]
    · have hunion : (Finset.univ.filter fun c : C => u c = true) ∪
          (Finset.univ.filter fun c : C => u c = false) = Finset.univ := by
        ext c
        cases h : u c <;> simp [h]
      rw [hunion, Finset.card_univ, Fintype.card_coe]
    · rw [Finset.disjoint_left]
      intro c h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2
      exact Bool.noConfusion h2
  unfold upCount
  omega

/-- Every bond with opposite spins has an endpoint with spin `b`, and each site lies in at most four internal bonds. -/
private theorem oppCount_le_four_mul_bool {a : ℤ × ℤ} {w : ℕ} (hw : 1 ≤ w)
    (u : Conf (square a w)) (b : Bool) :
    oppCount a w u ≤ 4 * (Finset.univ.filter fun c : square a w => u c = b).card := by
  set S := (square a w).filter fun c => spinAt u c = b
  have hS : S.card = (Finset.univ.filter fun c : square a w => u c = b).card :=
    card_filter_spinAt u b
  have hH : ((horizBonds a w).filter fun c => spinAt u c ≠ spinAt u (c.1 + 1, c.2)).card ≤ 2 * S.card := by
    have hsub : ((horizBonds a w).filter fun c => spinAt u c ≠ spinAt u (c.1 + 1, c.2)) ⊆
        ((horizBonds a w).filter fun c => spinAt u c = b) ∪
        ((horizBonds a w).filter fun c => spinAt u (c.1 + 1, c.2) = b) := by
      intro c hc
      simp only [Finset.mem_union, Finset.mem_filter] at hc ⊢
      rcases hc with ⟨hc1, hc2⟩
      cases h1 : spinAt u c <;> cases h2 : spinAt u (c.1 + 1, c.2) <;> cases b <;> simp_all
    have h1 : ((horizBonds a w).filter fun c => spinAt u c = b).card ≤ S.card := by
      apply Finset.card_le_card
      intro c hc
      simp only [Finset.mem_filter, S] at hc ⊢
      exact ⟨horizBonds_mem_left hc.1, hc.2⟩
    have h2 : ((horizBonds a w).filter fun c => spinAt u (c.1 + 1, c.2) = b).card ≤ S.card := by
      apply Finset.card_le_card_of_injOn (fun c => (c.1 + 1, c.2))
      · intro c hc
        simp only [Finset.mem_coe, Finset.mem_filter, S] at hc ⊢
        exact ⟨horizBonds_mem_right hw hc.1, hc.2⟩
      · intro c _ d _ hcd
        have hf := congrArg Prod.fst hcd
        have hs := congrArg Prod.snd hcd
        dsimp only at hf hs
        exact Prod.ext (by omega) hs
    calc ((horizBonds a w).filter fun c => spinAt u c ≠ spinAt u (c.1 + 1, c.2)).card
        ≤ (((horizBonds a w).filter fun c => spinAt u c = b) ∪
            ((horizBonds a w).filter fun c => spinAt u (c.1 + 1, c.2) = b)).card :=
          Finset.card_le_card hsub
      _ ≤ ((horizBonds a w).filter fun c => spinAt u c = b).card +
            ((horizBonds a w).filter fun c => spinAt u (c.1 + 1, c.2) = b).card :=
          Finset.card_union_le _ _
      _ ≤ 2 * S.card := by omega
  have hV : ((vertBonds a w).filter fun c => spinAt u c ≠ spinAt u (c.1, c.2 + 1)).card ≤ 2 * S.card := by
    have hsub : ((vertBonds a w).filter fun c => spinAt u c ≠ spinAt u (c.1, c.2 + 1)) ⊆
        ((vertBonds a w).filter fun c => spinAt u c = b) ∪
        ((vertBonds a w).filter fun c => spinAt u (c.1, c.2 + 1) = b) := by
      intro c hc
      simp only [Finset.mem_union, Finset.mem_filter] at hc ⊢
      rcases hc with ⟨hc1, hc2⟩
      cases h1 : spinAt u c <;> cases h2 : spinAt u (c.1, c.2 + 1) <;> cases b <;> simp_all
    have h1 : ((vertBonds a w).filter fun c => spinAt u c = b).card ≤ S.card := by
      apply Finset.card_le_card
      intro c hc
      simp only [Finset.mem_filter, S] at hc ⊢
      exact ⟨vertBonds_mem_left hc.1, hc.2⟩
    have h2 : ((vertBonds a w).filter fun c => spinAt u (c.1, c.2 + 1) = b).card ≤ S.card := by
      apply Finset.card_le_card_of_injOn (fun c => (c.1, c.2 + 1))
      · intro c hc
        simp only [Finset.mem_coe, Finset.mem_filter, S] at hc ⊢
        exact ⟨vertBonds_mem_right hw hc.1, hc.2⟩
      · intro c _ d _ hcd
        have hf := congrArg Prod.fst hcd
        have hs := congrArg Prod.snd hcd
        dsimp only at hf hs
        exact Prod.ext hf (by omega)
    calc ((vertBonds a w).filter fun c => spinAt u c ≠ spinAt u (c.1, c.2 + 1)).card
        ≤ (((vertBonds a w).filter fun c => spinAt u c = b) ∪
            ((vertBonds a w).filter fun c => spinAt u (c.1, c.2 + 1) = b)).card :=
          Finset.card_le_card hsub
      _ ≤ ((vertBonds a w).filter fun c => spinAt u c = b).card +
            ((vertBonds a w).filter fun c => spinAt u (c.1, c.2 + 1) = b).card :=
          Finset.card_union_le _ _
      _ ≤ 2 * S.card := by omega
  unfold oppCount
  omega

/-- The number of opposite-spin internal bonds is at most four times the count of the rarer spin. -/
private theorem oppCount_le_four_mul_min {a : ℤ × ℤ} {w : ℕ} (hw : 1 ≤ w)
    (u : Conf (square a w)) :
    oppCount a w u ≤ 4 * min (upCount u) (w ^ 2 - upCount u) := by
  have h1 : oppCount a w u ≤ 4 * upCount u := oppCount_le_four_mul_bool hw u true
  have h2 : oppCount a w u ≤ 4 * (w ^ 2 - upCount u) := by
    have := oppCount_le_four_mul_bool hw u false
    rwa [card_filter_false, square_card] at this
  by_cases h : upCount u ≤ w ^ 2 - upCount u
  · rw [min_eq_left h]; exact h1
  · rw [min_eq_right (le_of_not_ge h)]; exact h2

/-- Mean number of opposite-spin bonds inside `square a w` under `meanProb`. -/
private theorem sum_oppCount_meanProb (a : ℤ × ℤ) {w : ℕ} (hw : 1 ≤ w) (hwL : w < L) (ρ : Op (Site L)) :
    ∑ u : Conf (square a w), (oppCount a w u : ℝ) * meanProb (square a w) ρ u =
      ((w * (w - 1) : ℕ) : ℝ) *
        ((1 / (L : ℝ) ^ 2) * ∑ i : Site L, (ρ * oppOp i (i + (1, 0))).trace.re +
         (1 / (L : ℝ) ^ 2) * ∑ i : Site L, (ρ * oppOp i (i + (0, 1))).trace.re) := by
  have hC : Set.InjOn (shift (0 : Site L)) (square a w) := square_injOn hwL a
  have hcast : ∀ u : Conf (square a w), (oppCount a w u : ℝ) =
      (∑ c ∈ horizBonds a w, if spinAt u c ≠ spinAt u (c.1 + 1, c.2) then (1 : ℝ) else 0) +
      (∑ c ∈ vertBonds a w, if spinAt u c ≠ spinAt u (c.1, c.2 + 1) then (1 : ℝ) else 0) := by
    intro u
    simp only [oppCount, Nat.cast_add, Finset.card_filter, Nat.cast_sum]
    congr 1 <;> (apply Finset.sum_congr rfl; intro c _; split_ifs <;> simp)
  have hH : ∑ u : Conf (square a w),
      (∑ c ∈ horizBonds a w, if spinAt u c ≠ spinAt u (c.1 + 1, c.2) then (1 : ℝ) else 0) *
        meanProb (square a w) ρ u =
      ((w * (w - 1) : ℕ) : ℝ) *
        ((1 / (L : ℝ) ^ 2) * ∑ i : Site L, (ρ * oppOp i (i + (1, 0))).trace.re) := by
    calc ∑ u : Conf (square a w),
          (∑ c ∈ horizBonds a w, if spinAt u c ≠ spinAt u (c.1 + 1, c.2) then (1 : ℝ) else 0) *
            meanProb (square a w) ρ u
        = ∑ u : Conf (square a w), ∑ c ∈ horizBonds a w,
            (if spinAt u c ≠ spinAt u (c.1 + 1, c.2) then (1 : ℝ) else 0) *
              meanProb (square a w) ρ u :=
          Finset.sum_congr rfl fun u _ => Finset.sum_mul _ _ _
      _ = ∑ c ∈ horizBonds a w, ∑ u : Conf (square a w),
            (if spinAt u c ≠ spinAt u (c.1 + 1, c.2) then (1 : ℝ) else 0) *
              meanProb (square a w) ρ u := Finset.sum_comm
      _ = ∑ _c ∈ horizBonds a w,
            ((1 / (L : ℝ) ^ 2) * ∑ i : Site L, (ρ * oppOp i (i + (1, 0))).trace.re) := by
          apply Finset.sum_congr rfl
          intro c hc
          have hc1 : c ∈ square a w := horizBonds_mem_left hc
          have hc2 : (c.1 + 1, c.2) ∈ square a w := horizBonds_mem_right hw hc
          have hcongr : ∑ u : Conf (square a w),
              (if spinAt u c ≠ spinAt u (c.1 + 1, c.2) then (1 : ℝ) else 0) *
                meanProb (square a w) ρ u =
              ∑ u : Conf (square a w),
                (if u ⟨c, hc1⟩ ≠ u ⟨(c.1 + 1, c.2), hc2⟩ then (1 : ℝ) else 0) *
                  meanProb (square a w) ρ u := by
            apply Finset.sum_congr rfl
            intro u _
            simp [spinAt, hc1, hc2]
          rw [hcongr]
          exact sum_opp_bond_meanProb hC ρ hc1 hc2 (1, 0) fun t => by ext <;> simp [shift, add_assoc]
      _ = ((w * (w - 1) : ℕ) : ℝ) *
            ((1 / (L : ℝ) ^ 2) * ∑ i : Site L, (ρ * oppOp i (i + (1, 0))).trace.re) := by
          simp [horizBonds_card]
  have hV : ∑ u : Conf (square a w),
      (∑ c ∈ vertBonds a w, if spinAt u c ≠ spinAt u (c.1, c.2 + 1) then (1 : ℝ) else 0) *
        meanProb (square a w) ρ u =
      ((w * (w - 1) : ℕ) : ℝ) *
        ((1 / (L : ℝ) ^ 2) * ∑ i : Site L, (ρ * oppOp i (i + (0, 1))).trace.re) := by
    calc ∑ u : Conf (square a w),
          (∑ c ∈ vertBonds a w, if spinAt u c ≠ spinAt u (c.1, c.2 + 1) then (1 : ℝ) else 0) *
            meanProb (square a w) ρ u
        = ∑ u : Conf (square a w), ∑ c ∈ vertBonds a w,
            (if spinAt u c ≠ spinAt u (c.1, c.2 + 1) then (1 : ℝ) else 0) *
              meanProb (square a w) ρ u :=
          Finset.sum_congr rfl fun u _ => Finset.sum_mul _ _ _
      _ = ∑ c ∈ vertBonds a w, ∑ u : Conf (square a w),
            (if spinAt u c ≠ spinAt u (c.1, c.2 + 1) then (1 : ℝ) else 0) *
              meanProb (square a w) ρ u := Finset.sum_comm
      _ = ∑ _c ∈ vertBonds a w,
            ((1 / (L : ℝ) ^ 2) * ∑ i : Site L, (ρ * oppOp i (i + (0, 1))).trace.re) := by
          apply Finset.sum_congr rfl
          intro c hc
          have hc1 : c ∈ square a w := vertBonds_mem_left hc
          have hc2 : (c.1, c.2 + 1) ∈ square a w := vertBonds_mem_right hw hc
          have hcongr : ∑ u : Conf (square a w),
              (if spinAt u c ≠ spinAt u (c.1, c.2 + 1) then (1 : ℝ) else 0) *
                meanProb (square a w) ρ u =
              ∑ u : Conf (square a w),
                (if u ⟨c, hc1⟩ ≠ u ⟨(c.1, c.2 + 1), hc2⟩ then (1 : ℝ) else 0) *
                  meanProb (square a w) ρ u := by
            apply Finset.sum_congr rfl
            intro u _
            simp [spinAt, hc1, hc2]
          rw [hcongr]
          exact sum_opp_bond_meanProb hC ρ hc1 hc2 (0, 1) fun t => by ext <;> simp [shift, add_assoc]
      _ = ((w * (w - 1) : ℕ) : ℝ) *
            ((1 / (L : ℝ) ^ 2) * ∑ i : Site L, (ρ * oppOp i (i + (0, 1))).trace.re) := by
          simp [vertBonds_card]
  calc ∑ u : Conf (square a w), (oppCount a w u : ℝ) * meanProb (square a w) ρ u
      = ∑ u : Conf (square a w),
          ((∑ c ∈ horizBonds a w, if spinAt u c ≠ spinAt u (c.1 + 1, c.2) then (1 : ℝ) else 0) *
            meanProb (square a w) ρ u +
           (∑ c ∈ vertBonds a w, if spinAt u c ≠ spinAt u (c.1, c.2 + 1) then (1 : ℝ) else 0) *
            meanProb (square a w) ρ u) :=
        Finset.sum_congr rfl fun u _ => by rw [hcast u, add_mul]
    _ = _ := by rw [Finset.sum_add_distrib, hH, hV, ← mul_add]

/-- **Many spins of both kinds.** Let `C` be a square of side `w` with `w (w - 1) ≥ 16 q`, and `δ ≤ 1/2`. By (4.1) the bond projectors have the mean `ω(L)/(2N) = (λ/N - δ)/2 ≥ 1/4`, so the
`2 w (w - 1)` bonds inside of `C` have together at least the mean `w (w - 1)/2`. A bond projector is at most the projection on opposite spins, and a configuration with `K` spins of the
rarer kind has at most `4 K` bonds with opposite spins. So the mean of `K` is at least `2 q`, and since `K ≤ w^2` some configuration with `K ≥ q` has at least the probability `q / (w^2 2^(w^2))`. -/
theorem exists_populated (hL : Even L) (h4 : 4 ≤ L) {w q : ℕ} (hq : 1 ≤ q) (hw : 16 * q ≤ w * (w - 1)) (hwL : w < L) (a : ℤ × ℤ) {ρ : Op (Site L)} (hρ : IsState ρ)
    (hδ : energyDefect ρ ≤ 1 / 2) :
    ∃ u : Conf (Finset.Ico a.1 (a.1 + w) ×ˢ Finset.Ico a.2 (a.2 + w)), q ≤ upCount u ∧ q ≤ w ^ 2 - upCount u ∧
      (q : ℝ) / (w ^ 2 * 2 ^ (w ^ 2)) ≤ meanProb (Finset.Ico a.1 (a.1 + w) ×ˢ Finset.Ico a.2 (a.2 + w)) ρ u := by
  change ∃ u : Conf (square a w), q ≤ upCount u ∧ q ≤ w ^ 2 - upCount u ∧
    (q : ℝ) / ((w : ℝ) ^ 2 * (2 : ℝ) ^ (w ^ 2)) ≤ meanProb (square a w) ρ u
  have hw1 : 1 ≤ w := by
    rcases w with _ | w
    · simp at hw; omega
    · omega
  have hC : Set.InjOn (shift (0 : Site L)) (square a w) := square_injOn hwL a
  have hprob_nonneg : ∀ u : Conf (square a w), 0 ≤ meanProb (square a w) ρ u :=
    meanProb_nonneg hC hρ
  have hprob_sum : ∑ u : Conf (square a w), meanProb (square a w) ρ u = 1 :=
    sum_meanProb hC hρ
  let K : Conf (square a w) → ℕ := fun u => min (upCount u) (w ^ 2 - upCount u)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have havg := oppOp_avg_ge_half hL h4 hρ hδ
  have hopp_sum := sum_oppCount_meanProb a hw1 hwL ρ
  have h16q : 16 * (q : ℝ) ≤ ((w * (w - 1) : ℕ) : ℝ) := by
    rw [show (16 * (q : ℝ)) = ((16 * q : ℕ) : ℝ) by push_cast; rfl]
    exact Nat.cast_le.mpr hw
  have h8q : 8 * (q : ℝ) ≤
      ∑ u : Conf (square a w), (oppCount a w u : ℝ) * meanProb (square a w) ρ u := by
    rw [hopp_sum]
    nlinarith
  have hK_sum : 2 * (q : ℝ) ≤ ∑ u : Conf (square a w), (K u : ℝ) * meanProb (square a w) ρ u := by
    have h4K : ∑ u : Conf (square a w), (oppCount a w u : ℝ) * meanProb (square a w) ρ u ≤
        4 * ∑ u : Conf (square a w), (K u : ℝ) * meanProb (square a w) ρ u := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u _
      have hle : (oppCount a w u : ℝ) ≤ 4 * (K u : ℝ) := by
        exact_mod_cast oppCount_le_four_mul_min hw1 u
      have hp := hprob_nonneg u
      nlinarith
    linarith
  let good : Finset (Conf (square a w)) := Finset.univ.filter fun u => q ≤ K u
  let bad : Finset (Conf (square a w)) := Finset.univ.filter fun u => ¬(q ≤ K u)
  have hsplit : ∑ u : Conf (square a w), (K u : ℝ) * meanProb (square a w) ρ u =
      ∑ u ∈ good, (K u : ℝ) * meanProb (square a w) ρ u +
      ∑ u ∈ bad, (K u : ℝ) * meanProb (square a w) ρ u :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => q ≤ K u) _).symm
  have hbad : ∑ u ∈ bad, (K u : ℝ) * meanProb (square a w) ρ u ≤ (q : ℝ) := by
    calc ∑ u ∈ bad, (K u : ℝ) * meanProb (square a w) ρ u
        ≤ ∑ u ∈ bad, (q : ℝ) * meanProb (square a w) ρ u := by
          apply Finset.sum_le_sum
          intro u hu
          have hlt : K u < q := Nat.lt_of_not_ge (Finset.mem_filter.mp hu).2
          have hle : (K u : ℝ) ≤ (q : ℝ) := by exact_mod_cast hlt.le
          exact mul_le_mul_of_nonneg_right hle (hprob_nonneg u)
      _ = (q : ℝ) * ∑ u ∈ bad, meanProb (square a w) ρ u := by rw [← Finset.mul_sum]
      _ ≤ (q : ℝ) * ∑ u : Conf (square a w), meanProb (square a w) ρ u := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad) fun u _ _ =>
            hprob_nonneg u
      _ = (q : ℝ) := by rw [hprob_sum, mul_one]
  have hgood : ∑ u ∈ good, (K u : ℝ) * meanProb (square a w) ρ u ≤
      (w : ℝ) ^ 2 * ∑ u ∈ good, meanProb (square a w) ρ u := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    have hKw : K u ≤ w ^ 2 := le_trans (min_le_right _ _) (Nat.sub_le _ _)
    have hKw' : (K u : ℝ) ≤ (w : ℝ) ^ 2 := by exact_mod_cast hKw
    exact mul_le_mul_of_nonneg_right hKw' (hprob_nonneg u)
  have hgood_lb : (q : ℝ) ≤ (w : ℝ) ^ 2 * ∑ u ∈ good, meanProb (square a w) ρ u := by
    linarith
  have hw_pos : (0 : ℝ) < (w : ℝ) ^ 2 := by
    have : (0 : ℝ) < w := by exact_mod_cast hw1
    positivity
  have hgood_ne : good.Nonempty := by
    rcases good.eq_empty_or_nonempty with hempty | hne
    · rw [hempty, Finset.sum_empty, mul_zero] at hgood_lb
      linarith
    · exact hne
  have hcard_conf : Fintype.card (Conf (square a w)) = 2 ^ (w ^ 2) := by
    simp only [Conf, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, square_card]
  by_contra hcontra
  push_neg at hcontra
  have hlt : ∑ u ∈ good, meanProb (square a w) ρ u <
      ∑ _u ∈ good, (q : ℝ) / ((w : ℝ) ^ 2 * (2 : ℝ) ^ (w ^ 2)) := by
    apply Finset.sum_lt_sum_of_nonempty hgood_ne
    intro u hu
    have hKu : q ≤ K u := (Finset.mem_filter.mp hu).2
    exact hcontra u (le_trans hKu (min_le_left _ _)) (le_trans hKu (min_le_right _ _))
  have hcard_le : (good.card : ℝ) ≤ (2 : ℝ) ^ (w ^ 2) := by
    have hle : good.card ≤ Fintype.card (Conf (square a w)) := Finset.card_le_univ good
    rw [hcard_conf] at hle
    exact_mod_cast hle
  have hM_nonneg : 0 ≤ (q : ℝ) / ((w : ℝ) ^ 2 * (2 : ℝ) ^ (w ^ 2)) := by positivity
  have hsum_const : ∑ _u ∈ good, (q : ℝ) / ((w : ℝ) ^ 2 * (2 : ℝ) ^ (w ^ 2)) =
      (good.card : ℝ) * ((q : ℝ) / ((w : ℝ) ^ 2 * (2 : ℝ) ^ (w ^ 2))) := by
    simp
  have hupper : (good.card : ℝ) * ((q : ℝ) / ((w : ℝ) ^ 2 * (2 : ℝ) ^ (w ^ 2))) ≤
      (q : ℝ) / (w : ℝ) ^ 2 := by
    calc (good.card : ℝ) * ((q : ℝ) / ((w : ℝ) ^ 2 * (2 : ℝ) ^ (w ^ 2)))
        ≤ (2 : ℝ) ^ (w ^ 2) * ((q : ℝ) / ((w : ℝ) ^ 2 * (2 : ℝ) ^ (w ^ 2))) :=
          mul_le_mul_of_nonneg_right hcard_le hM_nonneg
      _ = (q : ℝ) / (w : ℝ) ^ 2 := by
          have h2ne : (2 : ℝ) ^ (w ^ 2) ≠ 0 := by positivity
          have hwne : (w : ℝ) ^ 2 ≠ 0 := ne_of_gt hw_pos
          field_simp <;> ring
  have hlt' : ∑ u ∈ good, meanProb (square a w) ρ u < (q : ℝ) / (w : ℝ) ^ 2 := by
    linarith
  have hmul_lt : (w : ℝ) ^ 2 * ∑ u ∈ good, meanProb (square a w) ρ u < (q : ℝ) := by
    have := mul_lt_mul_of_pos_left hlt' hw_pos
    have hwne : (w : ℝ) ^ 2 ≠ 0 := ne_of_gt hw_pos
    have hcancel : (w : ℝ) ^ 2 * ((q : ℝ) / (w : ℝ) ^ 2) = (q : ℝ) := by
      field_simp <;> ring
    linarith
  linarith

end J1J2NeelLRO
