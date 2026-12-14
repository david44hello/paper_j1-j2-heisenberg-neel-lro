/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import J1J2NeelLRO.Defs.Core
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # Section 4 Proofs: Local Marshall-Sign Stability and Certified Diagonal Ferromagnetism

Pure-Mathlib proofs of the six Section 4 engines: variational energy-defect bounds,
connected-component alternating-sum bounds and geometric tail, single-pulse and near-linear
sign-loss rates, separated-component pulse inequalities, strict local Marshall-sign deduction,
and exact rational diagonal ferromagnetism windows. -/

@[expose] public section
noncomputable section

namespace J1J2NeelLRO.Proofs.Section4Marshall

open Finset

private lemma bernoulli_sub_le (x : ℝ) (hx1 : x ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [pow_succ']
    have h1x : 0 ≤ 1 - x := by linarith
    have hstep : (1 - x) * (1 - (m : ℝ) * x) ≤ (1 - x) * (1 - x) ^ m :=
      mul_le_mul_of_nonneg_left ih h1x
    have hquad : 1 - ((m : ℝ) + 1) * x ≤ (1 - x) * (1 - (m : ℝ) * x) := by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [mul_nonneg hm (sq_nonneg x)]
    exact le_trans hquad hstep

private lemma log_one_add_ge_div (x : ℝ) (hx : -1 < x) :
    x / (1 + x) ≤ Real.log (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  have hinv : 0 < (1 + x)⁻¹ := inv_pos.mpr h1x
  have hlog := Real.log_le_sub_one_of_pos hinv
  rw [Real.log_inv] at hlog
  have heq : 1 - (1 + x)⁻¹ = x / (1 + x) := by
    field_simp [h1x.ne']
    ring
  linarith

private lemma log_one_add_ge_sub_sq_nonneg (x : ℝ) (hx : 0 ≤ x) :
    x - x ^ 2 ≤ Real.log (1 + x) := by
  have h1 := log_one_add_ge_div x (by linarith)
  have h1x : 0 < 1 + x := by linarith
  have h2 : x - x ^ 2 ≤ x / (1 + x) := by
    rw [le_div_iff₀ h1x]
    nlinarith [pow_nonneg hx 3]
  exact le_trans h2 h1

private lemma log_one_add_ge_sub_two_sq (x : ℝ) (hx : -(1 / 2 : ℝ) ≤ x) :
    x - 2 * x ^ 2 ≤ Real.log (1 + x) := by
  have h1 := log_one_add_ge_div x (by linarith)
  have h1x : 0 < 1 + x := by linarith
  have h2 : x - 2 * x ^ 2 ≤ x / (1 + x) := by
    rw [le_div_iff₀ h1x]
    nlinarith [sq_nonneg x]
  exact le_trans h2 h1

private lemma sum_range_pair_nonneg (f : ℕ → ℝ)
    (hpair : ∀ q : ℕ, 0 ≤ f (2 * q) + f (2 * q + 1))
    (heven : ∀ q : ℕ, 0 ≤ f (2 * q)) :
    ∀ n : ℕ, 0 ≤ ∑ k ∈ Finset.range n, f k := by
  intro n
  have h2 : ∀ q : ℕ, 0 ≤ ∑ k ∈ Finset.range (2 * q), f k := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
      exact add_nonneg ih (hpair q)
  rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · simpa [two_mul] using h2 q
  · rw [Finset.sum_range_succ]
    exact add_nonneg (h2 q) (heven q)

private lemma sum_range_zero_extend (g : ℕ → ℝ) (m N : ℕ) (hN : m + 1 ≤ N)
    (hzero : ∀ k, m < k → g k = 0) :
    ∑ k ∈ Finset.range (m + 1), g k = ∑ k ∈ Finset.range N, g k := by
  refine Finset.sum_subset (Finset.range_mono hN) ?_
  intro k _ hknot
  rw [Finset.mem_range] at hknot
  exact hzero k (by omega)

private lemma sum_range_two_mul_add_one (g : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 1), g k =
      g 0 + ∑ q ∈ Finset.range m, (g (2 * q + 1) + g (2 * q + 2)) := by
  induction m with
  | zero => simp
  | succ r ih =>
    have h2r : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
    rw [h2r, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma alternating_lower_bound (m : ℕ) (b c : ℝ) (Ss Sl : Fin (m + 1) → ℝ)
    (hb0 : 0 < b) (hc0 : 0 < c) (hcb8 : c ≤ b / 8)
    (hnonneg : ∀ j : Fin (m + 1), 0 ≤ Ss j ∧ 0 ≤ Sl j)
    (hstep : ∀ (j : ℕ) (hj : j + 1 ≤ m),
      b * ((j + 1 : ℕ) : ℝ) * Ss ⟨j + 1, Nat.lt_succ_of_le hj⟩ ≤
        Ss ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ +
        Sl ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩) :
    0 ≤ (∑ j : Fin (m + 1), (-c) ^ (j : ℕ) * (Ss j + Sl j)) +
        (∑ j : Fin (m + 1), c ^ (j : ℕ) * Sl j) := by
  let f : ℕ → ℝ := fun k =>
    if hk : k ≤ m then
      (-c) ^ k * (Ss ⟨k, Nat.lt_succ_of_le hk⟩ + Sl ⟨k, Nat.lt_succ_of_le hk⟩) +
        c ^ k * Sl ⟨k, Nat.lt_succ_of_le hk⟩
    else 0
  have hsum_eq :
      (∑ j : Fin (m + 1), (-c) ^ (j : ℕ) * (Ss j + Sl j)) +
        (∑ j : Fin (m + 1), c ^ (j : ℕ) * Sl j) =
      ∑ k ∈ Finset.range (m + 1), f k := by
    rw [← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range f (m + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hjm : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.isLt
    simp only [f, hjm, ↓reduceDIte]
  rw [hsum_eq]
  have heven : ∀ q : ℕ, 0 ≤ f (2 * q) := by
    intro q
    by_cases hq : 2 * q ≤ m
    · simp only [f, hq, ↓reduceDIte, Even.neg_pow (even_two_mul q)]
      have hnn := hnonneg ⟨2 * q, Nat.lt_succ_of_le hq⟩
      have hcp : 0 ≤ c ^ (2 * q) := pow_nonneg hc0.le _
      nlinarith
    · simp only [f, hq, ↓reduceDIte]; rfl
  have hpair : ∀ q : ℕ, 0 ≤ f (2 * q) + f (2 * q + 1) := by
    intro q
    by_cases hq1 : 2 * q + 1 ≤ m
    · have hq0 : 2 * q ≤ m := by omega
      have hpow_even : (-c) ^ (2 * q) = c ^ (2 * q) := Even.neg_pow (even_two_mul q) c
      have hpow_odd : (-c) ^ (2 * q + 1) = -(c ^ (2 * q + 1)) := Odd.neg_pow ⟨q, rfl⟩ c
      simp only [f, hq0, hq1, ↓reduceDIte, hpow_even, hpow_odd]
      have hst := hstep (2 * q) hq1
      have hnn0 := hnonneg ⟨2 * q, Nat.lt_succ_of_le hq0⟩
      have hnn1 := hnonneg ⟨2 * q + 1, Nat.lt_succ_of_le hq1⟩
      have hq_ge1 : (1 : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * q + 1)
      have hcb : c ≤ b * ((2 * q + 1 : ℕ) : ℝ) := by nlinarith
      have hcSs : c * Ss ⟨2 * q + 1, Nat.lt_succ_of_le hq1⟩ ≤
          Ss ⟨2 * q, Nat.lt_succ_of_le hq0⟩ + Sl ⟨2 * q, Nat.lt_succ_of_le hq0⟩ := by
        nlinarith
      have hcp : 0 ≤ c ^ (2 * q) := pow_nonneg hc0.le _
      have hcp1 : c ^ (2 * q + 1) = c ^ (2 * q) * c := pow_succ c (2 * q)
      rw [hcp1]
      nlinarith
    · rw [show f (2 * q + 1) = 0 by simp only [f, hq1, ↓reduceDIte], add_zero]
      exact heven q
  exact sum_range_pair_nonneg f hpair heven (m + 1)

private lemma alternating_upper_sum (m : ℕ) (hm1 : 1 ≤ m) (b c : ℝ) (Ss Sl : Fin (m + 1) → ℝ)
    (hb0 : 0 < b) (hc0 : 0 < c) (hcb8 : c ≤ b / 8)
    (hnonneg : ∀ j : Fin (m + 1), 0 ≤ Ss j ∧ 0 ≤ Sl j)
    (hstep : ∀ (j : ℕ) (hj : j + 1 ≤ m),
      b * ((j + 1 : ℕ) : ℝ) * Ss ⟨j + 1, Nat.lt_succ_of_le hj⟩ ≤
        Ss ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ +
        Sl ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩)
    (hS1 : b * (m : ℝ) * Ss ⟨0, Nat.zero_lt_succ m⟩ ≤
        Ss ⟨1, Nat.lt_succ_of_le hm1⟩ + Sl ⟨1, Nat.lt_succ_of_le hm1⟩) :
    (∑ j : Fin (m + 1), (-c) ^ (j : ℕ) * (Ss j + Sl j)) -
      (∑ j : Fin (m + 1), c ^ (j : ℕ) * Sl j) ≤
    (1 - (m : ℝ) * (c * b / 2)) * Ss ⟨0, Nat.zero_lt_succ m⟩ := by
  let g : ℕ → ℝ := fun k =>
    if hk : k ≤ m then
      (-c) ^ k * (Ss ⟨k, Nat.lt_succ_of_le hk⟩ + Sl ⟨k, Nat.lt_succ_of_le hk⟩) -
        c ^ k * Sl ⟨k, Nat.lt_succ_of_le hk⟩
    else 0
  have hsum_eq :
      (∑ j : Fin (m + 1), (-c) ^ (j : ℕ) * (Ss j + Sl j)) -
        (∑ j : Fin (m + 1), c ^ (j : ℕ) * Sl j) =
      ∑ k ∈ Finset.range (m + 1), g k := by
    rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range g (m + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hjm : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.isLt
    simp only [g, hjm, ↓reduceDIte]
  have hext : ∑ k ∈ Finset.range (m + 1), g k = ∑ k ∈ Finset.range (2 * m + 1), g k :=
    sum_range_zero_extend g m (2 * m + 1) (by omega) fun k hk => by
      have hnot : ¬ k ≤ m := by omega
      simp only [g, hnot, ↓reduceDIte]
  have hsplit := sum_range_two_mul_add_one g m
  have hg0 : g 0 = Ss ⟨0, Nat.zero_lt_succ m⟩ := by
    have h0m : (0 : ℕ) ≤ m := Nat.zero_le m
    simp only [g, h0m, ↓reduceDIte, pow_zero, one_mul, add_sub_cancel_right]
  have hpair0 : g 1 + g 2 ≤ -(1 / 2 : ℝ) * c *
      (Ss ⟨1, Nat.lt_succ_of_le hm1⟩ + Sl ⟨1, Nat.lt_succ_of_le hm1⟩) := by
    have hg1 : g 1 = -c * (Ss ⟨1, Nat.lt_succ_of_le hm1⟩ + Sl ⟨1, Nat.lt_succ_of_le hm1⟩) -
        c * Sl ⟨1, Nat.lt_succ_of_le hm1⟩ := by
      simp only [g, hm1, ↓reduceDIte, pow_one]
    have hnn1 := hnonneg ⟨1, Nat.lt_succ_of_le hm1⟩
    by_cases hm2 : 2 ≤ m
    · have hg2 : g 2 = c ^ 2 * Ss ⟨2, Nat.lt_succ_of_le hm2⟩ := by
        simp only [g, hm2, ↓reduceDIte, Even.neg_pow (by decide : Even 2)]
        ring
      have hst2 := hstep 1 hm2
      have hnn2 := hnonneg ⟨2, Nat.lt_succ_of_le hm2⟩
      have hcast : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [hcast] at hst2
      have hc2 : c * Ss ⟨2, Nat.lt_succ_of_le hm2⟩ ≤
          (1 / 2) * (Ss ⟨1, Nat.lt_succ_of_le hm1⟩ + Sl ⟨1, Nat.lt_succ_of_le hm1⟩) := by
        nlinarith
      rw [hg1, hg2]
      nlinarith
    · have hg2 : g 2 = 0 := by simp only [g, hm2, ↓reduceDIte]
      rw [hg1, hg2]
      nlinarith
  have hpair_ge1 : ∀ q ∈ Finset.range m, 1 ≤ q → g (2 * q + 1) + g (2 * q + 2) ≤ 0 := by
    intro q _ hq1
    by_cases h2 : 2 * q + 2 ≤ m
    · have h1 : 2 * q + 1 ≤ m := by omega
      have hpow_odd : (-c) ^ (2 * q + 1) = -(c ^ (2 * q + 1)) := Odd.neg_pow ⟨q, rfl⟩ c
      have hpow_even : (-c) ^ (2 * q + 2) = c ^ (2 * q + 2) :=
        Even.neg_pow ⟨q + 1, by omega⟩ c
      simp only [g, h1, h2, ↓reduceDIte, hpow_odd, hpow_even]
      have hst := hstep (2 * q + 1) h2
      have hnn1 := hnonneg ⟨2 * q + 1, Nat.lt_succ_of_le h1⟩
      have hnn2 := hnonneg ⟨2 * q + 2, Nat.lt_succ_of_le h2⟩
      have hcast : (1 : ℝ) ≤ ((2 * q + 1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 2 * q + 1 + 1)
      have hcb : c ≤ b * ((2 * q + 1 + 1 : ℕ) : ℝ) := by nlinarith
      have hcSs : c * Ss ⟨2 * q + 2, Nat.lt_succ_of_le h2⟩ ≤
          Ss ⟨2 * q + 1, Nat.lt_succ_of_le h1⟩ + Sl ⟨2 * q + 1, Nat.lt_succ_of_le h1⟩ := by
        nlinarith
      have hcp : 0 ≤ c ^ (2 * q + 1) := pow_nonneg hc0.le _
      have hcp2 : c ^ (2 * q + 2) = c ^ (2 * q + 1) * c := pow_succ c (2 * q + 1)
      rw [hcp2]
      nlinarith
    · rw [show g (2 * q + 2) = 0 by simp only [g, h2, ↓reduceDIte], add_zero]
      by_cases h1 : 2 * q + 1 ≤ m
      · have hpow_odd : (-c) ^ (2 * q + 1) = -(c ^ (2 * q + 1)) := Odd.neg_pow ⟨q, rfl⟩ c
        simp only [g, h1, ↓reduceDIte, hpow_odd]
        have hnn1 := hnonneg ⟨2 * q + 1, Nat.lt_succ_of_le h1⟩
        have hcp : 0 ≤ c ^ (2 * q + 1) := pow_nonneg hc0.le _
        nlinarith
      · simp only [g, h1, ↓reduceDIte]; rfl
  have htail : ∑ q ∈ Finset.range m, (g (2 * q + 1) + g (2 * q + 2)) ≤
      -(1 / 2 : ℝ) * c * (Ss ⟨1, Nat.lt_succ_of_le hm1⟩ + Sl ⟨1, Nat.lt_succ_of_le hm1⟩) := by
    have h0mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase (Finset.range m) _ h0mem]
    have hrest : ∑ q ∈ (Finset.range m).erase 0, (g (2 * q + 1) + g (2 * q + 2)) ≤ 0 := by
      refine Finset.sum_nonpos fun q hq => ?_
      exact hpair_ge1 q (Finset.mem_of_mem_erase hq)
        (Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hq))
    have hq0 : g (2 * 0 + 1) + g (2 * 0 + 2) = g 1 + g 2 := by norm_num
    linarith
  have hS1_mul : (1 / 2 : ℝ) * c * (b * (m : ℝ) * Ss ⟨0, Nat.zero_lt_succ m⟩) ≤
      (1 / 2 : ℝ) * c * (Ss ⟨1, Nat.lt_succ_of_le hm1⟩ + Sl ⟨1, Nat.lt_succ_of_le hm1⟩) := by
    nlinarith
  linarith

theorem energy_defect_variational_bound_proof :
    (∀ g e0_0 e0_g v0 vg : ℝ,
      0 ≤ g → e0_g + g * vg ≤ e0_0 + g * v0 →
      -(3 / 4 : ℝ) ≤ vg → v0 ≤ 1 / 2 →
      e0_g - e0_0 ≤ (5 / 4) * g) ∧
    (∀ g e0_0 e0_g v0 vg cstar : ℝ,
      0 ≤ g → e0_g + g * vg ≤ e0_0 + g * v0 →
      cstar ≤ vg → v0 ≤ 1 / 2 →
      e0_g - e0_0 ≤ (1 / 2 - cstar) * g) := by
  constructor
  · intro g e0_0 e0_g v0 vg hg hvar hvg hv0
    nlinarith
  · intro g e0_0 e0_g v0 vg cstar hg hvar hvg hv0
    nlinarith

theorem connected_component_alternating_bound_proof :
    (∀ (m : ℕ) (b : ℝ) (Ss Sl : Fin (m + 1) → ℝ),
      0 < b → b ≤ 1 →
      (∀ j : Fin (m + 1), 0 ≤ Ss j ∧ 0 ≤ Sl j) →
      (∀ (j : ℕ) (hj : j + 1 ≤ m),
        b * ((j + 1 : ℕ) : ℝ) * Ss ⟨j + 1, Nat.lt_succ_of_le hj⟩ ≤
          Ss ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ +
          Sl ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩) →
      (∀ hm : 1 ≤ m,
        b * (m : ℝ) * Ss ⟨0, Nat.zero_lt_succ m⟩ ≤
          Ss ⟨1, Nat.lt_succ_of_le hm⟩ + Sl ⟨1, Nat.lt_succ_of_le hm⟩) →
      let a := b / 8
      let u := 1 + a * b / 2
      let c := a / u
      let S := fun j : Fin (m + 1) => Ss j + Sl j
      let val := u ^ m * (∑ j : Fin (m + 1), (-c) ^ (j : ℕ) * S j)
      let err := u ^ m * (∑ j : Fin (m + 1), c ^ (j : ℕ) * Sl j) - Sl ⟨0, Nat.zero_lt_succ m⟩;
      -(S ⟨0, Nat.zero_lt_succ m⟩ + err) ≤ val ∧ val ≤ S ⟨0, Nat.zero_lt_succ m⟩ + err) ∧
    (∀ p R : ℕ, 1 ≤ p →
      (∑' k : ℕ, 4 * (16 : ℝ) ^ (p - 1) * (64 * (1 / 256 : ℝ)) ^ (R + k)) =
        (16 / 3 : ℝ) * (16 : ℝ) ^ (p - 1) * (4 : ℝ) ^ (-(R : ℤ))) ∧
    (∀ b : ℝ, 0 < b → b ≤ 1 / 2 →
      let a := b / 8
      Real.log (1 + a * b / 2 - a) ≥ -a + a * b / 4 ∧
      Real.log (1 + a * b / 2 + a) ≥ a + a * b / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m b Ss Sl hb0 _hb1 hnonneg hstep hS1 a u c S val err
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have hu_gt1 : 1 < u := by dsimp only [u, a]; nlinarith
    have hu_pos : 0 < u := by linarith
    have hc_pos : 0 < c := div_pos ha_pos hu_pos
    have hc_le_b8 : c ≤ b / 8 := by
      have : c ≤ a := div_le_self ha_pos.le hu_gt1.le
      simpa [a] using this
    have hS0_err : S ⟨0, Nat.zero_lt_succ m⟩ + err =
        Ss ⟨0, Nat.zero_lt_succ m⟩ + u ^ m * (∑ j : Fin (m + 1), c ^ (j : ℕ) * Sl j) := by
      dsimp only [S, err]; ring
    rw [hS0_err]
    constructor
    · have hsum_nonneg := alternating_lower_bound m b c Ss Sl hb0 hc_pos hc_le_b8 hnonneg hstep
      have hum : 0 ≤ u ^ m := pow_nonneg hu_pos.le m
      have hSs0 : 0 ≤ Ss ⟨0, Nat.zero_lt_succ m⟩ := (hnonneg ⟨0, Nat.zero_lt_succ m⟩).1
      dsimp only [val, S]
      nlinarith
    · by_cases hm : m = 0
      · subst hm
        simp only [val, S, pow_zero, one_mul]
        have hsum0 : (∑ j : Fin 1, (-c) ^ (j : ℕ) * (Ss j + Sl j)) = Ss 0 + Sl 0 := by simp
        have hsum1 : (∑ j : Fin 1, c ^ (j : ℕ) * Sl j) = Sl 0 := by simp
        rw [hsum0, hsum1]
        exact le_rfl
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        have hsum_le := alternating_upper_sum m hm1 b c Ss Sl hb0 hc_pos hc_le_b8 hnonneg hstep (hS1 hm1)
        have hx1 : c * b / 2 ≤ 1 := by
          have : c * b / 2 = (a * b / 2) / u := by dsimp only [c]; ring
          rw [this, div_le_one hu_pos]
          dsimp only [u]; linarith
        have h1x_eq : 1 - c * b / 2 = u⁻¹ := by
          have hne : u ≠ 0 := hu_pos.ne'
          dsimp only [c, u] at hne ⊢
          field_simp [hne]
          ring
        have hbern : 1 - (m : ℝ) * (c * b / 2) ≤ u⁻¹ ^ m := by
          rw [← h1x_eq]
          exact bernoulli_sub_le (c * b / 2) hx1 m
        have hum_bern : u ^ m * (1 - (m : ℝ) * (c * b / 2)) ≤ 1 := by
          calc
            u ^ m * (1 - (m : ℝ) * (c * b / 2)) ≤ u ^ m * u⁻¹ ^ m :=
              mul_le_mul_of_nonneg_left hbern (pow_nonneg hu_pos.le m)
            _ = (u * u⁻¹) ^ m := (mul_pow u u⁻¹ m).symm
            _ = 1 := by rw [mul_inv_cancel₀ hu_pos.ne', one_pow]
        have hSs0_nn : 0 ≤ Ss ⟨0, Nat.zero_lt_succ m⟩ := (hnonneg ⟨0, Nat.zero_lt_succ m⟩).1
        have hmul_le := mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hu_pos.le m)
        dsimp only [val, S]
        nlinarith
  · intro p R _
    have hbase : (64 * (1 / 256 : ℝ)) = (1 / 4 : ℝ) := by norm_num
    simp_rw [hbase, pow_add]
    have hfactor : ∀ k : ℕ,
        4 * (16 : ℝ) ^ (p - 1) * ((1 / 4 : ℝ) ^ R * (1 / 4 : ℝ) ^ k) =
          (4 * (16 : ℝ) ^ (p - 1) * (1 / 4 : ℝ) ^ R) * (1 / 4 : ℝ) ^ k := fun k => by ring
    simp_rw [hfactor]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have h4R : (1 / 4 : ℝ) ^ R = (4 : ℝ) ^ (-(R : ℤ)) := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [h4R]
    ring
  · intro b hb0 hb1 a
    constructor
    · have hx : -(1 / 2 : ℝ) ≤ a * b / 2 - a := by dsimp only [a]; nlinarith
      have hlog := log_one_add_ge_sub_two_sq (a * b / 2 - a) hx
      have harg : 1 + (a * b / 2 - a) = 1 + a * b / 2 - a := by ring
      rw [harg] at hlog
      have hquad : -a + a * b / 4 ≤ (a * b / 2 - a) - 2 * (a * b / 2 - a) ^ 2 := by
        have h1 : (a * b / 2 - a) - 2 * (a * b / 2 - a) ^ 2 - (-a + a * b / 4) =
            b ^ 2 * (1 / 32 - (1 - b / 2) ^ 2 / 32) := by dsimp only [a]; ring
        have h2 : (1 - b / 2) ^ 2 ≤ 1 := by nlinarith
        have h3 : 0 ≤ b ^ 2 * (1 / 32 - (1 - b / 2) ^ 2 / 32) :=
          mul_nonneg (sq_nonneg b) (by linarith)
        linarith
      linarith
    · have hx : 0 ≤ a * b / 2 + a := by dsimp only [a]; nlinarith
      have hlog := log_one_add_ge_sub_sq_nonneg (a * b / 2 + a) hx
      have harg : 1 + (a * b / 2 + a) = 1 + a * b / 2 + a := by ring
      rw [harg] at hlog
      have hquad : a + a * b / 4 ≤ (a * b / 2 + a) - (a * b / 2 + a) ^ 2 := by
        have h1 : (a * b / 2 + a) - (a * b / 2 + a) ^ 2 - (a + a * b / 4) =
            b ^ 2 * (1 / 32 - (1 + b / 2) ^ 2 / 64) := by dsimp only [a]; ring
        have h2 : (1 + b / 2) ^ 2 ≤ 25 / 16 := by nlinarith
        have h3 : 0 ≤ b ^ 2 * (1 / 32 - (1 + b / 2) ^ 2 / 64) :=
          mul_nonneg (sq_nonneg b) (by linarith)
        linarith
      linarith

theorem near_linear_sign_loss_rate_proof :
    (∀ (d : ℕ) (B cp ρ : ℝ), 1 ≤ d → 0 ≤ B → 0 < cp → 0 < ρ →
      ∃ C1 : ℝ, 0 < C1 ∧
        ∀ δ ωX : ℝ, 0 < δ → δ ≤ 1 →
          (∀ τ : ℝ, 0 < τ → τ ≤ 1 →
            ωX ≥ -B * τ - cp * τ ^ d - τ * δ / (ρ * (cp * τ ^ d))) →
          ωX ≥ -C1 * δ ^ ((1 : ℝ) / (d : ℝ))) ∧
    (∀ (p d : ℕ) (ρ : ℝ), 2 ≤ p → 1 ≤ d → 0 < ρ →
      ∃ C : ℝ, 0 < C ∧
        ∀ δ ωX ωP : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ ωP →
          (∀ R : ℕ, 1 ≤ R →
            ωX ≥ (connectedB d R (1 / 256) / 4) * ωP -
              (16 / 3 : ℝ) * (16 : ℝ) ^ (p - 1) * (4 : ℝ) ^ (-(R : ℤ)) -
              8 * (1 / 256 : ℝ) * δ / (ρ * connectedB d R (1 / 256))) →
          ωX ≥ -C * δ * (1 + |Real.log δ|) ^ d) := by
  constructor
  · intro d B cp ρ hd hB hcp hρ
    refine ⟨B + cp + 1 / (ρ * cp), by positivity, ?_⟩
    intro δ ωX hδ0 hδ1 hbound
    set τ : ℝ := δ ^ ((1 : ℝ) / (d : ℝ))
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hδ0 _
    have hτ_le1 : τ ≤ 1 := Real.rpow_le_one hδ0.le hδ1 (by positivity)
    have hτd : τ ^ d = δ := by
      dsimp only [τ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le, one_div_mul_cancel hd_pos.ne',
        Real.rpow_one]
    have hδ_le_τ : δ ≤ τ := by
      have hexp : (1 : ℝ) / (d : ℝ) ≤ 1 := by
        rw [div_le_one hd_pos]
        exact_mod_cast hd
      have h1 := Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hexp
      simpa [τ] using h1
    have hinst := hbound τ hτ_pos hτ_le1
    rw [hτd] at hinst
    have hterm3 : τ * δ / (ρ * (cp * δ)) = τ / (ρ * cp) := by
      field_simp [hδ0.ne', hρ.ne', hcp.ne']
    rw [hterm3] at hinst
    have hterm2 : cp * δ ≤ cp * τ := mul_le_mul_of_nonneg_left hδ_le_τ hcp.le
    have heq : -(B + cp + 1 / (ρ * cp)) * τ = -B * τ - cp * τ - τ / (ρ * cp) := by ring
    linarith
  · intro p d ρ hp hd hρ
    refine ⟨(16 / 3 : ℝ) * (16 : ℝ) ^ (p - 1) + (512 * (d : ℝ)) ^ d / (32 * ρ), by positivity, ?_⟩
    intro δ ωX ωP hδ0 hδ1 hωP hbound
    set R : ℕ := max 1 (Nat.ceil (Real.log (1 / δ) / Real.log 4))
    have hR1 : 1 ≤ R := le_max_left 1 _
    have hlog4_gt1 : (1 : ℝ) < Real.log 4 := by
      have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have := Real.log_lt_log (Real.exp_pos 1) hexp
      simpa using this
    have hlog4_pos : 0 < Real.log 4 := by linarith
    have hlogδ_le0 : Real.log δ ≤ 0 := Real.log_nonpos hδ0.le hδ1
    have habs_log : |Real.log δ| = Real.log (1 / δ) := by
      rw [abs_of_nonpos hlogδ_le0, one_div, Real.log_inv]
    have h4R_le : (4 : ℝ) ^ (-(R : ℤ)) ≤ δ := by
      have hceil : Real.log (1 / δ) / Real.log 4 ≤ (R : ℝ) := by
        have h1 : Real.log (1 / δ) / Real.log 4 ≤ (Nat.ceil (Real.log (1 / δ) / Real.log 4) : ℝ) :=
          Nat.le_ceil _
        have h2 : (Nat.ceil (Real.log (1 / δ) / Real.log 4) : ℝ) ≤ (R : ℝ) := by
          exact_mod_cast le_max_right 1 _
        exact le_trans h1 h2
      have hmul : Real.log (1 / δ) ≤ (R : ℝ) * Real.log 4 := (div_le_iff₀ hlog4_pos).mp hceil
      have hpow_log : Real.log (1 / δ) ≤ Real.log ((4 : ℝ) ^ R) := by
        simpa [Real.log_pow] using hmul
      have h1δ_le : 1 / δ ≤ (4 : ℝ) ^ R :=
        (Real.log_le_log_iff (by positivity) (by positivity)).mp hpow_log
      have hinv : ((4 : ℝ) ^ R)⁻¹ ≤ δ := by
        have := one_div_le_one_div_of_le (by positivity) h1δ_le
        simpa [one_div] using this
      simpa [zpow_neg, zpow_natCast] using hinv
    have hR_le : (R : ℝ) ≤ 1 + |Real.log δ| := by
      have habs_nn : 0 ≤ |Real.log δ| := abs_nonneg _
      rcases le_total (Nat.ceil (Real.log (1 / δ) / Real.log 4)) 1 with hc | hc
      · have hReq : R = 1 := max_eq_left hc
        rw [hReq]; push_cast; linarith
      · have hReq : R = Nat.ceil (Real.log (1 / δ) / Real.log 4) := max_eq_right hc
        rw [hReq]
        have hdiv_nn : 0 ≤ Real.log (1 / δ) / Real.log 4 := by
          rw [← habs_log]; exact div_nonneg habs_nn hlog4_pos.le
        have hlt : (Nat.ceil (Real.log (1 / δ) / Real.log 4) : ℝ) <
            Real.log (1 / δ) / Real.log 4 + 1 := Nat.ceil_lt_add_one hdiv_nn
        have hdiv_le : Real.log (1 / δ) / Real.log 4 ≤ |Real.log δ| := by
          rw [← habs_log, div_le_iff₀ hlog4_pos]
          nlinarith
        linarith
    have hprod_pos : 0 < ∏ k ∈ Finset.range d, ((R + k : ℕ) : ℝ) := by
      refine Finset.prod_pos fun k _ => ?_
      exact_mod_cast (by omega : 0 < R + k)
    have hprod_le : ∏ k ∈ Finset.range d, ((R + k : ℕ) : ℝ) ≤
        ((d : ℝ) * (1 + |Real.log δ|)) ^ d := by
      calc
        ∏ k ∈ Finset.range d, ((R + k : ℕ) : ℝ)
            ≤ ∏ _k ∈ Finset.range d, ((d : ℝ) * (1 + |Real.log δ|)) := by
          refine Finset.prod_le_prod₀ (fun k _ => Nat.cast_nonneg _) fun k hk => ?_
          have hkd : k < d := Finset.mem_range.mp hk
          have hRk : (R + k : ℕ) ≤ d * R := by
            have h1 : k ≤ (d - 1) * R := by
              have : k ≤ d - 1 := by omega
              exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
            have h2 : d * R = R + (d - 1) * R := by
              cases d with
              | zero => omega
              | succ d' => simp [Nat.add_mul]; omega
            omega
          have hRk_real : ((R + k : ℕ) : ℝ) ≤ (d : ℝ) * (R : ℝ) := by exact_mod_cast hRk
          have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          exact le_trans hRk_real (mul_le_mul_of_nonneg_left hR_le hd_nn)
        _ = ((d : ℝ) * (1 + |Real.log δ|)) ^ d := by
          rw [Finset.prod_const, Finset.card_range]
    have hconn_pos : 0 < connectedB d R (1 / 256) := by
      dsimp only [connectedB]
      exact div_pos (by positivity) hprod_pos
    have hinst := hbound R hR1
    have hfirst_nn : 0 ≤ (connectedB d R (1 / 256) / 4) * ωP := by positivity
    have hpow_ge1 : (1 : ℝ) ≤ (1 + |Real.log δ|) ^ d :=
      one_le_pow₀ (by linarith [abs_nonneg (Real.log δ)])
    have hterm2 :
        (16 / 3 : ℝ) * (16 : ℝ) ^ (p - 1) * (4 : ℝ) ^ (-(R : ℤ)) ≤
          (16 / 3 : ℝ) * (16 : ℝ) ^ (p - 1) * δ * (1 + |Real.log δ|) ^ d := by
      have hA : 0 ≤ (16 / 3 : ℝ) * (16 : ℝ) ^ (p - 1) := by positivity
      calc
        (16 / 3 : ℝ) * (16 : ℝ) ^ (p - 1) * (4 : ℝ) ^ (-(R : ℤ))
            ≤ (16 / 3 : ℝ) * (16 : ℝ) ^ (p - 1) * δ := mul_le_mul_of_nonneg_left h4R_le hA
        _ ≤ (16 / 3 : ℝ) * (16 : ℝ) ^ (p - 1) * δ * (1 + |Real.log δ|) ^ d := by
          have : 0 ≤ (16 / 3 : ℝ) * (16 : ℝ) ^ (p - 1) * δ := by positivity
          nlinarith
    have hterm3 :
        8 * (1 / 256 : ℝ) * δ / (ρ * connectedB d R (1 / 256)) ≤
          ((512 * (d : ℝ)) ^ d / (32 * ρ)) * δ * (1 + |Real.log δ|) ^ d := by
      have hinv_b : (connectedB d R (1 / 256))⁻¹ =
          (512 : ℝ) ^ d * ∏ k ∈ Finset.range d, ((R + k : ℕ) : ℝ) := by
        dsimp only [connectedB]
        rw [inv_div]
        have h512 : ((1 / 256 : ℝ) / 2) ^ d = ((512 : ℝ) ^ d)⁻¹ := by
          rw [← inv_pow]; norm_num
        rw [h512, div_inv_eq_mul, mul_comm]
      have hlhs :
          8 * (1 / 256 : ℝ) * δ / (ρ * connectedB d R (1 / 256)) =
            (δ / (32 * ρ)) * ((512 : ℝ) ^ d * ∏ k ∈ Finset.range d, ((R + k : ℕ) : ℝ)) := by
        rw [← hinv_b]
        field_simp [hρ.ne', hconn_pos.ne']
        ring
      rw [hlhs]
      have hle1 : (512 : ℝ) ^ d * ∏ k ∈ Finset.range d, ((R + k : ℕ) : ℝ) ≤
          (512 * (d : ℝ)) ^ d * (1 + |Real.log δ|) ^ d := by
        calc
          (512 : ℝ) ^ d * ∏ k ∈ Finset.range d, ((R + k : ℕ) : ℝ)
              ≤ (512 : ℝ) ^ d * ((d : ℝ) * (1 + |Real.log δ|)) ^ d :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ = (512 * (d : ℝ)) ^ d * (1 + |Real.log δ|) ^ d := by
            rw [mul_pow, mul_pow, mul_assoc]
      have hfactor_nn : 0 ≤ δ / (32 * ρ) := by positivity
      calc
        (δ / (32 * ρ)) * ((512 : ℝ) ^ d * ∏ k ∈ Finset.range d, ((R + k : ℕ) : ℝ))
            ≤ (δ / (32 * ρ)) * ((512 * (d : ℝ)) ^ d * (1 + |Real.log δ|) ^ d) :=
          mul_le_mul_of_nonneg_left hle1 hfactor_nn
        _ = ((512 * (d : ℝ)) ^ d / (32 * ρ)) * δ * (1 + |Real.log δ|) ^ d := by ring
    linarith

theorem separated_component_pulse_inequality_proof :
    (∀ a b As Al Bs Bl : ℝ,
      0 < a → a ≤ b → 0 ≤ As → 0 ≤ Al → 0 ≤ Bs → 0 ≤ Bl →
      b * As ≤ Bs + Bl → b * Bs ≤ As + Al →
      -a * Bl ≤ (1 + a * b) * (As + Al) - a * (Bs + Bl) ∧
      (1 + a * b) * (As + Al) - a * (Bs + Bl) ≤ (As + Al) + a * b * Al) ∧
    (∀ b : ℝ, 0 < b → b ≤ 1 / 2 →
      let a := b / 8
      Real.log (1 + a * b - a) ≥ -a + a * b / 2 ∧
      Real.log (1 + a * b + a) ≥ a + a * b / 2) := by
  constructor
  · intro a b As Al Bs Bl ha hab hAs hAl hBs hBl h1 h2
    constructor
    · have haBs : a * Bs ≤ b * Bs := mul_le_mul_of_nonneg_right hab hBs
      have hab_nn : 0 ≤ a * b * (As + Al) :=
        mul_nonneg (mul_nonneg ha.le (by linarith)) (add_nonneg hAs hAl)
      nlinarith
    · nlinarith
  · intro b hb0 hb1 a
    constructor
    · have hx : -(1 / 2 : ℝ) ≤ a * b - a := by dsimp only [a]; nlinarith
      have hlog := log_one_add_ge_sub_two_sq (a * b - a) hx
      have harg : 1 + (a * b - a) = 1 + a * b - a := by ring
      rw [harg] at hlog
      have hquad : -a + a * b / 2 ≤ (a * b - a) - 2 * (a * b - a) ^ 2 := by
        have h1 : (a * b - a) - 2 * (a * b - a) ^ 2 - (-a + a * b / 2) =
            b ^ 2 * (1 / 16 - (1 - b) ^ 2 / 32) := by dsimp only [a]; ring
        have h2 : (1 - b) ^ 2 ≤ 1 := by nlinarith
        have h3 : 0 ≤ b ^ 2 * (1 / 16 - (1 - b) ^ 2 / 32) :=
          mul_nonneg (sq_nonneg b) (by linarith)
        linarith
      linarith
    · have hx : 0 ≤ a * b + a := by dsimp only [a]; nlinarith
      have hlog := log_one_add_ge_sub_sq_nonneg (a * b + a) hx
      have harg : 1 + (a * b + a) = 1 + a * b + a := by ring
      rw [harg] at hlog
      have hquad : a + a * b / 2 ≤ (a * b + a) - (a * b + a) ^ 2 := by
        have h1 : (a * b + a) - (a * b + a) ^ 2 - (a + a * b / 2) =
            b ^ 2 * (1 / 16 - (1 + b) ^ 2 / 64) := by dsimp only [a]; ring
        have h2 : (1 + b) ^ 2 ≤ 9 / 4 := by nlinarith
        have h3 : 0 ≤ b ^ 2 * (1 / 16 - (1 + b) ^ 2 / 64) :=
          mul_nonneg (sq_nonneg b) (by linarith)
        linarith
      linarith

theorem strict_local_marshall_from_separated_bound_proof :
    (∀ {α : Type*} [Fintype α] (q p : ℕ) (prob : α → ℝ) (K : α → ℕ),
      1 ≤ q → 1 ≤ p → Fintype.card α ≤ 2 ^ p →
      (∀ x, 0 ≤ prob x) → (∑ x, prob x) = 1 →
      (∀ x, K x ≤ p) → (2 * (q : ℝ) ≤ ∑ x, prob x * (K x : ℝ)) →
      (q : ℝ) / (p : ℝ) ≤ ∑ x ∈ Finset.univ.filter (fun x => q ≤ K x), prob x ∧
      ∃ u : α, q ≤ K u ∧ ((p : ℝ) * (2 : ℝ) ^ p)⁻¹ ≤ prob u) ∧
    (∀ M pu pv b T δ ρ reOff : ℝ,
      0 < M → M ≤ pu → 0 ≤ pv → 0 < b → b ≤ 1 / 2 → 0 < ρ →
      let Berr := b ^ 3 * M / 256
      2 * T ≤ Berr / 2 →
      8 * (1 / 64 : ℝ) * δ / (ρ * b) ≤ Berr / 2 →
      2 * Real.sqrt (pu * pv) ≥ (b / 2) * pu - (2 * T + 8 * (1 / 64 : ℝ) * δ / (ρ * b)) →
      2 * reOff ≥ (b / 2) * pv - (2 * T + 8 * (1 / 64 : ℝ) * δ / (ρ * b)) →
      b ^ 2 * M / 64 ≤ pv ∧ Berr / 2 ≤ reOff ∧ 0 < Berr / 2) ∧
    (∀ b cz T δ ρ ωX : ℝ,
      0 < b → 0 < ρ → cz ≤ 1 / 12 →
      2 * T ≤ b / 24 → 8 * (1 / 64 : ℝ) * δ / (ρ * b) ≤ b / 24 →
      ωX ≥ (b / 2) * (1 / 2 - 2 * cz) - 2 * T - 8 * (1 / 64 : ℝ) * δ / (ρ * b) →
      b / 12 ≤ ωX) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α _ q p prob K hq hp hcard hprob hsum hKp hexp
    classical
    set S : Finset α := Finset.univ.filter (fun x => q ≤ K x)
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hsplit : ∑ x : α, prob x * (K x : ℝ) =
        (∑ x ∈ S, prob x * (K x : ℝ)) + (∑ x ∈ Sᶜ, prob x * (K x : ℝ)) := by
      rw [Finset.sum_add_sum_compl]
    have hS_le : ∑ x ∈ S, prob x * (K x : ℝ) ≤ (p : ℝ) * ∑ x ∈ S, prob x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hKx : (K x : ℝ) ≤ (p : ℝ) := by exact_mod_cast hKp x
      have := mul_le_mul_of_nonneg_left hKx (hprob x)
      linarith
    have hSc_le : ∑ x ∈ Sᶜ, prob x * (K x : ℝ) ≤ (q : ℝ) * ∑ x ∈ Sᶜ, prob x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have hxnot : ¬ (q ≤ K x) := by
        simpa [S, Finset.mem_compl, Finset.mem_filter] using hx
      have hKx : (K x : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : K x ≤ q)
      have := mul_le_mul_of_nonneg_left hKx (hprob x)
      linarith
    have hSc_sum_le1 : ∑ x ∈ Sᶜ, prob x ≤ 1 := by
      have hS_nn : 0 ≤ ∑ x ∈ S, prob x := Finset.sum_nonneg fun x _ => hprob x
      have htot : (∑ x ∈ S, prob x) + (∑ x ∈ Sᶜ, prob x) = 1 := by
        rw [Finset.sum_add_sum_compl]; exact hsum
      linarith
    have hprobS_ge : (q : ℝ) / (p : ℝ) ≤ ∑ x ∈ S, prob x := by
      rw [div_le_iff₀ hp_pos]
      nlinarith
    refine ⟨hprobS_ge, ?_⟩
    by_contra hnone
    push Not at hnone
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hprobS_ge
      have : (0 : ℝ) < (q : ℝ) / (p : ℝ) := div_pos hq_pos hp_pos
      linarith
    have hlt : ∑ x ∈ S, prob x < ∑ _x ∈ S, ((p : ℝ) * (2 : ℝ) ^ p)⁻¹ := by
      refine Finset.sum_lt_sum_of_nonempty hS_ne fun x hx => ?_
      have hKq : q ≤ K x := (Finset.mem_filter.mp hx).2
      exact hnone x hKq
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hScard_le : (S.card : ℝ) ≤ (2 : ℝ) ^ p := by
      have h1 : S.card ≤ Fintype.card α := Finset.card_le_univ S
      have h2 : S.card ≤ 2 ^ p := le_trans h1 hcard
      exact_mod_cast h2
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    have hbound_top : (S.card : ℝ) * ((p : ℝ) * (2 : ℝ) ^ p)⁻¹ ≤ (q : ℝ) / (p : ℝ) := by
      calc
        (S.card : ℝ) * ((p : ℝ) * (2 : ℝ) ^ p)⁻¹
            ≤ (2 : ℝ) ^ p * ((p : ℝ) * (2 : ℝ) ^ p)⁻¹ :=
          mul_le_mul_of_nonneg_right hScard_le (by positivity)
        _ = (1 : ℝ) / (p : ℝ) := by field_simp [hp_pos.ne', h2p_pos.ne']
        _ ≤ (q : ℝ) / (p : ℝ) := by
          apply div_le_div_of_nonneg_right _ hp_pos.le
          exact_mod_cast hq
    linarith
  · intro M pu pv b T δ ρ reOff hM hMpu hpv hb0 hb1 hρ Berr hT hδ hPSD hOff
    have hBerr_pos : 0 < Berr := by dsimp only [Berr]; positivity
    have hBerr_le : Berr ≤ (b / 4) * pu := by
      dsimp only [Berr]
      have hb3 : b ^ 3 ≤ b / 4 := by nlinarith [sq_nonneg b]
      have h1 : b ^ 3 * M ≤ (b / 4) * pu := by nlinarith
      have h2 : 0 ≤ b ^ 3 * M := by positivity
      linarith
    have hsqrt_ge : (b / 4) * pu ≤ 2 * Real.sqrt (pu * pv) := by linarith
    have hpu_pos : 0 < pu := lt_of_lt_of_le hM hMpu
    have hsq : ((b / 4) * pu) ^ 2 ≤ (2 * Real.sqrt (pu * pv)) ^ 2 := by
      have h1 : 0 ≤ (b / 4) * pu := by positivity
      nlinarith
    have hrhs_sq : (2 * Real.sqrt (pu * pv)) ^ 2 = 4 * (pu * pv) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hpu_pos.le hpv)]
      ring
    rw [hrhs_sq] at hsq
    have hpv_ge_pu : b ^ 2 * pu / 64 ≤ pv := by nlinarith
    have hpv_ge : b ^ 2 * M / 64 ≤ pv := by nlinarith [sq_nonneg b]
    have hre_ge : Berr / 2 ≤ reOff := by
      dsimp only [Berr] at hT hδ hOff ⊢
      nlinarith
    exact ⟨hpv_ge, hre_ge, by linarith⟩
  · intro b cz T δ ρ ωX hb0 hρ hcz hT hδ hωX
    nlinarith

theorem certified_diagonal_ferromagnetism_windows_proof :
    diagAnchorHPrime = 300429 / 524288 ∧
    (∀ g e c2S : ℝ, 0 ≤ g → g ≤ 1 / 3 →
      e + (diagAnchorHPrime - g) * (6 * c2S) ≥ -(5318 / (10 : ℝ) ^ 4) →
      e ≤ mpsCeilingChi512 g →
      1 / 1500 < c2S) ∧
    (∀ g e c2S : ℝ, 0 ≤ g → g ≤ 1045 / 10000 →
      e + (diagAnchorHPrime - g) * (6 * c2S) ≥ -(531764 / (10 : ℝ) ^ 6) →
      e ≤ mpsCeilingSlab g →
      1 / 30 < c2S ∧ 1 / 5 < 6 * c2S) ∧
    (-(531764 / (10 : ℝ) ^ 6) - mpsCeilingSlab (1045 / 10000) -
      (diagAnchorHPrime - 1045 / 10000) * (1 / 5) =
        5814562883 / 640000000000000) ∧
    (∀ g e c2S : ℝ, 0 ≤ g → g ≤ 1 / 10 →
      e + (diagAnchorHPrime - g) * (6 * c2S) ≥ -(531764 / (10 : ℝ) ^ 6) →
      e ≤ mpsCeilingSlab g →
      2019 / 10000 < 6 * c2S) := by
  have hh' : diagAnchorHPrime = 300429 / 524288 := by
    simp only [diagAnchorHPrime]; norm_num
  refine ⟨hh', ?_, ?_, ?_, ?_⟩
  · intro g e c2S hg0 hg1 haff hceil
    rw [hh'] at haff
    simp only [mpsCeilingChi512] at hceil
    have hdiff_pos : 0 < (300429 / 524288 : ℝ) - g := by linarith
    have h1 : ((300429 / 524288 : ℝ) - g) * (6 * (1 / 1500)) <
        ((300429 / 524288 : ℝ) - g) * (6 * c2S) := by
      nlinarith
    nlinarith
  · intro g e c2S hg0 hg1 haff hceil
    rw [hh'] at haff
    simp only [mpsCeilingSlab] at hceil
    have hdiff_pos : 0 < (300429 / 524288 : ℝ) - g := by linarith
    have h1 : ((300429 / 524288 : ℝ) - g) * (1 / 5) <
        ((300429 / 524288 : ℝ) - g) * (6 * c2S) := by
      nlinarith
    constructor <;> nlinarith
  · rw [hh']
    simp only [mpsCeilingSlab]
    norm_num
  · intro g e c2S hg0 hg1 haff hceil
    rw [hh'] at haff
    simp only [mpsCeilingSlab] at hceil
    have hdiff_pos : 0 < (300429 / 524288 : ℝ) - g := by linarith
    have h1 : ((300429 / 524288 : ℝ) - g) * (2019 / 10000) <
        ((300429 / 524288 : ℝ) - g) * (6 * c2S) := by
      nlinarith
    nlinarith

end J1J2NeelLRO.Proofs.Section4Marshall
end
