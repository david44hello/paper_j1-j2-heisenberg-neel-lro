-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Signs.Local
import all J1J2NeelLRO.Signs.Frame

/-!
# One cluster: the alternating sum over the flips
-/

public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace J1J2NeelLRO

namespace Frame
variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {𝓕 : Frame V E ι}

/-! ### The scalar inequality -/

/-- A sum over an initial segment is nonnegative if the consecutive pairs and the terms of even index are. -/
theorem sum_range_nonneg_of_pairs (f : ℕ → ℝ) (hpair : ∀ q, 0 ≤ f (2 * q) + f (2 * q + 1)) (heven : ∀ q, 0 ≤ f (2 * q)) (n : ℕ) :
    0 ≤ ∑ k ∈ range n, f k := by
  have h2 : ∀ q : ℕ, 0 ≤ ∑ k ∈ range (2 * q), f k := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by ring, sum_range_succ, sum_range_succ, add_assoc]
      exact add_nonneg ih (hpair q)
  rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · simpa [two_mul] using h2 q
  · rw [sum_range_succ]
    exact add_nonneg (h2 q) (heven q)

private theorem scalar_step {b c : ℝ} (hb : 0 < b) (hcb : c ≤ b / 8) {Ss Sl : ℕ → ℝ} (h0 : ∀ j, 0 ≤ Ss j ∧ 0 ≤ Sl j)
    (h1 : ∀ j, b * (j + 1 : ℕ) * Ss (j + 1) ≤ Ss j + Sl j) (j : ℕ) : c * Ss (j + 1) ≤ (Ss j + Sl j) / 8 := by
  have h := h1 j
  have hS := (h0 (j + 1)).1
  have hj : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
  have h2 : b * Ss (j + 1) ≤ b * (j + 1 : ℕ) * Ss (j + 1) := by
    have := mul_le_mul_of_nonneg_right hj (mul_nonneg hb.le hS)
    linarith
  have h3 := mul_le_mul_of_nonneg_right hcb hS
  linarith

private theorem scalar_lower {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hcb : c ≤ b / 8) {Ss Sl : ℕ → ℝ} (h0 : ∀ j, 0 ≤ Ss j ∧ 0 ≤ Sl j)
    (h1 : ∀ j, b * (j + 1 : ℕ) * Ss (j + 1) ≤ Ss j + Sl j) (n : ℕ) :
    0 ≤ ∑ j ∈ range n, ((-c) ^ j * (Ss j + Sl j) + c ^ j * Sl j) := by
  have heven : ∀ q, (-c) ^ (2 * q) = c ^ (2 * q) := fun q => (even_two_mul q).neg_pow c
  refine sum_range_nonneg_of_pairs _ (fun q => ?_) (fun q => ?_) n
  · have hs := scalar_step hb hcb h0 h1 (2 * q)
    have hp : 0 ≤ c ^ (2 * q) := by positivity
    have e1 : (-c) ^ (2 * q + 1) = -(c ^ (2 * q) * c) := by rw [pow_succ, heven]; ring
    rw [heven, e1, pow_succ]
    have h3 := mul_le_mul_of_nonneg_left hs hp
    have h4 := mul_nonneg hp (h0 (2 * q)).1
    have h5 := mul_nonneg hp (h0 (2 * q)).2
    nlinarith
  · rw [heven]
    have hp : 0 ≤ c ^ (2 * q) := by positivity
    have h4 := mul_nonneg hp (h0 (2 * q)).1
    have h5 := mul_nonneg hp (h0 (2 * q)).2
    nlinarith

private theorem scalar_upper {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hcb : c ≤ b / 8) {Ss Sl : ℕ → ℝ} (h0 : ∀ j, 0 ≤ Ss j ∧ 0 ≤ Sl j)
    (h1 : ∀ j, b * (j + 1 : ℕ) * Ss (j + 1) ≤ Ss j + Sl j) (n : ℕ) :
    ∑ j ∈ range (n + 1 + 1), ((-c) ^ j * (Ss j + Sl j) - c ^ j * Sl j) ≤ Ss 0 - c / 2 * (Ss 1 + Sl 1) := by
  have heven : ∀ q, (-c) ^ (2 * q) = c ^ (2 * q) := fun q => (even_two_mul q).neg_pow c
  have e1 : ∀ q, (-c) ^ (2 * q + 1) = -(c ^ (2 * q) * c) := fun q => by rw [pow_succ, heven]; ring
  have e2 : ∀ q, (-c) ^ (2 * q + 1 + 1) = c ^ (2 * q) * c * c := fun q => by rw [pow_succ, e1]; ring
  have key := sum_range_nonneg_of_pairs
    (fun k => -((-c) ^ (k + 1) * (Ss (k + 1) + Sl (k + 1)) - c ^ (k + 1) * Sl (k + 1)) - if k = 0 then c / 2 * (Ss 1 + Sl 1) else 0)
    (fun q => ?_) (fun q => ?_) (n + 1)
  · rw [sum_sub_distrib, sum_neg_distrib, Finset.sum_ite_eq' (range (n + 1)) 0 (fun _ => c / 2 * (Ss 1 + Sl 1)),
      ite_eq_left (mem_range.2 (Nat.succ_pos n))] at key
    rw [sum_range_succ']
    simp only [pow_zero, one_mul]
    linarith
  · have hs := scalar_step hb hcb h0 h1 (2 * q + 1)
    have hp : 0 ≤ c ^ (2 * q) * c := by positivity
    have h3 := mul_le_mul_of_nonneg_left hs hp
    have h4 := mul_nonneg hp (h0 (2 * q + 1)).1
    have h5 := mul_nonneg hp (h0 (2 * q + 1)).2
    simp only [e1, e2, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, pow_succ c]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp only [mul_zero, pow_zero, one_mul, zero_add, ite_true] at h3 h4 h5 ⊢
      nlinarith
    · rw [ite_eq_right (by omega)]
      nlinarith
  · have hp : 0 ≤ c ^ (2 * q) * c := by positivity
    have h4 := mul_nonneg hp (h0 (2 * q + 1)).1
    have h5 := mul_nonneg hp (h0 (2 * q + 1)).2
    simp only [e1, pow_succ c]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp only [mul_zero, pow_zero, one_mul, zero_add, ite_true] at h4 h5 ⊢
      nlinarith
    · rw [ite_eq_right (by omega)]
      nlinarith

/-- The scalar inequality for a cluster with `m` active cores. `Ss j` and `Sl j` are the sums over the sets of `j` flipped cores, for short and for
long words. -/
theorem alternating_scalar_bound (m : ℕ) (b : ℝ) (Ss Sl : ℕ → ℝ) (hb : 0 < b) (hb1 : b ≤ 1) (h0 : ∀ j, 0 ≤ Ss j ∧ 0 ≤ Sl j)
    (h1 : ∀ j, j + 1 ≤ m → b * (j + 1 : ℕ) * Ss (j + 1) ≤ Ss j + Sl j) (h2 : 1 ≤ m → b * m * Ss 0 ≤ Ss 1 + Sl 1) :
    let a := b / 8
    let u := 1 + a * b / 2
    let c := a / u
    |u ^ m * ∑ j ∈ range (m + 1), (-c) ^ j * (Ss j + Sl j)| ≤ (Ss 0 + Sl 0) + (u ^ m * ∑ j ∈ range (m + 1), c ^ j * Sl j - Sl 0) := by
  intro a u c
  have ha : 0 < a := by positivity
  have hu1 : 1 ≤ u := by
    have : 0 ≤ a * b / 2 := by positivity
    simp only [u]; linarith
  have hu : 0 < u := by linarith
  have hc : 0 < c := by positivity
  have hcb : c ≤ b / 8 := div_le_self ha.le hu1
  have hum : 0 < u ^ m := by positivity
  -- the sums do not see the terms after `m`
  let Ts : ℕ → ℝ := fun j => if j ≤ m then Ss j else 0
  let Tl : ℕ → ℝ := fun j => if j ≤ m then Sl j else 0
  have hTs : ∀ j, j ≤ m → Ts j = Ss j := fun j hj => ite_eq_left hj
  have hTl : ∀ j, j ≤ m → Tl j = Sl j := fun j hj => ite_eq_left hj
  have hT0 : ∀ j, 0 ≤ Ts j ∧ 0 ≤ Tl j := by
    intro j
    simp only [Ts, Tl]
    split_ifs
    · exact h0 j
    · exact ⟨le_rfl, le_rfl⟩
  have hT1 : ∀ j, b * (j + 1 : ℕ) * Ts (j + 1) ≤ Ts j + Tl j := by
    intro j
    by_cases hj : j + 1 ≤ m
    · rw [hTs _ hj, hTs j (by omega), hTl j (by omega)]
      exact h1 j hj
    · rw [show Ts (j + 1) = 0 from ite_eq_right hj, mul_zero]
      exact add_nonneg (hT0 j).1 (hT0 j).2
  have hsum : ∑ j ∈ range (m + 1), (-c) ^ j * (Ss j + Sl j) = ∑ j ∈ range (m + 1), (-c) ^ j * (Ts j + Tl j) :=
    sum_congr rfl fun j hj => by
      have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
      rw [hTs j hj', hTl j hj']
  have hsuml : ∑ j ∈ range (m + 1), c ^ j * Sl j = ∑ j ∈ range (m + 1), c ^ j * Tl j :=
    sum_congr rfl fun j hj => by rw [hTl j (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  rw [hsum, hsuml, ← hTs 0 (Nat.zero_le m), ← hTl 0 (Nat.zero_le m)]
  have hlow := scalar_lower hb hc hcb hT0 hT1 (m + 1)
  rw [sum_add_distrib] at hlow
  rw [abs_le]
  constructor
  · have h3 := mul_nonneg hum.le hlow
    have h4 := (hT0 0).1
    linarith
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have hup := scalar_upper hb hc hcb hT0 hT1 n
      rw [sum_sub_distrib] at hup
      have h3 : b * (n + 1 : ℕ) * Ts 0 ≤ Ts 1 + Tl 1 := by
        rw [hTs 0 (Nat.zero_le _), hTs 1 hm, hTl 1 hm]
        exact h2 hm
      have hinv : 1 - c * b / 2 = u⁻¹ := by
        have hne : u ≠ 0 := hu.ne'
        have : c * b / 2 = (a * b / 2) / u := by simp only [c]; ring
        rw [this, eq_comm, inv_eq_one_div, div_eq_iff hne, sub_mul, div_mul_cancel₀ _ hne]
        simp only [u]; ring
      have hbern : 1 - ((n + 1 : ℕ) : ℝ) * (c * b / 2) ≤ u⁻¹ ^ (n + 1) := by
        rw [← hinv]
        have h5 : (-2 : ℝ) ≤ -(c * b / 2) := by
          have : 0 < u⁻¹ := by positivity
          linarith
        have h6 := one_add_mul_le_pow h5 (n + 1)
        rw [← sub_eq_add_neg] at h6
        linarith
      have h7 : u ^ (n + 1) * (1 - ((n + 1 : ℕ) : ℝ) * (c * b / 2)) ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left hbern hum.le).trans ?_
        rw [← mul_pow, mul_inv_cancel₀ hu.ne', one_pow]
      have h8 : Ts 0 - c / 2 * (Ts 1 + Tl 1) ≤ (1 - ((n + 1 : ℕ) : ℝ) * (c * b / 2)) * Ts 0 := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ c / 2)
        linarith
      have h9 := mul_le_mul_of_nonneg_left (hup.trans h8) hum.le
      have h10 := mul_le_mul_of_nonneg_right h7 (hT0 0).1
      linarith

/-! ### Flips of several cores -/

theorem flip_comm (hF : 𝓕.IsGood) (i j : ι) (x : Conf V) : 𝓕.flip i (𝓕.flip j x) = 𝓕.flip j (𝓕.flip i x) := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have key : ∀ i j : ι, i ≠ j → ∀ v ∈ 𝓕.core i, 𝓕.flip i (𝓕.flip j x) v = 𝓕.flip i x v := fun i j hij v hv =>
    hF.flip_congr i _ _ (fun w hw => hF.flip_outside j x w (Finset.disjoint_left.1 (hF.disjoint i j hij) hw)) v hv
  funext v
  by_cases hi : v ∈ 𝓕.core i
  · rw [key i j hij v hi, hF.flip_outside j _ v (Finset.disjoint_left.1 (hF.disjoint i j hij) hi)]
  · rw [hF.flip_outside i _ v hi]
    by_cases hj : v ∈ 𝓕.core j
    · rw [key j i hij.symm v hj]
    · rw [hF.flip_outside j _ v hj, hF.flip_outside j _ v hj, hF.flip_outside i _ v hi]

/-- The flip of a core does not change whether a core is active. -/
theorem flip_flip_eq_iff (hF : 𝓕.IsGood) (i j : ι) (x : Conf V) : 𝓕.flip i (𝓕.flip j x) = 𝓕.flip j x ↔ 𝓕.flip i x = x := by
  rw [flip_comm hF]
  constructor
  · intro h
    rw [← hF.flip_flip j (𝓕.flip i x), h, hF.flip_flip]
  · intro h
    rw [h]

/-- The flip of all cores of `K`. -/
def flipSet (𝓕 : Frame V E ι) (K : Finset ι) (x : Conf V) : Conf V := (K.sort (· ≤ ·)).foldr 𝓕.flip x

theorem flipSet_empty (x : Conf V) : 𝓕.flipSet ∅ x = x := by
  simp [flipSet]

theorem flipSet_singleton (i : ι) (x : Conf V) : 𝓕.flipSet {i} x = 𝓕.flip i x := by
  simp [flipSet]

theorem flipSet_insert (hF : 𝓕.IsGood) {K : Finset ι} {i : ι} (hi : i ∉ K) (x : Conf V) : 𝓕.flipSet (insert i K) x = 𝓕.flip i (𝓕.flipSet K x) := by
  have : LeftCommutative 𝓕.flip := ⟨fun i j z => flip_comm hF i j z⟩
  have hperm : ((insert i K).sort (· ≤ ·)).Perm (i :: K.sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_cons.2 ⟨?_, Finset.sort_nodup _ _⟩)).2 fun j => ?_
    · rwa [Finset.mem_sort]
    · rw [Finset.mem_sort, List.mem_cons, Finset.mem_sort, Finset.mem_insert]
  unfold flipSet
  rw [hperm.foldr_eq, List.foldr_cons]

theorem flipSet_flip (hF : 𝓕.IsGood) (K : Finset ι) (i : ι) (x : Conf V) : 𝓕.flipSet K (𝓕.flip i x) = 𝓕.flip i (𝓕.flipSet K x) := by
  unfold flipSet
  induction K.sort (· ≤ ·) with
  | nil => rfl
  | cons j l ih => rw [List.foldr_cons, List.foldr_cons, ih, flip_comm hF]

theorem flip_flipSet_eq_iff (hF : 𝓕.IsGood) (K : Finset ι) (i : ι) (x : Conf V) :
    𝓕.flip i (𝓕.flipSet K x) = 𝓕.flipSet K x ↔ 𝓕.flip i x = x := by
  unfold flipSet
  induction K.sort (· ≤ ·) with
  | nil => rfl
  | cons j l ih => rw [List.foldr_cons, flip_flip_eq_iff hF, ih]

/-- The rows of one pulse. -/
theorem one_pulse_mul_apply (κ a : ℝ) (i : ι) (B : ROp V) (x y : Conf V) :
    ((1 + κ • 𝓕.actR i + a • 𝓕.flipR i) * B) x y =
      if 𝓕.flip i x ≠ x then (1 + κ) * B x y + a * B (𝓕.flip i x) y else B x y := by
  have h1 : (𝓕.actR i * B) x y = if 𝓕.flip i x ≠ x then B x y else 0 := by
    rw [Matrix.mul_apply]
    by_cases h : 𝓕.flip i x = x <;> simp [actR, h]
  have h2 : (𝓕.flipR i * B) x y = if 𝓕.flip i x ≠ x then B (𝓕.flip i x) y else 0 := by
    rw [Matrix.mul_apply]
    by_cases h : 𝓕.flip i x = x <;> simp [flipR, h]
  rw [add_mul, add_mul, one_mul, smul_mul_assoc, smul_mul_assoc, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    h1, h2, smul_eq_mul, smul_eq_mul]
  split_ifs
  · ring
  · ring

theorem pulse_empty (κ a : ℝ) : 𝓕.pulse κ a ∅ = 1 := by
  simp [pulse]

/-- The rows of a product of pulses, with the flips of sets of cores. -/
theorem pulse_mul_apply_flipSet (hF : 𝓕.IsGood) (κ a : ℝ) (J : Finset ι) (A : ROp V) (x y : Conf V) :
    (𝓕.pulse κ a J * A) x y = ∑ K ∈ (J.filter fun i => 𝓕.flip i x ≠ x).powerset,
      (1 + κ) ^ ((J.filter fun i => 𝓕.flip i x ≠ x).card - K.card) * a ^ K.card * A (𝓕.flipSet K x) y := by
  induction J using Finset.induction_on generalizing x with
  | empty => simp [pulse_empty, flipSet_empty]
  | insert i J hi ih =>
    rw [pulse_insert hF κ a hi, mul_assoc, one_pulse_mul_apply, ih x, ih (𝓕.flip i x)]
    have hfil : (J.filter fun j => 𝓕.flip j (𝓕.flip i x) ≠ 𝓕.flip i x) = J.filter fun j => 𝓕.flip j x ≠ x :=
      Finset.filter_congr fun j _ => not_congr (flip_flip_eq_iff hF j i x)
    rw [hfil, Finset.filter_insert]
    split_ifs with h
    · have hi' : i ∉ J.filter fun j => 𝓕.flip j x ≠ x := fun h' => hi (mem_of_mem_filter i h')
      set T := J.filter fun j => 𝓕.flip j x ≠ x with hT
      rw [Finset.sum_powerset_insert hi', Finset.mul_sum, Finset.mul_sum, Finset.card_insert_of_notMem hi']
      congr 1
      · refine Finset.sum_congr rfl fun K hK => ?_
        have hle := Finset.card_le_card (Finset.mem_powerset.1 hK)
        rw [Nat.sub_add_comm hle, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun K hK => ?_
        have hiK : i ∉ K := fun h' => hi' (Finset.mem_powerset.1 hK h')
        rw [Finset.card_insert_of_notMem hiK, Nat.add_sub_add_right, flipSet_insert hF hiK, flipSet_flip hF, pow_succ]
        ring
    · rfl

/-! ### Prepending a path -/

theorem wordProd_append {m M : ℕ} (p : Fin m → E) (w : Fin M → E) : 𝓕.wordProd (Fin.append p w) = 𝓕.wordProd p * 𝓕.wordProd w := by
  have h : ∀ {N : ℕ} (v : Fin N → E), 𝓕.wordProd v = ((List.ofFn v).map 𝓕.bond).prod := fun v => by
    rw [List.map_ofFn]
    rfl
  rw [h, h, h, List.ofFn_fin_append, List.map_append, List.prod_append]

theorem image_append {m M : ℕ} (p : Fin m → E) (w : Fin M → E) : univ.image (Fin.append p w) = univ.image p ∪ univ.image w := by
  ext e
  simp only [mem_image, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨k, rfl⟩
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · exact Or.inl ⟨k, (Fin.append_left p w k).symm⟩
    · exact Or.inr ⟨k, (Fin.append_right p w k).symm⟩
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨Fin.castAdd M k, Fin.append_left p w k⟩
    · exact ⟨Fin.natAdd m k, Fin.append_right p w k⟩

/-- Bonds inside of a core do not change the clusters. -/
theorem cluster_union_inside_core {B B' : Finset E} {i : ι} (hB' : B' ⊆ 𝓕.inside (𝓕.core i)) (r : ι) : 𝓕.cluster (B' ∪ B) r = 𝓕.cluster B r := by
  have h : 𝓕.Wired (B' ∪ B) = 𝓕.Wired B := by
    funext u v
    refine propext ⟨?_, ?_⟩
    · rintro (⟨e, he, h⟩ | h)
      · rcases mem_union.1 he with he | he
        · have h2 := hB' he
          simp only [inside, mem_filter, mem_univ, true_and] at h2
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨i, h2.1, h2.2⟩
          · exact Or.inr ⟨i, h2.2, h2.1⟩
        · exact Or.inl ⟨e, he, h⟩
      · exact Or.inr h
    · rintro (⟨e, he, h⟩ | h)
      · exact Or.inl ⟨e, mem_union_right _ he, h⟩
      · exact Or.inr h
  unfold cluster
  rw [h]

theorem Spans.append {r i : ι} {S : Finset V} {m M : ℕ} {p : Fin m → E} {w : Fin M → E} (hw : 𝓕.Spans r S w)
    (hp : ∀ k, p k ∈ 𝓕.inside (𝓕.core i)) (hi : 𝓕.core i ⊆ S) : 𝓕.Spans r S (Fin.append p w) := by
  refine ⟨fun k => ?_, ?_⟩
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · rw [Fin.append_left]
      have h := hp k
      simp only [inside, mem_filter, mem_univ, true_and] at h ⊢
      exact ⟨hi h.1, hi h.2⟩
    · rw [Fin.append_right]
      exact hw.1 k
  · rw [image_append, cluster_union_inside_core (i := i) _ r]
    · exact hw.2
    · intro e he
      obtain ⟨k, _, rfl⟩ := mem_image.1 he
      exact hp k

/-- The factor `b` is a decreasing function of the length of the path. -/
theorem weight_antitone {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) {R : ℕ} (hR : 1 ≤ R) :
    Antitone fun d : ℕ => (t / 2) ^ d / ∏ j ∈ range d, ((R : ℝ) + j) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  refine antitone_nat_of_succ_le fun d => ?_
  have hP : 0 < ∏ j ∈ range d, ((R : ℝ) + j) := Finset.prod_pos fun j _ => by positivity
  have hRd : 1 ≤ (R : ℝ) + d := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  rw [prod_range_succ, pow_succ, mul_div_mul_comm]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [div_le_one (by linarith)]
  linarith

theorem weight_pos {t : ℝ} (ht : 0 < t) {R : ℕ} (hR : 1 ≤ R) (d : ℕ) : 0 < (t / 2) ^ d / ∏ j ∈ range d, ((R : ℝ) + j) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  exact div_pos (by positivity) (Finset.prod_pos fun j _ => by positivity)

theorem weight_le_one {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) {R : ℕ} (hR : 1 ≤ R) (d : ℕ) : (t / 2) ^ d / ∏ j ∈ range d, ((R : ℝ) + j) ≤ 1 := by
  simpa using weight_antitone ht ht2 hR (Nat.zero_le d)

theorem factorial_add_le {R M : ℕ} (hM : M < R) (m : ℕ) : ((m + M).factorial : ℝ) ≤ M.factorial * ∏ j ∈ range m, ((R : ℝ) + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, show m + 1 + M = (m + M) + 1 by ring, Nat.factorial_succ, Nat.cast_mul, ← mul_assoc, mul_comm]
    refine mul_le_mul ih ?_ (by positivity) (by positivity)
    have : m + M + 1 ≤ R + m := by omega
    exact_mod_cast this

/-- The change of the weight of a word if a path of `m` steps is put in front of it. -/
theorem weight_step {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) {d R M m : ℕ} (hR : 1 ≤ R) (hm : m ≤ d) (hM : M < R) :
    (t / 2) ^ d / (∏ j ∈ range d, ((R : ℝ) + j)) * (t ^ M / M.factorial) ≤ t ^ (m + M) / (m + M).factorial * (1 / 2) ^ m := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hP : 0 < ∏ j ∈ range m, ((R : ℝ) + j) := Finset.prod_pos fun j _ => by positivity
  have h1 : (t / 2) ^ d / ∏ j ∈ range d, ((R : ℝ) + j) ≤ (t / 2) ^ m / ∏ j ∈ range m, ((R : ℝ) + j) := weight_antitone ht ht2 hR hm
  have hf : (0 : ℝ) < M.factorial := by exact_mod_cast M.factorial_pos
  have hf2 : (0 : ℝ) < (m + M).factorial := by exact_mod_cast (m + M).factorial_pos
  calc _ ≤ (t / 2) ^ m / (∏ j ∈ range m, ((R : ℝ) + j)) * (t ^ M / M.factorial) := by gcongr
    _ = (t / 2) ^ m * t ^ M / (M.factorial * ∏ j ∈ range m, ((R : ℝ) + j)) := by
        field_simp
    _ ≤ (t / 2) ^ m * t ^ M / (m + M).factorial := by
        gcongr
        exact factorial_add_le hM m
    _ = _ := by
        rw [pow_add, div_pow, one_div, inv_pow]
        ring

open Classical in
/-- The sum over the words that span `S` and start in the core `i`. -/
noncomputable def firstSum (𝓕 : Frame V E ι) (r i : ι) (S : Finset V) (M : ℕ) (x y : Conf V) : ℝ :=
  ∑ w : Fin M → E, if 𝓕.Spans r S w ∧ ∃ h : 0 < M, w ⟨0, h⟩ ∈ 𝓕.inside (𝓕.core i) then 𝓕.wordProd w x y else 0

open Classical in
theorem clusterCoeff_apply (r : ι) (S : Finset V) (M : ℕ) (x y : Conf V) :
    𝓕.clusterCoeff r S M x y = 1 / (M.factorial : ℝ) * ∑ w : Fin M → E, if 𝓕.Spans r S w then 𝓕.wordProd w x y else 0 := by
  unfold clusterCoeff
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> rfl

theorem firstSum_nonneg (r i : ι) (S : Finset V) (M : ℕ) (x y : Conf V) : 0 ≤ 𝓕.firstSum r i S M x y := by
  classical
  unfold firstSum
  refine Finset.sum_nonneg fun w _ => ?_
  split_ifs
  · exact wordProd_nonneg w x y
  · exact le_rfl

/-- The first bond lies in at most one core. -/
theorem sum_firstSum_le (hF : 𝓕.IsGood) (r : ι) (S : Finset V) (J : Finset ι) {t : ℝ} (ht : 0 ≤ t) (M : ℕ) (x y : Conf V) :
    ∑ i ∈ J, t ^ M / (M.factorial : ℝ) * 𝓕.firstSum r i S M x y ≤ t ^ M * 𝓕.clusterCoeff r S M x y := by
  classical
  rw [← Finset.mul_sum, clusterCoeff_apply, ← mul_assoc, mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold firstSum
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ => ?_
  have hw := wordProd_nonneg (𝓕 := 𝓕) w x y
  by_cases h : ∃ i ∈ J, 𝓕.Spans r S w ∧ ∃ h : 0 < M, w ⟨0, h⟩ ∈ 𝓕.inside (𝓕.core i)
  · obtain ⟨i, hi, hs, hM, hin⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi, ite_eq_left ⟨hs, hM, hin⟩, ite_eq_left hs]
    intro j _ hji
    refine ite_eq_right ?_
    rintro ⟨_, _, hj⟩
    simp only [inside, mem_filter, mem_univ, true_and] at hin hj
    exact Finset.disjoint_left.1 (hF.disjoint j i hji) hj.1 hin.1
  · push Not at h
    rw [Finset.sum_eq_zero fun i hi => ite_eq_right fun hc => ?_]
    · split_ifs
      · exact hw
      · exact le_rfl
    · obtain ⟨hs, hM, hin⟩ := hc
      exact h i hi hs hM hin

theorem summable_firstSum (hF : 𝓕.IsGood) {t : ℝ} (ht : 0 ≤ t) (r i : ι) (S : Finset V) (x y : Conf V) :
    Summable fun M : ℕ => t ^ M / (M.factorial : ℝ) * 𝓕.firstSum r i S M x y := by
  refine Summable.of_nonneg_of_le (fun M => mul_nonneg (by positivity) (firstSum_nonneg r i S M x y)) (fun M => ?_) (summable_cluster hF t r S x y)
  simpa using sum_firstSum_le hF r S {i} ht M x y

/-- The words from the flipped configuration, with the path in front. -/
theorem half_pow_mul_sum_le_firstSum (r : ι) {S : Finset V} {i : ι} (hi : 𝓕.core i ⊆ S) {x : Conf V} {m : ℕ} (hm : 1 ≤ m) {p : Fin m → E}
    (hp : ∀ k, p k ∈ 𝓕.inside (𝓕.core i)) (hpx : (1 / 2 : ℝ) ^ m ≤ 𝓕.wordProd p x (𝓕.flip i x)) (M : ℕ) (y : Conf V) :
    (1 / 2) ^ m * ((M.factorial : ℝ) * 𝓕.clusterCoeff r S M (𝓕.flip i x) y) ≤ 𝓕.firstSum r i S (m + M) x y := by
  classical
  have hf : (M.factorial : ℝ) ≠ 0 := by exact_mod_cast M.factorial_ne_zero
  rw [clusterCoeff_apply, ← mul_assoc (M.factorial : ℝ), mul_one_div_cancel hf, one_mul, Finset.mul_sum]
  have hinj : Function.Injective fun w : Fin M → E => Fin.append p w := by
    intro w w' h
    funext k
    have := congrFun h (Fin.natAdd m k)
    simpa only [Fin.append_right] using this
  unfold firstSum
  set g : (Fin (m + M) → E) → ℝ := fun w =>
    if 𝓕.Spans r S w ∧ ∃ h : 0 < m + M, w ⟨0, h⟩ ∈ 𝓕.inside (𝓕.core i) then 𝓕.wordProd w x y else 0 with hg
  have hg0 : ∀ w, 0 ≤ g w := by
    intro w
    simp only [hg]
    split_ifs
    · exact wordProd_nonneg w x y
    · exact le_rfl
  calc _ ≤ ∑ w : Fin M → E, g (Fin.append p w) := by
        refine Finset.sum_le_sum fun w _ => ?_
        split_ifs with hw
        · have hfirst : ∃ h : 0 < m + M, Fin.append p w ⟨0, h⟩ ∈ 𝓕.inside (𝓕.core i) := by
            refine ⟨by omega, ?_⟩
            have h0 : (⟨0, by omega⟩ : Fin (m + M)) = Fin.castAdd M ⟨0, hm⟩ := rfl
            rw [h0, Fin.append_left]
            exact hp _
          rw [hg]
          simp only
          rw [ite_eq_left ⟨hw.append hp hi, hfirst⟩, wordProd_append, Matrix.mul_apply]
          refine le_trans ?_ (Finset.single_le_sum (f := fun z => 𝓕.wordProd p x z * 𝓕.wordProd w z y)
            (fun z _ => mul_nonneg (wordProd_nonneg p x z) (wordProd_nonneg w z y)) (mem_univ (𝓕.flip i x)))
          exact mul_le_mul_of_nonneg_right hpx (wordProd_nonneg w _ y)
        · rw [mul_zero]
          exact hg0 _
    _ = ∑ w ∈ univ.image (fun w : Fin M → E => Fin.append p w), g w := (Finset.sum_image fun _ _ _ _ h => hinj h).symm
    _ ≤ ∑ w, g w := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => hg0 w

/-- The factor `b` times the short part at `flip i x` is at most the part of `E_S` at `x` with the first bond in the core `i`. -/
theorem weight_mul_short_le_tsum (hF : 𝓕.IsGood) {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) {d R : ℕ} (hR : 1 ≤ R) (hp : 𝓕.HasPaths d) (r : ι)
    {S : Finset V} {i : ι} (hi : 𝓕.core i ⊆ S) {x : Conf V} (hx : 𝓕.flip i x ≠ x) (y : Conf V) :
    ((t / 2) ^ d / ∏ j ∈ range d, ((R : ℝ) + j)) * 𝓕.clusterShort t R r S (𝓕.flip i x) y ≤
      ∑' M : ℕ, t ^ M / (M.factorial : ℝ) * 𝓕.firstSum r i S M x y := by
  obtain ⟨m, hm1, hmd, p, hpin, hpx⟩ := hp i x hx
  set f : ℕ → ℝ := fun M => t ^ M / (M.factorial : ℝ) * 𝓕.firstSum r i S M x y with hfdef
  have hf0 : ∀ M, 0 ≤ f M := fun M => mul_nonneg (by positivity) (firstSum_nonneg r i S M x y)
  unfold clusterShort
  rw [Matrix.sum_apply, Finset.mul_sum]
  calc _ ≤ ∑ M ∈ range R, f (m + M) := by
        refine Finset.sum_le_sum fun M hM => ?_
        rw [Matrix.smul_apply, smul_eq_mul]
        have hfM : (0 : ℝ) < M.factorial := by exact_mod_cast M.factorial_pos
        have h1 := weight_step ht ht2 hR hmd (mem_range.1 hM)
        have h2 := half_pow_mul_sum_le_firstSum r hi hm1 hpin hpx M y
        have h3 : 0 ≤ (M.factorial : ℝ) * 𝓕.clusterCoeff r S M (𝓕.flip i x) y := mul_nonneg hfM.le (clusterCoeff_nonneg r S M _ y)
        calc _ = (t / 2) ^ d / (∏ j ∈ range d, ((R : ℝ) + j)) * (t ^ M / M.factorial) *
              ((M.factorial : ℝ) * 𝓕.clusterCoeff r S M (𝓕.flip i x) y) := by
              field_simp
          _ ≤ t ^ (m + M) / (m + M).factorial * (1 / 2) ^ m * ((M.factorial : ℝ) * 𝓕.clusterCoeff r S M (𝓕.flip i x) y) :=
              mul_le_mul_of_nonneg_right h1 h3
          _ = t ^ (m + M) / (m + M).factorial * ((1 / 2) ^ m * ((M.factorial : ℝ) * 𝓕.clusterCoeff r S M (𝓕.flip i x) y)) := mul_assoc _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ∑ M ∈ (range R).map (addLeftEmbedding m), f M := by
        rw [Finset.sum_map]
        rfl
    _ ≤ ∑' M, f M := Summable.sum_le_tsum _ (fun M _ => hf0 M) (summable_firstSum hF ht.le r i S x y)

/-- The first bond lies in at most one core, so the parts for different cores add up to at most `E_S`; with the factor `b` in brackets. -/
theorem weight_mul_sum_short_le (hF : 𝓕.IsGood) {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) {d R : ℕ} (hR : 1 ≤ R) (hp : 𝓕.HasPaths d) (r : ι)
    {S : Finset V} (J : Finset ι) (x : Conf V) (hJ : ∀ i ∈ J, 𝓕.core i ⊆ S ∧ 𝓕.flip i x ≠ x) (y : Conf V) :
    ((t / 2) ^ d / ∏ j ∈ range d, ((R : ℝ) + j)) * ∑ i ∈ J, 𝓕.clusterShort t R r S (𝓕.flip i x) y ≤ 𝓕.clusterExp t r S x y := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i hi => weight_mul_short_le_tsum hF ht ht2 hR hp r (hJ i hi).1 (hJ i hi).2 y).trans ?_
  have hsum : ∀ i ∈ J, Summable fun M : ℕ => t ^ M / (M.factorial : ℝ) * 𝓕.firstSum r i S M x y :=
    fun i _ => summable_firstSum hF ht.le r i S x y
  rw [← Summable.tsum_finsetSum hsum]
  exact Summable.tsum_le_tsum (fun M => sum_firstSum_le hF r S J ht.le M x y) (summable_sum hsum) (summable_cluster hF t r S x y)

/-! ### The bounds for one cluster -/

/-- The rows of a product of pulses, ordered by the number of flipped cores. -/
theorem pulse_mul_apply_card (hF : 𝓕.IsGood) {κ : ℝ} (hκ : 1 + κ ≠ 0) (a : ℝ) (J : Finset ι) (A : ROp V) (x y : Conf V) :
    (𝓕.pulse κ a J * A) x y = (1 + κ) ^ (J.filter fun i => 𝓕.flip i x ≠ x).card *
      ∑ j ∈ range ((J.filter fun i => 𝓕.flip i x ≠ x).card + 1), (a / (1 + κ)) ^ j *
        ∑ K ∈ (J.filter fun i => 𝓕.flip i x ≠ x).powersetCard j, A (𝓕.flipSet K x) y := by
  rw [pulse_mul_apply_flipSet hF, Finset.sum_powerset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K hK => ?_
  rw [(Finset.mem_powersetCard.1 hK).2, ← mul_assoc]
  congr 1
  nth_rewrite 2 [← Nat.sub_add_cancel hj']
  rw [pow_add, div_pow]
  field_simp

/-- Every set of `j + 1` elements arises in `j + 1` ways from a set of `j` elements and one more element. -/
theorem sum_powersetCard_succ_mul (T : Finset ι) (j : ℕ) (g : Finset ι → ℝ) :
    ((j + 1 : ℕ) : ℝ) * ∑ K ∈ T.powersetCard (j + 1), g K = ∑ K ∈ T.powersetCard j, ∑ i ∈ T \ K, g (insert i K) := by
  have h1 : ((j + 1 : ℕ) : ℝ) * ∑ K ∈ T.powersetCard (j + 1), g K = ∑ K ∈ T.powersetCard (j + 1), ∑ _i ∈ K, g K := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK => ?_
    rw [Finset.sum_const, (Finset.mem_powersetCard.1 hK).2, nsmul_eq_mul]
  rw [h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun q _ => ⟨q.1.erase q.2, q.2⟩) (fun q _ => ⟨insert q.2 q.1, q.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨K, i⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    refine ⟨⟨(erase_subset _ _).trans h.1.1, ?_⟩, h.1.1 h.2, notMem_erase _ _⟩
    rw [card_erase_of_mem h.2, h.1.2]
    rfl
  · rintro ⟨K, i⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    refine ⟨⟨insert_subset h.2.1 h.1.1, ?_⟩, mem_insert_self _ _⟩
    rw [card_insert_of_notMem h.2.2, h.1.2]
  · rintro ⟨K, i⟩ h
    simp only [mem_sigma] at h
    simp only [insert_erase h.2]
  · rintro ⟨K, i⟩ h
    simp only [mem_sigma, mem_sdiff] at h
    simp only [erase_insert h.2.2]
  · rintro ⟨K, i⟩ h
    simp only [mem_sigma] at h
    simp only [insert_erase h.2]

theorem clusterShort_nonneg {t : ℝ} (ht : 0 ≤ t) (R : ℕ) (r : ι) (S : Finset V) (x y : Conf V) : 0 ≤ 𝓕.clusterShort t R r S x y := by
  unfold clusterShort
  rw [Matrix.sum_apply]
  refine Finset.sum_nonneg fun M _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (clusterCoeff_nonneg r S M x y)

theorem clusterExp_eq_add (t : ℝ) (R : ℕ) (r : ι) (S : Finset V) (x y : Conf V) :
    𝓕.clusterExp t r S x y = 𝓕.clusterShort t R r S x y + 𝓕.clusterLong t R r S x y := by
  unfold clusterLong
  rw [Matrix.sub_apply]
  ring

/-- **One cluster with any number of cores**, for the pulses `1 + (ab/2) P_i - a X_i` of Theorem 4.2, `a = b/8`. -/
theorem abs_pulse_mul_cluster_le (hF : 𝓕.IsGood) {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) {d R : ℕ} (hd : 1 ≤ d) (hR : 1 ≤ R) (hp : 𝓕.HasPaths d) (r : ι)
    {S : Finset V} (hS : 𝓕.Closed S) {b : ℝ} (hb : b = (t / 2) ^ d / ∏ j ∈ range d, ((R : ℝ) + j)) (x y : Conf V) :
    |(𝓕.pulse (b / 8 * b / 2) (-(b / 8)) (𝓕.coresIn S) * 𝓕.clusterExp t r S) x y| ≤
      (𝓕.clusterExp t r S + (𝓕.pulse (b / 8 * b / 2) (b / 8) (𝓕.coresIn S) - 1) * 𝓕.clusterLong t R r S) x y := by
  have hb0 : 0 < b := hb ▸ weight_pos ht hR d
  have hb1 : b ≤ 1 := hb ▸ weight_le_one ht ht2 hR d
  have hu : 1 + b / 8 * b / 2 ≠ 0 := by positivity
  set T := (𝓕.coresIn S).filter fun i => 𝓕.flip i x ≠ x with hT
  have hcore : ∀ i ∈ T, 𝓕.core i ⊆ S ∧ 𝓕.flip i x ≠ x := by
    intro i hi
    simpa [hT, coresIn] using hi
  let Ss : ℕ → ℝ := fun j => ∑ K ∈ T.powersetCard j, 𝓕.clusterShort t R r S (𝓕.flipSet K x) y
  let Sl : ℕ → ℝ := fun j => ∑ K ∈ T.powersetCard j, 𝓕.clusterLong t R r S (𝓕.flipSet K x) y
  have hadd : ∀ j, ∑ K ∈ T.powersetCard j, 𝓕.clusterExp t r S (𝓕.flipSet K x) y = Ss j + Sl j := by
    intro j
    simp only [Ss, Sl, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun K _ => clusterExp_eq_add t R r S _ y
  have hs0 : Ss 0 = 𝓕.clusterShort t R r S x y := by simp [Ss, flipSet_empty]
  have hl0 : Sl 0 = 𝓕.clusterLong t R r S x y := by simp [Sl, flipSet_empty]
  have key := alternating_scalar_bound T.card b Ss Sl hb0 hb1
    (fun j => ⟨Finset.sum_nonneg fun K _ => clusterShort_nonneg ht.le R r S _ y,
      Finset.sum_nonneg fun K _ => clusterLong_nonneg hF ht.le R r S _ y⟩)
    (fun j _ => ?_) (fun _ => ?_)
  · rw [Matrix.add_apply, sub_mul, one_mul, Matrix.sub_apply, pulse_mul_apply_card hF hu, pulse_mul_apply_card hF hu,
      clusterExp_eq_add t R r S x y, ← hT, ← hs0, ← hl0]
    simp only [hadd, neg_div]
    exact key
  · -- one more flip
    rw [← hadd j, mul_assoc, sum_powersetCard_succ_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun K _ => ?_
    have h := weight_mul_sum_short_le hF ht ht2 hR hp r (S := S) (T \ K) (𝓕.flipSet K x) (fun i hi => ?_) y
    · rw [← hb] at h
      refine le_trans (le_of_eq ?_) h
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [flipSet_insert hF (mem_sdiff.1 hi).2]
    · have hi' := hcore i (mem_sdiff.1 hi).1
      exact ⟨hi'.1, fun h => hi'.2 ((flip_flipSet_eq_iff hF K i x).1 h)⟩
  · -- one flip back to the start
    rw [← hadd 1, hs0, Finset.powersetCard_one, Finset.sum_map, mul_comm b, mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := hcore i hi
    have h := weight_mul_sum_short_le hF ht ht2 hR hp r (S := S) {i} (𝓕.flip i x) (fun j hj => ?_) y
    · rw [← hb, Finset.sum_singleton, hF.flip_flip] at h
      simpa only [Function.Embedding.coeFn_mk, flipSet_singleton] using h
    · rw [Finset.mem_singleton.1 hj, hF.flip_flip]
      exact ⟨hi'.1, hi'.2.symm⟩

/-- **A cluster with one core**, for the pulse `1 + a b P - a X` of Lemma 4.3, `a = b/8`. -/
theorem abs_pulse_mul_single_le (hF : 𝓕.IsGood) {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) {d R : ℕ} (hd : 1 ≤ d) (hR : 1 ≤ R) (hp : 𝓕.HasPaths d) (r : ι)
    {S : Finset V} (hS : 𝓕.Closed S) (hone : 𝓕.coresIn S = {r}) {b : ℝ} (hb : b = (t / 2) ^ d / ∏ j ∈ range d, ((R : ℝ) + j)) (x y : Conf V) :
    |(𝓕.pulse (b / 8 * b) (-(b / 8)) (𝓕.coresIn S) * 𝓕.clusterExp t r S) x y| ≤
      (𝓕.clusterExp t r S + (𝓕.pulse (b / 8 * b) (b / 8) (𝓕.coresIn S) - 1) * 𝓕.clusterLong t R r S) x y := by
  have hb0 : 0 < b := hb ▸ weight_pos ht hR d
  have hb1 : b ≤ 1 := hb ▸ weight_le_one ht ht2 hR d
  have hpulse : ∀ κ a : ℝ, 𝓕.pulse κ a (𝓕.coresIn S) = 1 + κ • 𝓕.actR r + a • 𝓕.flipR r := by
    intro κ a
    rw [hone]
    simp [pulse]
  have hr : 𝓕.core r ⊆ S := by
    have : r ∈ 𝓕.coresIn S := by rw [hone]; exact mem_singleton_self r
    simpa [coresIn] using this
  have hs := clusterShort_nonneg (𝓕 := 𝓕) ht.le R r S
  have hl := clusterLong_nonneg hF ht.le R r S
  rw [Matrix.add_apply, sub_mul, one_mul, Matrix.sub_apply, hpulse, hpulse, one_pulse_mul_apply, one_pulse_mul_apply]
  by_cases h : 𝓕.flip r x = x
  · rw [ite_eq_right (not_not.2 h), ite_eq_right (not_not.2 h), sub_self, add_zero, abs_of_nonneg (clusterExp_nonneg ht.le r S x y)]
  · rw [ite_eq_left h, ite_eq_left h]
    have h1 := weight_mul_sum_short_le hF ht ht2 hR hp r (S := S) {r} x (fun i hi => by rw [mem_singleton.1 hi]; exact ⟨hr, h⟩) y
    have h2 := weight_mul_sum_short_le hF ht ht2 hR hp r (S := S) {r} (𝓕.flip r x)
      (fun i hi => by rw [mem_singleton.1 hi, hF.flip_flip]; exact ⟨hr, Ne.symm h⟩) y
    rw [← hb, sum_singleton] at h1 h2
    rw [hF.flip_flip] at h2
    rw [clusterExp_eq_add t R r S] at h1 h2
    rw [clusterExp_eq_add t R r S x y, clusterExp_eq_add t R r S (𝓕.flip r x) y]
    have p1 := hs x y
    have p2 := hs (𝓕.flip r x) y
    have p3 := hl x y
    have p4 := hl (𝓕.flip r x) y
    generalize 𝓕.clusterShort t R r S x y = s at *
    generalize 𝓕.clusterShort t R r S (𝓕.flip r x) y = s' at *
    generalize 𝓕.clusterLong t R r S x y = l at *
    generalize 𝓕.clusterLong t R r S (𝓕.flip r x) y = l' at *
    have q1 := mul_nonneg hb0.le p1
    have q2 := mul_nonneg hb0.le p2
    have q3 := mul_nonneg hb0.le p3
    have q4 := mul_nonneg hb0.le p4
    have q5 := mul_nonneg hb0.le q1
    have q6 := mul_nonneg hb0.le q3
    have q7 := mul_le_mul_of_nonneg_left h2 hb0.le
    rw [abs_le]
    constructor <;> nlinarith

end Frame

end J1J2NeelLRO
