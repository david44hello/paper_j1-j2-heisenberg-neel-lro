-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Signs.Recursion
public import J1J2NeelLRO.Signs.Alternating
public import J1J2NeelLRO.Signs.Walk
public import J1J2NeelLRO.Signs.Spread
import all J1J2NeelLRO.Signs.Frame

/-!
# The two norm bounds for the pulses
-/

public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace J1J2NeelLRO

namespace Frame
variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {𝓕 : Frame V E ι}

open Classical in
/-- The norms of the coefficients of all clusters with `k` cores add up to at most `16^(M + k m)`. -/
theorem sum_norm_clusterCoeff_le (hF : 𝓕.IsGood) {m : ℕ} (hG : 𝓕.IsLattice m) (r : ι) (M k : ℕ) :
    ∑ S ∈ univ.filter (fun S => 𝓕.core r ⊆ S ∧ (𝓕.coresIn S).card = k), ‖𝓕.clusterCoeff r S M‖ ≤ (16 : ℝ) ^ (M + k * m) := by
  have h1 : ∀ S : Finset V, ‖𝓕.clusterCoeff r S M‖ ≤ (1 / (M.factorial : ℝ)) * ∑ w : Fin M → E, if 𝓕.Spans r S w then (1 : ℝ) else 0 := by
    intro S
    rw [clusterCoeff, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)) (by positivity)
    split_ifs
    · exact norm_wordProd_le hF w
    · rw [norm_zero]
  refine (Finset.sum_le_sum fun S _ => h1 S).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ w : Fin M → E, (∑ S ∈ univ.filter (fun S => 𝓕.core r ⊆ S ∧ (𝓕.coresIn S).card = k), if 𝓕.Spans r S w then (1 : ℝ) else 0) ≤
      if ∃ S, 𝓕.Spans r S w ∧ 𝓕.core r ⊆ S ∧ (𝓕.coresIn S).card = k then 1 else 0 := by
    intro w
    by_cases h : ∃ S, 𝓕.Spans r S w ∧ 𝓕.core r ⊆ S ∧ (𝓕.coresIn S).card = k
    · rw [if_pos h, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h3 : ((univ.filter (fun S => 𝓕.core r ⊆ S ∧ (𝓕.coresIn S).card = k)).filter fun S => 𝓕.Spans r S w).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun S hS S' hS' => ?_
        rw [← (Finset.mem_filter.mp hS).2.2, ← (Finset.mem_filter.mp hS').2.2]
      exact_mod_cast h3
    · rw [if_neg h]
      refine le_of_eq (Finset.sum_eq_zero fun S hS => if_neg fun hw => h ⟨S, hw, (Finset.mem_filter.mp hS).2⟩)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => h2 w) (by positivity)).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, one_div, inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast card_spanning_words_le hF hG r M k

/-! ### Tails of the clusters -/

/-- The words with at least `R` events, summed over the clusters with `k` cores. -/
private theorem sum_norm_clusterLong_le (hF : 𝓕.IsGood) {m : ℕ} (hG : 𝓕.IsLattice m) (r : ι) (R k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : 16 * t < 1) :
    ∑ S ∈ univ.filter (fun S => 𝓕.core r ⊆ S ∧ (𝓕.coresIn S).card = k), ‖𝓕.clusterLong t R r S‖ ≤
      (16 : ℝ) ^ (k * m) * (16 * t) ^ R / (1 - 16 * t) := by
  classical
  set 𝒮 := univ.filter (fun S => 𝓕.core r ⊆ S ∧ (𝓕.coresIn S).card = k) with h𝒮
  have hone : ∀ S ∈ 𝒮, ∀ M, ‖𝓕.clusterCoeff r S M‖ ≤ (16 : ℝ) ^ (M + k * m) := fun S hS M =>
    (Finset.single_le_sum (f := fun S => ‖𝓕.clusterCoeff r S M‖) (fun _ _ => norm_nonneg _) hS).trans
      (sum_norm_clusterCoeff_le hF hG r M k)
  have hgeo : HasSum (fun j : ℕ => (16 : ℝ) ^ (k * m) * (16 * t) ^ R * (16 * t) ^ j) ((16 : ℝ) ^ (k * m) * (16 * t) ^ R / (1 - 16 * t)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one (by positivity) ht1).mul_left _
  have hterm : ∀ j : ℕ, t ^ (j + R) * (16 : ℝ) ^ (j + R + k * m) = (16 : ℝ) ^ (k * m) * (16 * t) ^ R * (16 * t) ^ j := by
    intro j
    rw [mul_pow, mul_pow, pow_add, pow_add, pow_add]
    ring
  have hsumm : ∀ S ∈ 𝒮, Summable fun j : ℕ => ‖t ^ (j + R) • 𝓕.clusterCoeff r S (j + R)‖ := by
    intro S hS
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hgeo.summable
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← hterm]
    exact mul_le_mul_of_nonneg_left (hone S hS _) (by positivity)
  have hlong : ∀ S ∈ 𝒮, 𝓕.clusterLong t R r S = ∑' j : ℕ, t ^ (j + R) • 𝓕.clusterCoeff r S (j + R) := by
    intro S hS
    have h1 := (Summable.of_norm (hsumm S hS)).hasSum
    ext x y
    have h2 := Pi.hasSum.mp (Pi.hasSum.mp h1 x) y
    rw [clusterLong_eq_tsum hF, ← h2.tsum_eq]
    exact tsum_congr fun j => rfl
  calc ∑ S ∈ 𝒮, ‖𝓕.clusterLong t R r S‖ ≤ ∑ S ∈ 𝒮, ∑' j : ℕ, ‖t ^ (j + R) • 𝓕.clusterCoeff r S (j + R)‖ := by
        refine Finset.sum_le_sum fun S hS => ?_
        rw [hlong S hS]
        exact norm_tsum_le_tsum_norm (hsumm S hS)
    _ = ∑' j : ℕ, ∑ S ∈ 𝒮, ‖t ^ (j + R) • 𝓕.clusterCoeff r S (j + R)‖ := (Summable.tsum_finsetSum hsumm).symm
    _ ≤ ∑' j : ℕ, (16 : ℝ) ^ (k * m) * (16 * t) ^ R * (16 * t) ^ j := by
        refine Summable.tsum_le_tsum (fun j => ?_) (summable_sum hsumm) hgeo.summable
        rw [← hterm]
        simp only [norm_smul, Real.norm_of_nonneg (pow_nonneg ht (j + R))]
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_norm_clusterCoeff_le hF hG r (j + R) k) (by positivity)
    _ = _ := hgeo.tsum_eq

/-- Several cores with large distances need many events. -/
private theorem clusterCoeff_eq_zero_of_lt (hF : 𝓕.IsGood) (dist : V → V → ℕ) (h0 : ∀ u, dist u u = 0) (hsymm : ∀ u v, dist u v = dist v u)
    (htri : ∀ u v w, dist u w ≤ dist u v + dist v w) (hbond : ∀ e, dist (𝓕.fst e) (𝓕.snd e) ≤ 1) {D : ℕ}
    (hcores : ∀ i j, i ≠ j → ∀ u ∈ 𝓕.core i, ∀ v ∈ 𝓕.core j, 2 * D < dist u v) (r : ι) {S : Finset V} (hk : 2 ≤ (𝓕.coresIn S).card)
    {M : ℕ} (hM : M < (𝓕.coresIn S).card * D) : 𝓕.clusterCoeff r S M = 0 := by
  classical
  unfold clusterCoeff
  rw [Finset.sum_eq_zero, smul_zero]
  intro w _
  rw [if_neg]
  intro hw
  exact absurd (card_cores_mul_le hF dist h0 hsymm htri hbond hcores r hw hk) (by omega)

private theorem clusterLong_eq_of_zero (t : ℝ) {R R' : ℕ} (r : ι) {S : Finset V} (h : ∀ M, M < R' → 𝓕.clusterCoeff r S M = 0) (hR : R ≤ R') :
    𝓕.clusterLong t R r S = 𝓕.clusterLong t R' r S := by
  have h1 : ∀ Q ≤ R', 𝓕.clusterShort t Q r S = 0 := fun Q hQ =>
    Finset.sum_eq_zero fun M hM => by rw [h M (lt_of_lt_of_le (Finset.mem_range.mp hM) hQ), smul_zero]
  unfold clusterLong
  rw [h1 R hR, h1 R' le_rfl]

private theorem clusterLong_zero (t : ℝ) (r : ι) (S : Finset V) : 𝓕.clusterLong t 0 r S = 𝓕.clusterExp t r S := by
  unfold clusterLong clusterShort
  rw [Finset.range_zero, Finset.sum_empty, sub_zero]

/-- The product of the pulses with positive coefficients is at least `1`, entry by entry. -/
private theorem one_le_pulse (hF : 𝓕.IsGood) {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (J : Finset ι) (x y : Conf V) :
    0 ≤ (𝓕.pulse κ a J - 1) x y := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [pulse]
  | insert i J hi ih =>
    have h1 : 𝓕.pulse κ a (insert i J) - 1 = (κ • 𝓕.actR i + a • 𝓕.flipR i) * 𝓕.pulse κ a J + (𝓕.pulse κ a J - 1) := by
      rw [pulse_insert hF κ a hi, add_assoc, Matrix.add_mul, Matrix.one_mul]
      abel
    rw [h1, Matrix.add_apply]
    refine add_nonneg (mul_nonneg_entries (fun x y => ?_) (fun x y => pulse_nonneg hκ ha J x y) x y) ih
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, actR, flipR]
    refine add_nonneg (mul_nonneg hκ ?_) (mul_nonneg ha ?_) <;> split_ifs <;> norm_num

private theorem one_add_pow_sub_one_le {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) : (1 + x) ^ k - 1 ≤ x * (2 ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (0 : ℝ) ≤ 2 ^ k - 1 := by have := one_le_pow₀ (n := k) (one_le_two (α := ℝ)); linarith
    have h2 : (1 + x) ^ (k + 1) - 1 = (1 + x) * ((1 + x) ^ k - 1) + x := by ring
    have h3 : (1 + x) * ((1 + x) ^ k - 1) ≤ 2 * (x * (2 ^ k - 1)) := by
      calc (1 + x) * ((1 + x) ^ k - 1) ≤ (1 + x) * (x * (2 ^ k - 1)) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ 2 * (x * (2 ^ k - 1)) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hx h1)
    rw [h2, pow_succ]
    linarith

private theorem norm_pulse_sub_one_mul_le (hF : 𝓕.IsGood) {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (h1 : κ + a ≤ 1) (J : Finset ι) (A : ROp V) :
    ‖(𝓕.pulse κ a J - 1) * A‖ ≤ (κ + a) * (2 ^ J.card - 1) * ‖A‖ := by
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (norm_pulse_sub_one_le hF hκ ha J).trans ?_
  rw [add_assoc]
  exact one_add_pow_sub_one_le (add_nonneg hκ ha) h1 _

private theorem mem_coresIn_self {r : ι} {S : Finset V} (h : 𝓕.core r ⊆ S) : r ∈ 𝓕.coresIn S :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩

/-- Summation over the number of cores. -/
private theorem sum_clusters_le (r : ι) (g : Finset V → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k, 1 ≤ k → ∑ S ∈ univ.filter (fun S => 𝓕.core r ⊆ S ∧ (𝓕.coresIn S).card = k), g S ≤ c * (1 / 4) ^ (k - 1)) :
    ∑ S ∈ univ.filter (fun S => 𝓕.core r ⊆ S), g S ≤ 4 / 3 * c := by
  classical
  have hmaps : ∀ S ∈ univ.filter (fun S => 𝓕.core r ⊆ S), (𝓕.coresIn S).card ∈ Finset.Ico 1 (Fintype.card ι + 1) := by
    intro S hS
    have h1 := Finset.card_pos.mpr ⟨r, mem_coresIn_self (Finset.mem_filter.mp hS).2⟩
    exact Finset.mem_Ico.mpr ⟨h1, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have h2 : ∀ k ∈ Finset.Ico 1 (Fintype.card ι + 1),
      ∑ S ∈ (univ.filter (fun S => 𝓕.core r ⊆ S)).filter (fun S => (𝓕.coresIn S).card = k), g S ≤ c * (1 / 4) ^ (k - 1) := by
    intro k hk
    rw [Finset.filter_filter]
    exact h k (Finset.mem_Ico.mp hk).1
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
  have h3 : ∑ j ∈ range (Fintype.card ι + 1 - 1), ((1 : ℝ) / 4) ^ (1 + j - 1) ≤ 4 / 3 := by
    simp only [Nat.add_sub_cancel_left]
    have h4 := (hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)).summable.sum_le_tsum (range (Fintype.card ι + 1 - 1))
      fun _ _ => by positivity
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h4
    exact h4.trans (by norm_num)
  calc c * _ ≤ c * (4 / 3) := mul_le_mul_of_nonneg_left h3 hc
    _ = _ := mul_comm _ _

/-- The size of the weight `b`. -/
private theorem weight_bounds {d R : ℕ} (hd : 1 ≤ d) (hR : 1 ≤ R) {s b : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 2)
    (hb : b = s ^ d / ∏ j ∈ range d, ((R : ℝ) + j)) : 0 < b ∧ b ≤ 1 / 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 : (1 : ℝ) ≤ ∏ j ∈ range d, ((R : ℝ) + j) := by
    refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun x y hx hy => one_le_mul_of_one_le_of_one_le hx hy) le_rfl fun j _ => ?_
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have h2 : s ^ d ≤ 1 / 2 := by
    calc s ^ d ≤ s ^ 1 := pow_le_pow_of_le_one hs.le (by linarith) hd
      _ ≤ 1 / 2 := by rw [pow_one]; exact hs1
  rw [hb]
  refine ⟨by positivity, (div_le_self (by positivity) h1).trans h2⟩

/-- **The norm bound of Theorem 4.2.** `t = 1/256`, cores of `m + 1 ≥ 2` sites with distances greater than `8 m`, `a = b/8`. The error of a cluster with `k` cores and `s ≥ R`
events costs `(1 + 2a)^k - 1 ≤ 2 a 2^s`. For `k ≥ 2` there are at least `4 m k` events, so `16^(k m) ≤ 16^m 2^s`, and the sum over `k` is at most twice the largest term. -/
theorem norm_pulse_connected (hF : 𝓕.IsGood) {m : ℕ} (hm : 1 ≤ m) (hG : 𝓕.IsLattice m) (dist : V → V → ℕ) (h0 : ∀ u, dist u u = 0)
    (hsymm : ∀ u v, dist u v = dist v u) (htri : ∀ u v w, dist u w ≤ dist u v + dist v w) (hbond : ∀ e, dist (𝓕.fst e) (𝓕.snd e) ≤ 1)
    (hcores : ∀ i j, i ≠ j → ∀ u ∈ 𝓕.core i, ∀ v ∈ 𝓕.core j, 8 * m < dist u v) {d R : ℕ} (hd : 1 ≤ d) (hR : 1 ≤ R) (hp : 𝓕.HasPaths d) {b lam : ℝ}
    (hb : b = (1 / 512) ^ d / ∏ j ∈ range d, ((R : ℝ) + j)) (hlam : ∀ v : Conf V → ℝ, v ⬝ᵥ 𝓕.gen univ *ᵥ v ≤ lam * (v ⬝ᵥ v)) :
    ‖𝓕.pulse (b / 8 * b / 2) (-(b / 8)) univ * NormedSpace.exp ((1 / 256 : ℝ) • 𝓕.gen univ)‖ ≤
      (1 + b / 8 * (16 / 3 * 16 ^ m * (1 / 4) ^ R)) ^ Fintype.card ι * Real.exp (1 / 256 * lam) := by
  classical
  obtain ⟨hb0, hb1⟩ := weight_bounds hd hR (by norm_num) (by norm_num) hb
  set a := b / 8 with ha
  set κ := a * b / 2 with hκ
  have ha0 : 0 < a := by positivity
  have hκ0 : 0 ≤ κ := by positivity
  have hx : κ + a ≤ 2 * a := by rw [hκ]; nlinarith
  have hx1 : κ + a ≤ 1 := by linarith
  set q : ℝ := 16 ^ m * (1 / 4) ^ R with hq
  have hq0 : 0 < q := by positivity
  refine norm_pulse_mul_exp_le hF (by norm_num) (by positivity) (fun r S => (𝓕.pulse κ a (𝓕.coresIn S) - 1) * 𝓕.clusterLong (1 / 256) R r S) ?_ ?_ ?_ ?_ ?_
  · intro r S
    exact mul_nonneg_entries (one_le_pulse hF hκ0 ha0.le _) (clusterLong_nonneg hF (by norm_num) R r S)
  · intro r S _
    refine IsLocal.mul ?_ (clusterLong_isLocal hF _ R r S)
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (1 : ROp V)]
    exact (pulse_isLocal hF κ a (J := 𝓕.coresIn S) fun i hi => (Finset.mem_filter.mp hi).2).add ((IsLocal.one S).smul _)
  · intro r S _ hS _ x y
    exact abs_pulse_mul_cluster_le hF (by norm_num) (by norm_num) hd hR hp r hS (by rw [hb]; norm_num) x y
  · intro r
    have hfin := sum_clusters_le (𝓕 := 𝓕) r (fun S => ‖(𝓕.pulse κ a (𝓕.coresIn S) - 1) * 𝓕.clusterLong (1 / 256) R r S‖) (c := 32 / 15 * a * q) (by positivity) ?_
    · refine hfin.trans ?_
      have : (0 : ℝ) ≤ a * q := by positivity
      rw [hq] at this ⊢
      nlinarith
    intro k hk
    -- the clusters with `k` cores
    have hw : ∀ S ∈ univ.filter (fun S => 𝓕.core r ⊆ S ∧ (𝓕.coresIn S).card = k),
        ‖(𝓕.pulse κ a (𝓕.coresIn S) - 1) * 𝓕.clusterLong (1 / 256) R r S‖ ≤
          (κ + a) * (2 ^ k - 1) * ‖𝓕.clusterLong (1 / 256) (if 2 ≤ k then max R (k * (4 * m)) else R) r S‖ := by
      intro S hS
      have hSk := (Finset.mem_filter.mp hS).2.2
      have h1 : 𝓕.clusterLong (1 / 256) R r S = 𝓕.clusterLong (1 / 256) (if 2 ≤ k then max R (k * (4 * m)) else R) r S := by
        split_ifs with h2
        · rcases le_total (k * (4 * m)) R with h3 | h3
          · rw [max_eq_left h3]
          · rw [max_eq_right h3]
            refine clusterLong_eq_of_zero _ r (fun M hM => ?_) h3
            exact clusterCoeff_eq_zero_of_lt hF dist h0 hsymm htri hbond (D := 4 * m)
              (fun i j hij u hu v hv => by have := hcores i j hij u hu v hv; omega) r (by rw [hSk]; exact h2) (by rw [hSk]; exact hM)
        · rfl
      rw [← h1, ← hSk]
      exact norm_pulse_sub_one_mul_le hF hκ0 ha0.le hx1 _ _
    refine (Finset.sum_le_sum hw).trans ?_
    rw [← Finset.mul_sum]
    have h2k : (0 : ℝ) ≤ 2 ^ k - 1 := by have := one_le_pow₀ (n := k) (one_le_two (α := ℝ)); linarith
    refine (mul_le_mul_of_nonneg_left (sum_norm_clusterLong_le hF hG r _ k (by norm_num) (by norm_num)) (mul_nonneg (by positivity) h2k)).trans ?_
    have h16 : (16 : ℝ) * (1 / 256) = 1 / 16 := by norm_num
    rw [h16]
    have h15 : (1 : ℝ) - 1 / 16 = 15 / 16 := by norm_num
    rw [h15]
    by_cases h2 : 2 ≤ k
    · rw [if_pos h2]
      set R' := max R (k * (4 * m)) with hR'
      have e1 : (16 : ℝ) ^ (k * m) ≤ 2 ^ R' := by
        have : (16 : ℝ) ^ (k * m) = 2 ^ (k * (4 * m)) := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]; congr 1; ring
        rw [this]
        exact pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
      have e2 : (16 : ℝ) ^ (k * m) * (1 / 16) ^ R' ≤ (1 / 4) ^ R * (1 / 16) ^ k := by
        calc (16 : ℝ) ^ (k * m) * (1 / 16) ^ R' ≤ 2 ^ R' * (1 / 16) ^ R' := mul_le_mul_of_nonneg_right e1 (by positivity)
          _ = (1 / 4) ^ R' * (1 / 2) ^ R' := by rw [← mul_pow, ← mul_pow]; norm_num
          _ ≤ (1 / 4) ^ R * (1 / 2) ^ (4 * k) := by
            refine mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _))
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_) (by positivity) (by positivity)
            refine le_trans ?_ (le_max_right _ _)
            calc 4 * k = k * (4 * 1) := by ring
              _ ≤ k * (4 * m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)
          _ = _ := by rw [pow_mul]; norm_num
      have e3 : (2 : ℝ) ^ k * (1 / 16) ^ k ≤ (1 / 4) ^ (k - 1) := by
        rw [← mul_pow]
        calc ((2 : ℝ) * (1 / 16)) ^ k ≤ (1 / 4) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
          _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le k 1)
      have e4 : (1 : ℝ) ≤ 16 ^ m := one_le_pow₀ (by norm_num)
      calc (κ + a) * (2 ^ k - 1) * ((16 : ℝ) ^ (k * m) * (1 / 16) ^ R' / (15 / 16)) ≤
            (2 * a) * 2 ^ k * ((1 / 4) ^ R * (1 / 16) ^ k / (15 / 16)) := by
              refine mul_le_mul (mul_le_mul hx (by linarith) h2k (by positivity)) (div_le_div_of_nonneg_right e2 (by norm_num)) (by positivity) (by positivity)
        _ = 32 / 15 * a * (1 / 4) ^ R * (2 ^ k * (1 / 16) ^ k) := by ring
        _ ≤ 32 / 15 * a * (1 / 4) ^ R * (1 / 4) ^ (k - 1) := mul_le_mul_of_nonneg_left e3 (by positivity)
        _ ≤ 32 / 15 * a * q * (1 / 4) ^ (k - 1) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
              rw [hq]
              exact le_mul_of_one_le_left (by positivity) e4
    · have hk1 : k = 1 := by omega
      rw [if_neg h2, hk1]
      have e5 : ((1 : ℝ) / 16) ^ R ≤ (1 / 4) ^ R := pow_le_pow_left₀ (by norm_num) (by norm_num) R
      calc (κ + a) * (2 ^ 1 - 1) * ((16 : ℝ) ^ (1 * m) * (1 / 16) ^ R / (15 / 16)) ≤ (2 * a) * 1 * ((16 : ℝ) ^ (1 * m) * (1 / 4) ^ R / (15 / 16)) := by
              refine mul_le_mul (mul_le_mul hx (by norm_num) (by norm_num) (by positivity))
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e5 (by positivity)) (by norm_num)) (by positivity) (by positivity)
        _ = 32 / 15 * a * q * (1 / 4) ^ (1 - 1) := by rw [hq, one_mul]; ring
  · exact fun U => norm_exp_gen_inside_le hF (by norm_num) hlam U

/-- **The norm bound of Lemma 4.3.** `t = 1/64`, distances greater than `2 R` with `R ≥ 2 (m + 1)`. Clusters with several cores have at least `k R` events and count as errors as
a whole. With `q = 16^m 4^(-R) ≤ 1/16` the errors add up to at most `2 a (4/3) (q + ∑_(k ≥ 2) k (1 + 2a)^(k-1) q^k) ≤ 4 a q`. -/
theorem norm_pulse_separated (hF : 𝓕.IsGood) {m : ℕ} (hG : 𝓕.IsLattice m) (dist : V → V → ℕ) (h0 : ∀ u, dist u u = 0)
    (hsymm : ∀ u v, dist u v = dist v u) (htri : ∀ u v w, dist u w ≤ dist u v + dist v w) (hbond : ∀ e, dist (𝓕.fst e) (𝓕.snd e) ≤ 1) {d R : ℕ}
    (hcores : ∀ i j, i ≠ j → ∀ u ∈ 𝓕.core i, ∀ v ∈ 𝓕.core j, 2 * R < dist u v) (hd : 1 ≤ d) (hR : 2 * (m + 1) ≤ R) (hp : 𝓕.HasPaths d) {b lam : ℝ}
    (hb : b = (1 / 128) ^ d / ∏ j ∈ range d, ((R : ℝ) + j)) (hlam : ∀ v : Conf V → ℝ, v ⬝ᵥ 𝓕.gen univ *ᵥ v ≤ lam * (v ⬝ᵥ v)) :
    ‖𝓕.pulse (b / 8 * b) (-(b / 8)) univ * NormedSpace.exp ((1 / 64 : ℝ) • 𝓕.gen univ)‖ ≤
      (1 + b / 8 * (4 * 16 ^ m * (1 / 4) ^ R)) ^ Fintype.card ι * Real.exp (1 / 64 * lam) := by
  classical
  obtain ⟨hb0, hb1⟩ := weight_bounds hd (show 1 ≤ R by omega) (by norm_num) (by norm_num) hb
  set a := b / 8 with ha
  set κ := a * b with hκ
  have ha0 : 0 < a := by positivity
  have hκ0 : 0 ≤ κ := by positivity
  have hx : κ + a ≤ 2 * a := by rw [hκ]; nlinarith
  have hx1 : κ + a ≤ 1 := by linarith
  set q : ℝ := 16 ^ m * (1 / 4) ^ R with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 / 16 := by
    calc q ≤ 16 ^ m * (1 / 4) ^ (2 * (m + 1)) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hR) (by positivity)
      _ = 1 / 16 := by
        rw [pow_mul, show ((1 : ℝ) / 4) ^ 2 = 1 / 16 by norm_num, pow_succ, ← mul_assoc, ← mul_pow]; norm_num
  have hlocal : ∀ (S : Finset V), IsLocal S (𝓕.pulse κ a (𝓕.coresIn S) - 1) := by
    intro S
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (1 : ROp V)]
    exact (pulse_isLocal hF κ a fun i hi => (Finset.mem_filter.mp hi).2).add ((IsLocal.one S).smul _)
  refine norm_pulse_mul_exp_le hF (by norm_num) (by positivity)
    (fun r S => (𝓕.pulse κ a (𝓕.coresIn S) - 1) * (if (𝓕.coresIn S).card = 1 then 𝓕.clusterLong (1 / 64) R r S else 𝓕.clusterExp (1 / 64) r S)) ?_ ?_ ?_ ?_ ?_
  · intro r S
    refine mul_nonneg_entries (one_le_pulse hF hκ0 ha0.le _) ?_
    split_ifs
    · exact clusterLong_nonneg hF (by norm_num) R r S
    · exact clusterExp_nonneg (by norm_num) r S
  · intro r S _
    refine IsLocal.mul (hlocal S) ?_
    split_ifs
    · exact clusterLong_isLocal hF _ R r S
    · exact clusterExp_isLocal hF _ r S
  · intro r S hr hS _ x y
    split_ifs with h1
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      have hir : i = r := by
        have := mem_coresIn_self hr
        rw [hi, Finset.mem_singleton] at this
        exact this.symm
      exact abs_pulse_mul_single_le hF (by norm_num) (by norm_num) hd (by omega) hp r hS (hir ▸ hi) (by rw [hb]; norm_num) x y
    · have h2 : 𝓕.clusterExp (1 / 64) r S + (𝓕.pulse κ a (𝓕.coresIn S) - 1) * 𝓕.clusterExp (1 / 64) r S =
          𝓕.pulse κ a (𝓕.coresIn S) * 𝓕.clusterExp (1 / 64) r S := by
        rw [Matrix.sub_mul, Matrix.one_mul]; abel
      rw [h2]
      exact abs_mul_entries_le (abs_pulse_neg_le hκ0 ha0.le _)
        (fun x y => le_of_eq (abs_of_nonneg (clusterExp_nonneg (by norm_num) r S x y))) x y
  · intro r
    have hfin := sum_clusters_le (𝓕 := 𝓕) r (fun S => ‖(𝓕.pulse κ a (𝓕.coresIn S) - 1) *
      (if (𝓕.coresIn S).card = 1 then 𝓕.clusterLong (1 / 64) R r S else 𝓕.clusterExp (1 / 64) r S)‖) (c := 8 / 3 * a * q) (by positivity) ?_
    · refine hfin.trans ?_
      have : (0 : ℝ) ≤ a * q := by positivity
      rw [hq] at this ⊢
      nlinarith
    intro k hk
    have hw : ∀ S ∈ univ.filter (fun S => 𝓕.core r ⊆ S ∧ (𝓕.coresIn S).card = k),
        ‖(𝓕.pulse κ a (𝓕.coresIn S) - 1) * (if (𝓕.coresIn S).card = 1 then 𝓕.clusterLong (1 / 64) R r S else 𝓕.clusterExp (1 / 64) r S)‖ ≤
          (κ + a) * (2 ^ k - 1) * ‖𝓕.clusterLong (1 / 64) (k * R) r S‖ := by
      intro S hS
      have hSk := (Finset.mem_filter.mp hS).2.2
      have h1 : (if (𝓕.coresIn S).card = 1 then 𝓕.clusterLong (1 / 64) R r S else 𝓕.clusterExp (1 / 64) r S) = 𝓕.clusterLong (1 / 64) (k * R) r S := by
        rw [hSk]
        split_ifs with h2
        · rw [h2, one_mul]
        · rw [← clusterLong_zero]
          refine clusterLong_eq_of_zero _ r (fun M hM => ?_) (Nat.zero_le _)
          exact clusterCoeff_eq_zero_of_lt hF dist h0 hsymm htri hbond hcores r (by rw [hSk]; omega) (by rw [hSk]; exact hM)
      rw [h1, ← hSk]
      exact norm_pulse_sub_one_mul_le hF hκ0 ha0.le hx1 _ _
    refine (Finset.sum_le_sum hw).trans ?_
    rw [← Finset.mul_sum]
    have h2k : (0 : ℝ) ≤ 2 ^ k - 1 := by have := one_le_pow₀ (n := k) (one_le_two (α := ℝ)); linarith
    refine (mul_le_mul_of_nonneg_left (sum_norm_clusterLong_le hF hG r _ k (by norm_num) (by norm_num)) (mul_nonneg (by positivity) h2k)).trans ?_
    have h16 : (16 : ℝ) * (1 / 64) = 1 / 4 := by norm_num
    rw [h16]
    have h15 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rw [h15]
    have hqk : (16 : ℝ) ^ (k * m) * (1 / 4) ^ (k * R) = q ^ k := by
      rw [hq, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m k, Nat.mul_comm R k]
    rw [hqk]
    have e1 : (2 ^ k - 1) * q ^ k ≤ q * (1 / 4) ^ (k - 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · norm_num
      · have e2 : (2 : ℝ) ^ (j + 1) * q ^ (j + 1) = 2 * q * (2 * q) ^ j := by rw [← mul_pow, pow_succ]; ring
        have e3 : (2 * q) ^ j ≤ (1 / 8) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
        have e4 : (2 : ℝ) * (1 / 8) ^ j ≤ (1 / 4) ^ j := by
          have e5 : ((1 : ℝ) / 4) ^ j = 2 ^ j * (1 / 8) ^ j := by rw [← mul_pow]; norm_num
          rw [e5]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
        calc ((2 : ℝ) ^ (j + 1) - 1) * q ^ (j + 1) ≤ 2 ^ (j + 1) * q ^ (j + 1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = q * (2 * (2 * q) ^ j) := by rw [e2]; ring
          _ ≤ q * (2 * (1 / 8) ^ j) := mul_le_mul_of_nonneg_left (by linarith) hq0.le
          _ ≤ _ := mul_le_mul_of_nonneg_left e4 hq0.le
    have e6 : (0 : ℝ) ≤ (2 ^ k - 1) * q ^ k := mul_nonneg h2k (by positivity)
    calc (κ + a) * (2 ^ k - 1) * (q ^ k / (3 / 4)) = 4 / 3 * (κ + a) * ((2 ^ k - 1) * q ^ k) := by ring
      _ ≤ 4 / 3 * (2 * a) * (q * (1 / 4) ^ (k - 1)) := mul_le_mul (by linarith) e1 e6 (by positivity)
      _ = _ := by ring
  · exact fun U => norm_exp_gen_inside_le hF (by norm_num) hlam U

end Frame

end J1J2NeelLRO
