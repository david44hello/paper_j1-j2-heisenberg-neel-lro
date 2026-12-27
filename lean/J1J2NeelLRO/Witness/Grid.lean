-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Defs

/-!
# The grid, the profile and the prices of the outer table
-/

public section

open Matrix Finset

namespace J1J2NeelLRO

private lemma pow_le_one_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) : u ^ m ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    simpa using mul_le_mul ih hu.2 hu.1 zero_le_one

private lemma cubicBernstein_nonneg (a : Fin 4) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ cubicBernstein a u := by
  unfold cubicBernstein
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu.1 _))
    (pow_nonneg (sub_nonneg.mpr hu.2) _)

private lemma cubicBernstein_le_three (a : Fin 4) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    cubicBernstein a u ≤ 3 := by
  unfold cubicBernstein
  have hchN : Nat.choose 3 (a : ℕ) ≤ 3 := by
    fin_cases a <;> decide
  have hch : (Nat.choose 3 (a : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hchN
  have h1 : u ^ (a : ℕ) ≤ 1 := pow_le_one_of_mem_Icc hu _
  have h2 : (1 - u) ^ (3 - (a : ℕ)) ≤ 1 :=
    pow_le_one_of_mem_Icc ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩ _
  have h1' : 0 ≤ u ^ (a : ℕ) := pow_nonneg hu.1 _
  have h2' : 0 ≤ (1 - u) ^ (3 - (a : ℕ)) := pow_nonneg (sub_nonneg.mpr hu.2) _
  calc (Nat.choose 3 (a : ℕ) : ℝ) * u ^ (a : ℕ) * (1 - u) ^ (3 - (a : ℕ))
      ≤ 3 * 1 * 1 := mul_le_mul (mul_le_mul hch h1 h1' (by norm_num)) h2 h2' (by norm_num)
    _ = 3 := by norm_num

private lemma continuous_cubicBernstein (a : Fin 4) : Continuous (cubicBernstein a) := by
  unfold cubicBernstein
  exact (continuous_const.mul (continuous_id.pow _)).mul ((continuous_const.sub continuous_id).pow _)

private lemma continuous_hat {K : ℕ} (τ : Fin K → ℝ) (j : Fin K) : Continuous (hat τ j) := by
  have hL : Continuous (fun θ =>
      if h : 0 < j.val then (θ - τ ⟨j.val - 1, by omega⟩) / (τ j - τ ⟨j.val - 1, by omega⟩) else 1) := by
    by_cases h : 0 < j.val
    · simp only [dif_pos h]
      exact (continuous_id.sub continuous_const).div_const _
    · simp only [dif_neg h]
      exact continuous_const
  have hR : Continuous (fun θ =>
      if h : j.val + 1 < K then (τ ⟨j.val + 1, h⟩ - θ) / (τ ⟨j.val + 1, h⟩ - τ j) else 1) := by
    by_cases h : j.val + 1 < K
    · simp only [dif_pos h]
      exact (continuous_const.sub continuous_id).div_const _
    · simp only [dif_neg h]
      exact continuous_const
  exact continuous_const.max (hL.min hR)

private lemma affine_chord {a b x α β : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ∀ y ∈ Set.Icc a b, f y = α * y + β) (hx : x ∈ Set.Icc a b) :
    (b - x) / (b - a) * f a + (x - a) / (b - a) * f b = f x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  rw [hf a ⟨le_rfl, le_of_lt hab⟩, hf b ⟨le_of_lt hab, le_rfl⟩, hf x hx]
  apply mul_right_cancel₀ hba
  calc ((b - x) / (b - a) * (α * a + β) + (x - a) / (b - a) * (α * b + β)) * (b - a)
      = ((b - x) / (b - a) * (b - a)) * (α * a + β) +
          ((x - a) / (b - a) * (b - a)) * (α * b + β) := by ring
    _ = (b - x) * (α * a + β) + (x - a) * (α * b + β) := by
          rw [div_mul_cancel₀ _ hba, div_mul_cancel₀ _ hba]
    _ = (α * x + β) * (b - a) := by ring

private lemma hat_chord {K : ℕ} {τ : Fin K → ℝ} (hτ : StrictMono τ) {a b : ℝ} (hab : a < b)
    (hno : ∀ k : Fin K, τ k ≤ a ∨ b ≤ τ k) (j : Fin K) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    (b - x) / (b - a) * hat τ j a + (x - a) / (b - a) * hat τ j b = hat τ j x := by
  rcases hno j with hja | hbj
  · have hL : ∀ y ∈ Set.Icc a b,
        1 ≤ (if h : 0 < j.val then (y - τ ⟨j.val - 1, by omega⟩) / (τ j - τ ⟨j.val - 1, by omega⟩) else 1) := by
      intro y hy
      by_cases hj : 0 < j.val
      · simp only [dif_pos hj]
        have hd : 0 < τ j - τ ⟨j.val - 1, by omega⟩ :=
          sub_pos.mpr (hτ (Nat.sub_lt hj zero_lt_one))
        rw [← div_self (ne_of_gt hd)]
        exact div_le_div_of_nonneg_right (by linarith [hy.1]) (le_of_lt hd)
      · simp only [dif_neg hj]; exact le_rfl
    by_cases hj : j.val + 1 < K
    · have hd : 0 < τ ⟨j.val + 1, hj⟩ - τ j :=
        sub_pos.mpr (hτ (show j < ⟨j.val + 1, hj⟩ from Nat.lt_succ_self j.val))
      have hR_le : ∀ y ∈ Set.Icc a b, (τ ⟨j.val + 1, hj⟩ - y) / (τ ⟨j.val + 1, hj⟩ - τ j) ≤ 1 := by
        intro y hy
        rw [← div_self (ne_of_gt hd)]
        exact div_le_div_of_nonneg_right (by linarith [hy.1]) (le_of_lt hd)
      rcases hno ⟨j.val + 1, hj⟩ with hj'a | hbj'
      · refine affine_chord (α := 0) (β := 0) hab (fun y hy => ?_) hx
        simp only [hat, dif_pos hj, zero_mul, zero_add]
        rw [min_eq_right (le_trans (hR_le y hy) (hL y hy))]
        have hle0 : (τ ⟨j.val + 1, hj⟩ - y) / (τ ⟨j.val + 1, hj⟩ - τ j) ≤ 0 := by
          have := div_le_div_of_nonneg_right (c := τ ⟨j.val + 1, hj⟩ - τ j)
            (show τ ⟨j.val + 1, hj⟩ - y ≤ 0 by linarith [hy.1]) (le_of_lt hd)
          simpa using this
        exact max_eq_left hle0
      · refine affine_chord (α := -1 / (τ ⟨j.val + 1, hj⟩ - τ j))
          (β := τ ⟨j.val + 1, hj⟩ / (τ ⟨j.val + 1, hj⟩ - τ j)) hab (fun y hy => ?_) hx
        simp only [hat, dif_pos hj]
        rw [min_eq_right (le_trans (hR_le y hy) (hL y hy)),
          max_eq_right (div_nonneg (by linarith [hy.2]) (le_of_lt hd))]
        ring
    · refine affine_chord (α := 0) (β := 1) hab (fun y hy => ?_) hx
      simp only [hat, dif_neg hj, zero_mul, zero_add]
      rw [min_eq_right (hL y hy)]
      norm_num
  · have hR : ∀ y ∈ Set.Icc a b,
        1 ≤ (if h : j.val + 1 < K then (τ ⟨j.val + 1, h⟩ - y) / (τ ⟨j.val + 1, h⟩ - τ j) else 1) := by
      intro y hy
      by_cases hj : j.val + 1 < K
      · simp only [dif_pos hj]
        have hd : 0 < τ ⟨j.val + 1, hj⟩ - τ j :=
          sub_pos.mpr (hτ (show j < ⟨j.val + 1, hj⟩ from Nat.lt_succ_self j.val))
        rw [← div_self (ne_of_gt hd)]
        exact div_le_div_of_nonneg_right (by linarith [hy.2]) (le_of_lt hd)
      · simp only [dif_neg hj]; exact le_rfl
    by_cases hj : 0 < j.val
    · have hd : 0 < τ j - τ ⟨j.val - 1, by omega⟩ :=
        sub_pos.mpr (hτ (Nat.sub_lt hj zero_lt_one))
      have hL_le : ∀ y ∈ Set.Icc a b, (y - τ ⟨j.val - 1, by omega⟩) / (τ j - τ ⟨j.val - 1, by omega⟩) ≤ 1 := by
        intro y hy
        rw [← div_self (ne_of_gt hd)]
        exact div_le_div_of_nonneg_right (by linarith [hy.2]) (le_of_lt hd)
      rcases hno ⟨j.val - 1, by omega⟩ with hj'a | hbj'
      · refine affine_chord (α := 1 / (τ j - τ ⟨j.val - 1, by omega⟩))
          (β := -τ ⟨j.val - 1, by omega⟩ / (τ j - τ ⟨j.val - 1, by omega⟩)) hab (fun y hy => ?_) hx
        simp only [hat, dif_pos hj]
        rw [min_eq_left (le_trans (hL_le y hy) (hR y hy)),
          max_eq_right (div_nonneg (by linarith [hy.1]) (le_of_lt hd))]
        ring
      · refine affine_chord (α := 0) (β := 0) hab (fun y hy => ?_) hx
        simp only [hat, dif_pos hj, zero_mul, zero_add]
        rw [min_eq_left (le_trans (hL_le y hy) (hR y hy))]
        have hle0 : (y - τ ⟨j.val - 1, by omega⟩) / (τ j - τ ⟨j.val - 1, by omega⟩) ≤ 0 := by
          have := div_le_div_of_nonneg_right (c := τ j - τ ⟨j.val - 1, by omega⟩)
            (show y - τ ⟨j.val - 1, by omega⟩ ≤ 0 by linarith [hy.2]) (le_of_lt hd)
          simpa using this
        exact max_eq_left hle0
    · refine affine_chord (α := 0) (β := 1) hab (fun y hy => ?_) hx
      simp only [hat, dif_neg hj, zero_mul, zero_add]
      rw [min_eq_left (hR y hy)]
      norm_num

private lemma volume_fst_eq_zero (c : ℝ) :
    MeasureTheory.volume {k : ℝ × ℝ | k.1 = c} = 0 := by
  have h : {k : ℝ × ℝ | k.1 = c} = ({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
    ext k; simp
  rw [h]
  change (MeasureTheory.volume.prod MeasureTheory.volume) (({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0
  rw [MeasureTheory.Measure.prod_prod, MeasureTheory.measure_singleton, zero_mul]

private lemma volume_snd_eq_zero (c : ℝ) :
    MeasureTheory.volume {k : ℝ × ℝ | k.2 = c} = 0 := by
  have h : {k : ℝ × ℝ | k.2 = c} = (Set.univ : Set ℝ) ×ˢ ({c} : Set ℝ) := by
    ext k; simp
  rw [h]
  change (MeasureTheory.volume.prod MeasureTheory.volume) ((Set.univ : Set ℝ) ×ˢ ({c} : Set ℝ)) = 0
  rw [MeasureTheory.Measure.prod_prod, MeasureTheory.measure_singleton, mul_zero]

private lemma volume_abs_fst_eq_zero (c : ℝ) :
    MeasureTheory.volume {k : ℝ × ℝ | |k.1| = c} = 0 := by
  refine MeasureTheory.measure_mono_null (t := {k : ℝ × ℝ | k.1 = c} ∪ {k : ℝ × ℝ | k.1 = -c}) ?_ ?_
  · intro k hk
    simp only [Set.mem_setOf_eq, Set.mem_union] at hk ⊢
    rcases le_total 0 k.1 with h1 | h1
    · left; rwa [abs_of_nonneg h1] at hk
    · right; rw [abs_of_nonpos h1] at hk; linarith
  · exact MeasureTheory.measure_union_null (volume_fst_eq_zero c) (volume_fst_eq_zero (-c))

private lemma volume_abs_snd_eq_zero (c : ℝ) :
    MeasureTheory.volume {k : ℝ × ℝ | |k.2| = c} = 0 := by
  refine MeasureTheory.measure_mono_null (t := {k : ℝ × ℝ | k.2 = c} ∪ {k : ℝ × ℝ | k.2 = -c}) ?_ ?_
  · intro k hk
    simp only [Set.mem_setOf_eq, Set.mem_union] at hk ⊢
    rcases le_total 0 k.2 with h1 | h1
    · left; rwa [abs_of_nonneg h1] at hk
    · right; rw [abs_of_nonpos h1] at hk; linarith
  · exact MeasureTheory.measure_union_null (volume_snd_eq_zero c) (volume_snd_eq_zero (-c))

namespace OuterTable
variable {K r M : ℕ} {T : OuterTable K r M} {h B : ℝ} {j₀ : Fin K}

private lemma IsValid.M_pos (hT : T.IsValid h B j₀) : 0 < M := by
  by_contra hM
  have hM0 : M = 0 := by omega
  have h0 : T.grid 0 = 0 := hT.grid.1
  have h1 : T.grid M = 1 := hT.grid.2.1
  have h01 : T.grid 0 = T.grid M := congr_arg T.grid hM0.symm
  linarith

private lemma IsValid.j₀_val (hT : T.IsValid h B j₀) : j₀.val = 0 := by
  have hK : 0 < K := by have := j₀.isLt; omega
  have hle : j₀ ≤ ⟨0, hK⟩ := hT.knots.2.1 ⟨0, hK⟩
  exact Nat.eq_zero_of_le_zero hle

theorem IsValid.grid_strictMonoOn (hT : T.IsValid h B j₀) : StrictMonoOn T.grid (Set.Iic M) := by
  intro a ha b hb hab
  have hbM : b ≤ M := hb
  have hstep : ∀ k, a < k → k ≤ M → T.grid a < T.grid k := by
    intro k hak hkM
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : a = k
      · rw [h]
        exact hT.grid.2.2.1 k (by omega)
      · exact lt_trans (ih (by omega) (by omega)) (hT.grid.2.2.1 k (by omega))
  exact hstep b hab hbM

private lemma IsValid.grid_le_of_le (hT : T.IsValid h B j₀) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ M) :
    T.grid a ≤ T.grid b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (hT.grid_strictMonoOn (by change a ≤ M; omega) hb hlt)

theorem IsValid.len_pos (hT : T.IsValid h B j₀) {i : ℕ} (hi : i < M) : 0 < T.len i := by
  unfold len
  exact sub_pos.mpr (hT.grid.2.2.1 i hi)

private lemma IsValid.cell_filter (hT : T.IsValid h B j₀) (x : ℝ) :
    (Ico 1 M).filter (fun i => T.grid i ≤ x) = Ico 1 (T.cell x + 1) := by
  set S := (Ico 1 M).filter (fun i => T.grid i ≤ x)
  have hsub : Ico 1 (S.card + 1) ⊆ S := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    by_contra hkS
    have hSk : S ⊆ Ico 1 k := by
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hj
      simp only [Finset.mem_Ico]
      refine ⟨hj.1.1, ?_⟩
      by_contra hkj
      have hkle : k ≤ j := by omega
      have hkM : k < M := lt_of_le_of_lt hkle hj.1.2
      have hgk : T.grid k ≤ x := le_trans (hT.grid_le_of_le hkle (le_of_lt hj.1.2)) hj.2
      exact hkS (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk.1, hkM⟩, hgk⟩)
    have hcard : S.card ≤ k - 1 := by
      have h1 : S.card ≤ (Ico 1 k).card := Finset.card_le_card hSk
      simpa using h1
    omega
  exact (Finset.eq_of_subset_of_card_le hsub (by simp)).symm

/-- The number of the interval of a point of `[0, 1]`. -/
theorem IsValid.cell_spec (hT : T.IsValid h B j₀) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    T.cell x < M ∧ T.grid (T.cell x) ≤ x ∧ x ≤ T.grid (T.cell x + 1) := by
  have hM : 0 < M := hT.M_pos
  have hcM : T.cell x < M := by
    have h1 : T.cell x ≤ (Ico 1 M).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (Ico 1 M).card = M - 1 := by simp
    omega
  have hS := hT.cell_filter x
  refine ⟨hcM, ?_, ?_⟩
  · by_cases hc0 : T.cell x = 0
    · rw [hc0, hT.grid.1]; exact hx.1
    · have hmem : T.cell x ∈ Ico 1 (T.cell x + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [← hS, Finset.mem_filter] at hmem
      exact hmem.2
  · by_cases hc1 : T.cell x + 1 = M
    · rw [hc1, hT.grid.2.1]; exact hx.2
    · have hlt : T.cell x + 1 < M := by omega
      have hnot : T.cell x + 1 ∉ Ico 1 (T.cell x + 1) := by simp
      rw [← hS, Finset.mem_filter] at hnot
      have hmem : T.cell x + 1 ∈ Ico 1 M := Finset.mem_Ico.mpr ⟨by omega, hlt⟩
      have hgt : ¬ T.grid (T.cell x + 1) ≤ x := fun hle => hnot ⟨hmem, hle⟩
      exact le_of_lt (lt_of_not_ge hgt)

theorem IsValid.cell_eq (hT : T.IsValid h B j₀) {i : ℕ} (hi : i < M) {x : ℝ} (hx : T.grid i ≤ x) (hx' : x < T.grid (i + 1)) :
    T.cell x = i := by
  have hS : (Ico 1 M).filter (fun j => T.grid j ≤ x) = Ico 1 (i + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hj1, hjM⟩, hgj⟩
      refine ⟨hj1, ?_⟩
      by_contra hji
      have hle : i + 1 ≤ j := by omega
      have := hT.grid_le_of_le hle (le_of_lt hjM)
      linarith
    · rintro ⟨hj1, hji⟩
      refine ⟨⟨hj1, by omega⟩, le_trans (hT.grid_le_of_le (by omega) (le_of_lt hi)) hx⟩
  unfold cell
  rw [hS]
  simp

/-- A point above `h` lies in an interval that starts at `h` or later, because `h` is a point of the grid. -/
theorem IsValid.le_grid_cell (hT : T.IsValid h B j₀) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hh : h ≤ x) : h ≤ T.grid (T.cell x) := by
  obtain ⟨i, hiM, hgi⟩ := hT.grid.2.2.2
  obtain ⟨k, hkM, hgk⟩ := hT.knots.2.2.2 j₀
  have hi_lt : i < M := by
    by_contra hge
    have hiEq : i = M := by omega
    have hk_le : T.grid k ≤ T.grid M := hT.grid_le_of_le hkM le_rfl
    rw [hiEq] at hgi
    linarith [hT.knots.2.2.1, hgi, hgk, hk_le]
  have hcM : T.cell x < M := (hT.cell_spec hx).1
  have hic : i ≤ T.cell x := by
    by_cases hi0 : i = 0
    · omega
    · have hmem : i ∈ (Ico 1 M).filter (fun m => T.grid m ≤ x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hi_lt⟩, by rw [hgi]; exact hh⟩
      rw [hT.cell_filter x, Finset.mem_Ico] at hmem
      omega
  rw [← hgi]
  exact hT.grid_le_of_le hic (le_of_lt hcM)

/-- No knot lies inside of a grid interval, so the profile is linear there. -/
theorem IsValid.chord_eq_profile (hT : T.IsValid h B j₀) {i : ℕ} (hi : i < M) {x : ℝ} (hx : x ∈ Set.Icc (T.grid i) (T.grid (i + 1))) :
    T.chord i x = T.profile x := by
  have hab : T.grid i < T.grid (i + 1) := hT.grid.2.2.1 i hi
  have hno : ∀ k : Fin K, T.knot k ≤ T.grid i ∨ T.grid (i + 1) ≤ T.knot k := by
    intro k
    obtain ⟨m, hmM, hgm⟩ := hT.knots.2.2.2 k
    rw [← hgm]
    by_cases hmi : m ≤ i
    · exact Or.inl (hT.grid_le_of_le hmi (by omega))
    · exact Or.inr (hT.grid_le_of_le (by omega) hmM)
  unfold chord OuterTable.profile len
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hat_chord hT.knots.1 hab hno j hx]

/-- Below the first knot the profile is constant. -/
theorem IsValid.profile_eq_first (hT : T.IsValid h B j₀) {x : ℝ} (hx : x ≤ T.knot j₀) : T.profile x = T.R j₀ := by
  have hj₀0 : j₀.val = 0 := hT.j₀_val
  have h1 : hat T.knot j₀ x = 1 := by
    unfold hat
    have hnot : ¬ (0 < j₀.val) := by omega
    simp only [dif_neg hnot]
    have hR : 1 ≤ (if h : j₀.val + 1 < K then
        (T.knot ⟨j₀.val + 1, h⟩ - x) / (T.knot ⟨j₀.val + 1, h⟩ - T.knot j₀) else 1) := by
      by_cases hK : j₀.val + 1 < K
      · simp only [dif_pos hK]
        have hd : 0 < T.knot ⟨j₀.val + 1, hK⟩ - T.knot j₀ :=
          sub_pos.mpr (hT.knots.1 (show j₀ < ⟨j₀.val + 1, hK⟩ from Nat.lt_succ_self j₀.val))
        rw [← div_self (ne_of_gt hd)]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hd)
      · simp only [dif_neg hK]; exact le_rfl
    rw [min_eq_left hR]
    norm_num
  have h0 : ∀ j : Fin K, j ≠ j₀ → hat T.knot j x = 0 := by
    intro j hj
    have hjpos : 0 < j.val := by
      by_contra hle
      exact hj (Fin.ext (by omega))
    unfold hat
    simp only [dif_pos hjpos]
    have hprev_lt : (⟨j.val - 1, by omega⟩ : Fin K) < j := Nat.sub_lt hjpos zero_lt_one
    have hd : 0 < T.knot j - T.knot ⟨j.val - 1, by omega⟩ := sub_pos.mpr (hT.knots.1 hprev_lt)
    have hj₀le : T.knot j₀ ≤ T.knot ⟨j.val - 1, by omega⟩ :=
      hT.knots.1.monotone (hT.knots.2.1 ⟨j.val - 1, by omega⟩)
    have hL0 : (x - T.knot ⟨j.val - 1, by omega⟩) / (T.knot j - T.knot ⟨j.val - 1, by omega⟩) ≤ 0 := by
      have := div_le_div_of_nonneg_right (c := T.knot j - T.knot ⟨j.val - 1, by omega⟩)
        (show x - T.knot ⟨j.val - 1, by omega⟩ ≤ 0 by linarith) (le_of_lt hd)
      simpa using this
    exact max_eq_left (le_trans (min_le_left _ _) hL0)
  unfold OuterTable.profile
  rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [h0 j hj, zero_smul])
    (fun hmem => absurd (Finset.mem_univ j₀) hmem), h1, one_smul]

theorem IsValid.profile_posSemidef (hT : T.IsValid h B j₀) (x : ℝ) : (T.profile x).PosSemidef := by
  have hprof : ∀ a b, T.profile x a b = ∑ j : Fin K, hat T.knot j x * T.R j a b := by
    have hsum : ∀ (s : Finset (Fin K)) a b,
        (∑ j ∈ s, hat T.knot j x • T.R j) a b = ∑ j ∈ s, hat T.knot j x * T.R j a b := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro a b; simp only [Finset.sum_empty, Matrix.zero_apply]
      | cons j s hj ih =>
        intro a b
        rw [Finset.sum_cons, Finset.sum_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ih]
    intro a b
    exact hsum Finset.univ a b
  have hHerm : (T.profile x).IsHermitian := by
    ext a b
    rw [Matrix.conjTranspose_apply, star_trivial, hprof, hprof]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : T.R j b a = T.R j a b := by
      have h1 : (T.R j)ᴴ = T.R j := (hT.profile j).1
      have h2 := congr_fun (congr_fun h1 a) b
      simpa [Matrix.conjTranspose_apply] using h2
    rw [hj]
  refine ⟨hHerm, fun v => ?_⟩
  have hquad : (v.sum fun a xa => v.sum fun b xb => star xa * T.profile x a b * xb) =
      ∑ j : Fin K, hat T.knot j x * (v.sum fun a xa => v.sum fun b xb => star xa * T.R j a b * xb) := by
    simp only [Finsupp.sum]
    calc ∑ a ∈ v.support, ∑ b ∈ v.support, star (v a) * T.profile x a b * v b
        = ∑ a ∈ v.support, ∑ b ∈ v.support,
            ∑ j : Fin K, star (v a) * (hat T.knot j x * T.R j a b) * v b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hprof, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ a ∈ v.support, ∑ j : Fin K,
            ∑ b ∈ v.support, star (v a) * (hat T.knot j x * T.R j a b) * v b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ j : Fin K, ∑ a ∈ v.support,
            ∑ b ∈ v.support, star (v a) * (hat T.knot j x * T.R j a b) * v b :=
          Finset.sum_comm
      _ = ∑ j : Fin K, hat T.knot j x *
            ∑ a ∈ v.support, ∑ b ∈ v.support, star (v a) * T.R j a b * v b := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
  calc (0 : ℝ)
      ≤ ∑ j : Fin K, hat T.knot j x * (v.sum fun a xa => v.sum fun b xb => star xa * T.R j a b * xb) :=
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (show 0 ≤ hat T.knot j x from le_max_left 0 _) ((hT.profile j).2 v)
    _ = v.sum fun a xa => v.sum fun b xb => star xa * T.profile x a b * xb := hquad.symm

theorem continuous_profile (T : OuterTable K r M) : Continuous T.profile := by
  unfold profile
  exact continuous_finset_sum _ fun j _ => (continuous_hat T.knot j).smul continuous_const

private lemma IsValid.tile_zero_nonneg (hT : T.IsValid h B j₀) {i j : ℕ}
    (hij : i ≤ j) (hjM : j < M) (hgj : h ≤ T.grid j)
    {x y : ℝ} (hx : x ∈ Set.Icc (T.grid i) (T.grid (i + 1)))
    (hy : y ∈ Set.Icc (T.grid j) (T.grid (j + 1))) :
    0 ≤ T.tile 0 i j x y := by
  have hiM : i < M := lt_of_le_of_lt hij hjM
  have hli : 0 < T.len i := hT.len_pos hiM
  have hlj : 0 < T.len j := hT.len_pos hjM
  have hux : (x - T.grid i) / T.len i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hli), ?_⟩
    rw [div_le_one hli]
    unfold len; linarith [hx.2]
  have huy : (y - T.grid j) / T.len j ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hy.1) (le_of_lt hlj), ?_⟩
    rw [div_le_one hlj]
    unfold len; linarith [hy.2]
  unfold tile
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  exact mul_nonneg (mul_nonneg (hT.positive i j hij hjM hgj a b).1 (cubicBernstein_nonneg a hux))
    (cubicBernstein_nonneg b huy)

/-- The Bernstein polynomials are nonnegative on `[0, 1]`, so `λ_0 ≥ 0` on the outer zone. -/
theorem IsValid.priceAt_zero_nonneg (hT : T.IsValid h B j₀) (hh : 0 ≤ h) {k : ℝ × ℝ} (hk : k ∈ outerZone h) : 0 ≤ T.priceAt 0 k := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx : |k.1| / Real.pi ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (abs_nonneg _) (le_of_lt hpi), ?_⟩
    rw [div_le_one hpi]
    exact abs_le.mpr hk.1.1
  have hy : |k.2| / Real.pi ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (abs_nonneg _) (le_of_lt hpi), ?_⟩
    rw [div_le_one hpi]
    exact abs_le.mpr hk.1.2
  have hcx := hT.cell_spec hx
  have hcy := hT.cell_spec hy
  have hnot : ¬ (|k.1| ≤ Real.pi * h ∧ |k.2| ≤ Real.pi * h) := hk.2
  have hor : h ≤ |k.1| / Real.pi ∨ h ≤ |k.2| / Real.pi := by
    by_cases h1 : |k.1| ≤ Real.pi * h
    · right
      have h2 : Real.pi * h < |k.2| := lt_of_not_ge fun hle => hnot ⟨h1, hle⟩
      exact (le_div_iff₀ hpi).mpr (by linarith)
    · left
      have h2 : Real.pi * h < |k.1| := lt_of_not_ge h1
      exact (le_div_iff₀ hpi).mpr (by linarith)
  have hgor : h ≤ T.grid (T.cell (|k.1| / Real.pi)) ∨ h ≤ T.grid (T.cell (|k.2| / Real.pi)) :=
    hor.imp (hT.le_grid_cell hx) (hT.le_grid_cell hy)
  unfold priceAt
  dsimp only
  split_ifs with hij
  · have hgj : h ≤ T.grid (T.cell (|k.2| / Real.pi)) := by
      rcases hgor with hgi | hgj
      · exact le_trans hgi (hT.grid_le_of_le hij (le_of_lt hcy.1))
      · exact hgj
    exact hT.tile_zero_nonneg hij hcy.1 hgj hcx.2 hcy.2
  · have hji : T.cell (|k.2| / Real.pi) ≤ T.cell (|k.1| / Real.pi) := by omega
    have hgi : h ≤ T.grid (T.cell (|k.1| / Real.pi)) := by
      rcases hgor with hgi | hgj
      · exact hgi
      · exact le_trans hgj (hT.grid_le_of_le hji (le_of_lt hcx.1))
    exact hT.tile_zero_nonneg hji hcx.1 hgi hcy.2 hcx.2

private lemma continuous_tile_comp (T : OuterTable K r M) (n i j : ℕ)
    {α : Type*} [TopologicalSpace α] {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun k => T.tile n i j (f k) (g k)) := by
  unfold tile
  refine continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ?_
  have h1 : Continuous (fun k => cubicBernstein a ((f k - T.grid i) / T.len i)) :=
    (continuous_cubicBernstein a).comp ((hf.sub continuous_const).div_const _)
  have h2 : Continuous (fun k => cubicBernstein b ((g k - T.grid j) / T.len j)) :=
    (continuous_cubicBernstein b).comp ((hg.sub continuous_const).div_const _)
  exact (continuous_const.mul h1).mul h2

/-- **The prices are regular**: bounded, and continuous outside of the finitely many grid lines `|k_1| = π t_i`, `|k_2| = π t_i`. -/
theorem IsValid.pricesRegular (hT : T.IsValid h B j₀) : T.toData.PricesRegular h := by
  let Z : Set (ℝ × ℝ) :=
    ⋃ i : Fin (M + 1),
      ({k : ℝ × ℝ | |k.1| = Real.pi * T.grid i} ∪ {k : ℝ × ℝ | |k.2| = Real.pi * T.grid i})
  let B₀ : ℝ :=
    ∑ n ∈ ({0, 1, 3, 5} : Finset ℕ), ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      ∑ a : Fin 4, ∑ b : Fin 4, |T.price n i j a b| * 9
  refine ⟨Z, B₀, ?_, ?_, ?_⟩
  · exact isClosed_iUnion_of_finite fun i =>
      (isClosed_eq (continuous_abs.comp continuous_fst) continuous_const).union
        (isClosed_eq (continuous_abs.comp continuous_snd) continuous_const)
  · exact MeasureTheory.measure_iUnion_null fun i =>
      MeasureTheory.measure_union_null (volume_abs_fst_eq_zero _) (volume_abs_snd_eq_zero _)
  · intro n hn
    refine ⟨?_, ?_⟩
    · intro k₀ hk₀
      have hk₀_outer : k₀ ∈ outerZone h := hk₀.1
      have hk₀_notZ : k₀ ∉ Z := hk₀.2
      have hpi : 0 < Real.pi := Real.pi_pos
      have hx₀ : |k₀.1| / Real.pi ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (abs_nonneg _) (le_of_lt hpi), ?_⟩
        rw [div_le_one hpi]
        exact abs_le.mpr hk₀_outer.1.1
      have hy₀ : |k₀.2| / Real.pi ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (abs_nonneg _) (le_of_lt hpi), ?_⟩
        rw [div_le_one hpi]
        exact abs_le.mpr hk₀_outer.1.2
      have hcx := hT.cell_spec hx₀
      have hcy := hT.cell_spec hy₀
      set i := T.cell (|k₀.1| / Real.pi)
      set j := T.cell (|k₀.2| / Real.pi)
      have hne_x : ∀ m ≤ M, |k₀.1| / Real.pi ≠ T.grid m := by
        intro m hm heq
        apply hk₀_notZ
        refine Set.mem_iUnion.mpr ⟨⟨m, by omega⟩, Or.inl ?_⟩
        change |k₀.1| = Real.pi * T.grid m
        have h1 : |k₀.1| / Real.pi * Real.pi = T.grid m * Real.pi := congr_arg (· * Real.pi) heq
        rw [div_mul_cancel₀ _ (ne_of_gt hpi)] at h1
        linarith
      have hne_y : ∀ m ≤ M, |k₀.2| / Real.pi ≠ T.grid m := by
        intro m hm heq
        apply hk₀_notZ
        refine Set.mem_iUnion.mpr ⟨⟨m, by omega⟩, Or.inr ?_⟩
        change |k₀.2| = Real.pi * T.grid m
        have h1 : |k₀.2| / Real.pi * Real.pi = T.grid m * Real.pi := congr_arg (· * Real.pi) heq
        rw [div_mul_cancel₀ _ (ne_of_gt hpi)] at h1
        linarith
      have hx_lo : T.grid i < |k₀.1| / Real.pi :=
        lt_of_le_of_ne hcx.2.1 (Ne.symm (hne_x i (le_of_lt hcx.1)))
      have hx_hi : |k₀.1| / Real.pi < T.grid (i + 1) :=
        lt_of_le_of_ne hcx.2.2 (hne_x (i + 1) (Nat.succ_le_of_lt hcx.1))
      have hy_lo : T.grid j < |k₀.2| / Real.pi :=
        lt_of_le_of_ne hcy.2.1 (Ne.symm (hne_y j (le_of_lt hcy.1)))
      have hy_hi : |k₀.2| / Real.pi < T.grid (j + 1) :=
        lt_of_le_of_ne hcy.2.2 (hne_y (j + 1) (Nat.succ_le_of_lt hcy.1))
      let fx : ℝ × ℝ → ℝ := fun k => |k.1| / Real.pi
      let fy : ℝ × ℝ → ℝ := fun k => |k.2| / Real.pi
      have hfx : Continuous fx := (continuous_abs.comp continuous_fst).div_const _
      have hfy : Continuous fy := (continuous_abs.comp continuous_snd).div_const _
      let U : Set (ℝ × ℝ) :=
        {k | T.grid i < fx k} ∩ {k | fx k < T.grid (i + 1)} ∩
          ({k | T.grid j < fy k} ∩ {k | fy k < T.grid (j + 1)})
      have hU_open : IsOpen U :=
        ((isOpen_lt continuous_const hfx).inter (isOpen_lt hfx continuous_const)).inter
          ((isOpen_lt continuous_const hfy).inter (isOpen_lt hfy continuous_const))
      have hk₀U : k₀ ∈ U := ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩
      let g : ℝ × ℝ → ℝ := fun k =>
        if i ≤ j then T.tile n i j (fx k) (fy k) else T.tile n j i (fy k) (fx k)
      have hg_cont : Continuous g := by
        by_cases hij : i ≤ j
        · simp only [g, if_pos hij]
          exact continuous_tile_comp T n i j hfx hfy
        · simp only [g, if_neg hij]
          exact continuous_tile_comp T n j i hfy hfx
      have hEq : T.toData.price n =ᶠ[nhds k₀] g := by
        refine Filter.mem_of_superset (hU_open.mem_nhds hk₀U) fun k hk => ?_
        have hci : T.cell (fx k) = i := hT.cell_eq hcx.1 (le_of_lt hk.1.1) hk.1.2
        have hcj : T.cell (fy k) = j := hT.cell_eq hcy.1 (le_of_lt hk.2.1) hk.2.2
        dsimp only [fx, fy] at hci hcj
        change T.toData.price n k = g k
        simp only [toData, priceAt, g, fx, fy, hci, hcj]
      exact ((continuousAt_congr hEq).mpr hg_cont.continuousAt).continuousWithinAt
    · intro k hk
      have hpi : 0 < Real.pi := Real.pi_pos
      have hx : |k.1| / Real.pi ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (abs_nonneg _) (le_of_lt hpi), ?_⟩
        rw [div_le_one hpi]
        exact abs_le.mpr hk.1.1
      have hy : |k.2| / Real.pi ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (abs_nonneg _) (le_of_lt hpi), ?_⟩
        rw [div_le_one hpi]
        exact abs_le.mpr hk.1.2
      have hcx := hT.cell_spec hx
      have hcy := hT.cell_spec hy
      have htile_le : ∀ i' j', i' < M → j' < M →
          ∀ x' ∈ Set.Icc (T.grid i') (T.grid (i' + 1)),
          ∀ y' ∈ Set.Icc (T.grid j') (T.grid (j' + 1)),
          |T.tile n i' j' x' y'| ≤ B₀ := by
        intro i' j' hi' hj' x' hx' y' hy'
        have hli : 0 < T.len i' := hT.len_pos hi'
        have hlj : 0 < T.len j' := hT.len_pos hj'
        have hux : (x' - T.grid i') / T.len i' ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨div_nonneg (sub_nonneg.mpr hx'.1) (le_of_lt hli), ?_⟩
          rw [div_le_one hli]
          unfold len; linarith [hx'.2]
        have huy : (y' - T.grid j') / T.len j' ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨div_nonneg (sub_nonneg.mpr hy'.1) (le_of_lt hlj), ?_⟩
          rw [div_le_one hlj]
          unfold len; linarith [hy'.2]
        have h1 : |T.tile n i' j' x' y'| ≤ ∑ a : Fin 4, ∑ b : Fin 4, |T.price n i' j' a b| * 9 := by
          unfold tile
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (cubicBernstein_nonneg a hux),
            abs_of_nonneg (cubicBernstein_nonneg b huy)]
          have ha3 := cubicBernstein_le_three a hux
          have hb3 := cubicBernstein_le_three b huy
          have hb0 := cubicBernstein_nonneg b huy
          calc |T.price n i' j' a b| * cubicBernstein a ((x' - T.grid i') / T.len i') *
                cubicBernstein b ((y' - T.grid j') / T.len j')
              ≤ |T.price n i' j' a b| * 3 * 3 :=
                mul_le_mul (mul_le_mul_of_nonneg_left ha3 (abs_nonneg _)) hb3 hb0
                  (mul_nonneg (abs_nonneg _) (by norm_num))
            _ = |T.price n i' j' a b| * 9 := by ring
        have h2 : ∑ a : Fin 4, ∑ b : Fin 4, |T.price n i' j' a b| * 9 ≤
            ∑ j'' ∈ Finset.range M, ∑ a : Fin 4, ∑ b : Fin 4, |T.price n i' j'' a b| * 9 :=
          Finset.single_le_sum
            (f := fun j'' => ∑ a : Fin 4, ∑ b : Fin 4, |T.price n i' j'' a b| * 9)
            (fun j'' _ => Finset.sum_nonneg fun a _ =>
              Finset.sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (by norm_num))
            (Finset.mem_range.mpr hj')
        have h3 : ∑ j'' ∈ Finset.range M, ∑ a : Fin 4, ∑ b : Fin 4, |T.price n i' j'' a b| * 9 ≤
            ∑ i'' ∈ Finset.range M, ∑ j'' ∈ Finset.range M,
              ∑ a : Fin 4, ∑ b : Fin 4, |T.price n i'' j'' a b| * 9 :=
          Finset.single_le_sum
            (f := fun i'' => ∑ j'' ∈ Finset.range M, ∑ a : Fin 4, ∑ b : Fin 4, |T.price n i'' j'' a b| * 9)
            (fun i'' _ => Finset.sum_nonneg fun j'' _ => Finset.sum_nonneg fun a _ =>
              Finset.sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (by norm_num))
            (Finset.mem_range.mpr hi')
        have h4 : ∑ i'' ∈ Finset.range M, ∑ j'' ∈ Finset.range M,
              ∑ a : Fin 4, ∑ b : Fin 4, |T.price n i'' j'' a b| * 9 ≤ B₀ :=
          Finset.single_le_sum
            (f := fun n'' => ∑ i'' ∈ Finset.range M, ∑ j'' ∈ Finset.range M,
              ∑ a : Fin 4, ∑ b : Fin 4, |T.price n'' i'' j'' a b| * 9)
            (fun n'' _ => Finset.sum_nonneg fun i'' _ => Finset.sum_nonneg fun j'' _ =>
              Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
                mul_nonneg (abs_nonneg _) (by norm_num))
            hn
        exact le_trans h1 (le_trans h2 (le_trans h3 h4))
      show |T.priceAt n k| ≤ B₀
      unfold priceAt
      dsimp only
      split_ifs
      · exact htile_le _ _ hcx.1 hcy.1 _ hcx.2 _ hcy.2
      · exact htile_le _ _ hcy.1 hcx.1 _ hcy.2 _ hcx.2

end OuterTable

end J1J2NeelLRO
