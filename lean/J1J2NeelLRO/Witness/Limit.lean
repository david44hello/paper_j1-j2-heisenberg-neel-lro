-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import J1J2NeelLRO.Witness.Dual
public import J1J2NeelLRO.Witness.Moments
public import J1J2NeelLRO.Witness.Singlet
public import J1J2NeelLRO.Witness.Table
public import J1J2NeelLRO.Witness.Square
public import J1J2NeelLRO.Main.T2Limit

/-!
# The limit of large tori, and the numbers of Theorem 1.4
-/

public section

open Matrix Finset Filter

namespace J1J2NeelLRO

/-- The numerator `B - C - 2 g I / (1 - 2 g) - ∑ R_d g^d` of (5.4) without the energy term. -/
noncomputable def orderNumerator (g : ℝ) : ℝ :=
  0.0001242716 - 3.028 / 10 ^ 6 - 2 * g * 0.018905342 / (1 - 2 * g) -
    (2.196078 * g + 28.792174 * g ^ 2 + 5.447308 * g ^ 3 + 1.384304 * g ^ 4 + 0.134373 * g ^ 5)

/-- The outer zone is measurable. -/
private theorem measurableSet_outerZone (h : ℝ) : MeasurableSet (outerZone h) := by
  refine (isClosed_Icc.prod isClosed_Icc).measurableSet.diff ?_
  exact ((isClosed_le (continuous_abs.comp continuous_fst) continuous_const).inter
    (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)).measurableSet

/-- The outer zone has finite Lebesgue measure. -/
private theorem volume_outerZone_lt_top (h : ℝ) : MeasureTheory.volume (outerZone h) < ⊤ :=
  lt_of_le_of_lt (MeasureTheory.measure_mono Set.diff_subset)
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top

/-- The unfrustrated dispersion `E_0` is strictly positive on the outer zone for `h > 0`. -/
private theorem dispersion_zero_pos {h : ℝ} (hh : 0 < h) {k : ℝ × ℝ} (hk : k ∈ outerZone h) :
    0 < dispersion 0 k := by
  have hcos_lt : ∀ x : ℝ, x ∈ Set.Icc (-Real.pi) Real.pi → 0 < |x| → Real.cos x < 1 := by
    intro x hx hpos
    rw [← Real.cos_zero]
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hpos
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0, hx.2⟩ hpos
    · rw [abs_of_neg h0] at hpos
      rw [← Real.cos_neg]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, by linarith [hx.1]⟩ hpos
  obtain ⟨⟨hk1, hk2⟩, hnot⟩ := hk
  simp only [centralSquare, Set.mem_setOf_eq, not_and_or, not_le] at hnot
  have hph : 0 < Real.pi * h := mul_pos Real.pi_pos hh
  have hc1 : Real.cos k.1 ≤ 1 := Real.cos_le_one k.1
  have hc2 : Real.cos k.2 ≤ 1 := Real.cos_le_one k.2
  unfold dispersion
  rcases hnot with h1 | h2
  · have := hcos_lt k.1 hk1 (hph.trans h1)
    linarith
  · have := hcos_lt k.2 hk2 (hph.trans h2)
    linarith

/-- For `g ≥ 0`, the dispersion satisfies `E_g(k) ≥ (1 - 2 g) E_0(k)`. -/
private theorem dispersion_ge {g : ℝ} (hg : 0 ≤ g) (k : ℝ × ℝ) :
    (1 - 2 * g) * dispersion 0 k ≤ dispersion g k := by
  have h1 : 0 ≤ 1 - Real.cos k.1 := by linarith [Real.cos_le_one k.1]
  have h2 : 0 ≤ 1 - Real.cos k.2 := by linarith [Real.cos_le_one k.2]
  have hprod : 0 ≤ 4 * g * (1 - Real.cos k.1) * (1 - Real.cos k.2) := by positivity
  have hid : dispersion g k = (1 - 2 * g) * dispersion 0 k + 4 * g * (1 - Real.cos k.1) * (1 - Real.cos k.2) := by
    unfold dispersion
    ring
  linarith

/-- The infrared integral for `g > 0`: `E_g ≥ (1 - 2g) E_0` on the outer zone. -/
theorem OuterTable.IsValid.integral_le {K r M : ℕ} {T : OuterTable K r M} {h B : ℝ} {j₀ : Fin K} (hT : T.IsValid h B j₀) (hh : 0 < h) (hh1 : h < 1)
    {g : ℝ} (hg : 0 ≤ g) (hg' : g < 1 / 2) :
    1 / (4 * Real.pi ^ 2) * ∫ k in outerZone h, T.priceAt 0 k / (2 * dispersion g k) ≤ B / (1 - 2 * g) := by
  obtain ⟨W, V₂, V₄, V, hW, hV₂, hV₄, hV, _, hU⟩ := hT.square_bounds hh.le
  have hint_g : MeasureTheory.IntegrableOn (fun k => T.priceAt 0 k / (2 * dispersion g k)) (outerZone h) :=
    (theorem_1_2_continuum_limit_proof hg le_rfl hg' T.toData hh hh1 (hT.isCertificate hh.le)
      hT.pricesRegular hW hV₂ hV₄ hV hU).2.2.2.1
  have hint_0 : MeasureTheory.IntegrableOn (fun k => T.priceAt 0 k / (2 * dispersion 0 k)) (outerZone h) :=
    (theorem_1_2_continuum_limit_proof (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2)
      T.toData hh hh1 (hT.isCertificate hh.le) hT.pricesRegular hW hV₂ hV₄ hV hU).2.2.2.1
  have h12g : 0 < 1 - 2 * g := by linarith
  have hle : ∫ k in outerZone h, T.priceAt 0 k / (2 * dispersion g k) ≤
      ∫ k in outerZone h, (1 - 2 * g)⁻¹ * (T.priceAt 0 k / (2 * dispersion 0 k)) := by
    refine MeasureTheory.setIntegral_mono_on hint_g (MeasureTheory.Integrable.const_mul hint_0 _)
      (measurableSet_outerZone h) fun k hk => ?_
    have hE0 : 0 < dispersion 0 k := dispersion_zero_pos hh hk
    have hEg : (1 - 2 * g) * dispersion 0 k ≤ dispersion g k := dispersion_ge hg k
    have hlam : 0 ≤ T.priceAt 0 k := hT.priceAt_zero_nonneg hh.le hk
    calc T.priceAt 0 k / (2 * dispersion g k)
        ≤ T.priceAt 0 k / (2 * ((1 - 2 * g) * dispersion 0 k)) :=
          div_le_div_of_nonneg_left hlam (by positivity) (by nlinarith)
      _ = (1 - 2 * g)⁻¹ * (T.priceAt 0 k / (2 * dispersion 0 k)) := by
          have hE0' : dispersion 0 k ≠ 0 := hE0.ne'
          have h12g' : 1 - 2 * g ≠ 0 := h12g.ne'
          field_simp
  rw [MeasureTheory.integral_const_mul] at hle
  have hpi : (0 : ℝ) ≤ 1 / (4 * Real.pi ^ 2) := by positivity
  calc 1 / (4 * Real.pi ^ 2) * ∫ k in outerZone h, T.priceAt 0 k / (2 * dispersion g k)
      ≤ 1 / (4 * Real.pi ^ 2) * ((1 - 2 * g)⁻¹ * ∫ k in outerZone h, T.priceAt 0 k / (2 * dispersion 0 k)) :=
        mul_le_mul_of_nonneg_left hle hpi
    _ = (1 / (4 * Real.pi ^ 2) * ∫ k in outerZone h, T.priceAt 0 k / (2 * dispersion 0 k)) / (1 - 2 * g) := by
        rw [div_eq_inv_mul]
        ring
    _ ≤ B / (1 - 2 * g) := div_le_div_of_nonneg_right hT.integral h12g.le

/-- Each regular price multiplied by a cosine harmonic is integrable on the outer zone. -/
private theorem OuterTable.IsValid.integrableOn_priceAt_cos {K r M : ℕ} {T : OuterTable K r M} {h B : ℝ} {j₀ : Fin K}
    (hT : T.IsValid h B j₀) {n : ℕ} (hn : n ∈ ({0, 1, 3, 5} : Finset ℕ)) (i j : ℕ) :
    MeasureTheory.IntegrableOn (fun k => T.priceAt n k * (Real.cos (i * k.1) * Real.cos (j * k.2))) (outerZone h) := by
  obtain ⟨Z, M₀, hZ_closed, hZ_vol, hreg⟩ := hT.pricesRegular
  obtain ⟨hcont, hbound⟩ := hreg n hn
  have h_ae : (outerZone h \ Z : Set (ℝ × ℝ)) =ᵐ[MeasureTheory.volume] outerZone h := by
    change ∀ᵐ x ∂MeasureTheory.volume, (x ∈ outerZone h \ Z) = (x ∈ outerZone h)
    rw [MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null (fun x hx => ?_) hZ_vol
    simp only [Set.mem_setOf_eq] at hx
    by_contra hxz
    exact hx (propext ⟨fun h' => h'.1, fun h' => ⟨h', hxz⟩⟩)
  have haesm_price : MeasureTheory.AEStronglyMeasurable (T.priceAt n) (MeasureTheory.volume.restrict (outerZone h)) := by
    rw [← MeasureTheory.Measure.restrict_congr_set h_ae]
    exact hcont.aestronglyMeasurable ((measurableSet_outerZone h).diff hZ_closed.measurableSet)
  have hcont_cos : Continuous (fun k : ℝ × ℝ => Real.cos (i * k.1) * Real.cos (j * k.2)) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_fst)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_snd))
  have haesm : MeasureTheory.AEStronglyMeasurable
      (fun k : ℝ × ℝ => T.priceAt n k * (Real.cos (i * k.1) * Real.cos (j * k.2)))
      (MeasureTheory.volume.restrict (outerZone h)) :=
    haesm_price.mul hcont_cos.aestronglyMeasurable
  haveI : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (outerZone h)) :=
    ⟨by rw [MeasureTheory.Measure.restrict_apply_univ]; exact volume_outerZone_lt_top h⟩
  refine (MeasureTheory.integrable_const M₀).mono' haesm ?_
  refine (MeasureTheory.ae_restrict_mem (measurableSet_outerZone h)).mono fun k hk => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |T.priceAt n k| * (|Real.cos ((i : ℝ) * k.1)| * |Real.cos ((j : ℝ) * k.2)|)
      ≤ |T.priceAt n k| * (1 * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one)
          (abs_nonneg _)
    _ = |T.priceAt n k| := by ring
    _ ≤ M₀ := hbound k hk

/-- Single-order version of `integral_momentPoly`: expands the finite sum under the integral and applies the conservation law. -/
private theorem OuterTable.IsValid.integral_momentPoly_one {K r M : ℕ} {T : OuterTable K r M} {h B : ℝ} {j₀ : Fin K}
    (hT : T.IsValid h B j₀) {n : ℕ} (hn : n ∈ ({1, 3, 5} : Finset ℕ)) (μ : ℕ × ℕ → ℝ)
    (hμ : ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      (if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * (-1) ^ (i + j) * μ (i, j) = 0) :
    MeasureTheory.IntegrableOn (fun k => T.priceAt n k * momentPoly n μ k) (outerZone h) ∧
    1 / (4 * Real.pi ^ 2) * ∫ k in outerZone h, T.priceAt n k * momentPoly n μ k =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        (if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * T.priceIntegral h n i j * μ (i, j) := by
  have hn0 : n ∈ ({0, 1, 3, 5} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn ⊢
    tauto
  have hexpand : (fun k => T.priceAt n k * momentPoly n μ k) =
      fun k => ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        ((if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * μ (i, j)) *
          (T.priceAt n k * (Real.cos (i * k.1) * Real.cos (j * k.2))) := by
    ext k
    unfold momentPoly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hint_term : ∀ i j : ℕ, MeasureTheory.IntegrableOn
      (fun k => ((if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * μ (i, j)) *
        (T.priceAt n k * (Real.cos (i * k.1) * Real.cos (j * k.2)))) (outerZone h) :=
    fun i j => MeasureTheory.Integrable.const_mul (hT.integrableOn_priceAt_cos hn0 i j) _
  have hint_inner : ∀ i : ℕ, MeasureTheory.IntegrableOn
      (fun k => ∑ j ∈ range (n + 1),
        ((if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * μ (i, j)) *
          (T.priceAt n k * (Real.cos (i * k.1) * Real.cos (j * k.2)))) (outerZone h) :=
    fun i => MeasureTheory.integrable_finset_sum (range (n + 1)) fun j _ => hint_term i j
  refine ⟨?_, ?_⟩
  · rw [hexpand]
    exact MeasureTheory.integrable_finset_sum (range (n + 1)) fun i _ => hint_inner i
  · rw [hexpand, MeasureTheory.integral_finset_sum (range (n + 1)) fun i _ => hint_inner i]
    have hinner : ∀ i ∈ range (n + 1),
        ∫ k in outerZone h, ∑ j ∈ range (n + 1),
          ((if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * μ (i, j)) *
            (T.priceAt n k * (Real.cos (i * k.1) * Real.cos (j * k.2))) =
        ∑ j ∈ range (n + 1), ((if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * μ (i, j)) *
          ∫ k in outerZone h, T.priceAt n k * (Real.cos (i * k.1) * Real.cos (j * k.2)) := by
      intro i _
      rw [MeasureTheory.integral_finset_sum (range (n + 1)) fun j _ => hint_term i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact MeasureTheory.integral_const_mul _ _
    rw [Finset.sum_congr rfl hinner]
    have hsub :
        ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
          (if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * T.priceIntegral h n i j * μ (i, j) =
        1 / (4 * Real.pi ^ 2) *
          ((∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
            ((if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * μ (i, j)) *
              ∫ k in outerZone h, T.priceAt n k * (Real.cos (i * k.1) * Real.cos (j * k.2))) -
          (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
            (if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * (-1) ^ (i + j) * μ (i, j)) *
              ∫ k in outerZone h, T.priceAt n k) := by
      simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold OuterTable.priceIntegral
      ring
    rw [hsub, hμ, zero_mul, sub_zero]

/-- The integral of the odd prices against the moment polynomials is the linear form of `target`, up to the conservation law. -/
theorem OuterTable.IsValid.integral_momentPoly {K r M : ℕ} {T : OuterTable K r M} {h B : ℝ} {j₀ : Fin K} (hT : T.IsValid h B j₀)
    (μ : ℕ → ℕ × ℕ → ℝ) (hμ : ∀ n ∈ ({1, 3, 5} : Finset ℕ), ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      (if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * (-1) ^ (i + j) * μ n (i, j) = 0) :
    1 / (4 * Real.pi ^ 2) * (∫ k in outerZone h, (T.priceAt 1 k * momentPoly 1 (μ 1) k + T.priceAt 3 k * momentPoly 3 (μ 3) k +
        T.priceAt 5 k * momentPoly 5 (μ 5) k)) =
      ∑ n ∈ {1, 3, 5}, ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        (if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * T.priceIntegral h n i j * μ n (i, j) := by
  obtain ⟨hint1, heq1⟩ := hT.integral_momentPoly_one (by decide) (μ 1) (hμ 1 (by decide))
  obtain ⟨hint3, heq3⟩ := hT.integral_momentPoly_one (by decide) (μ 3) (hμ 3 (by decide))
  obtain ⟨hint5, heq5⟩ := hT.integral_momentPoly_one (by decide) (μ 5) (hμ 5 (by decide))
  have hint13 : MeasureTheory.IntegrableOn
      (fun k => T.priceAt 1 k * momentPoly 1 (μ 1) k + T.priceAt 3 k * momentPoly 3 (μ 3) k) (outerZone h) :=
    MeasureTheory.Integrable.add hint1 hint3
  rw [MeasureTheory.integral_add hint13 hint5, MeasureTheory.integral_add hint1 hint3]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [mul_add, mul_add, heq1, heq3, heq5]
  ring

private theorem boxMean_neg {L : ℕ} [NeZero L] (g : ℝ) (A : Op Box) :
    boxMean L g (-A) = -boxMean L g A := by
  rw [← neg_one_smul ℂ A, boxMean_smul]
  ring

private theorem boxMean_sub {L : ℕ} [NeZero L] (g : ℝ) (A B : Op Box) :
    boxMean L g (A - B) = boxMean L g A - boxMean L g B := by
  rw [sub_eq_add_neg, boxMean_add, boxMean_neg, ← sub_eq_add_neg]

private theorem boxMean_real_smul_re {L : ℕ} [NeZero L] (g r : ℝ) (A : Op Box) :
    (boxMean L g ((r : ℂ) • A)).re = r * (boxMean L g A).re := by
  rw [boxMean_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem re_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Complex.add_re, ih]

/-- The expectation of `target` is a fixed linear combination of the coefficients of the moments. -/
theorem boxMean_target {K r M : ℕ} {T : OuterTable K r M} {h B : ℝ} {j₀ : Fin K} (hT : T.IsValid h B j₀) {L : ℕ} [NeZero L] {g : ℝ}
    (hL : Even L) (h42 : 42 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) :
    (boxMean L g (T.target h g)).re = -((T.w.sum fun l a => a * momentCoeff L g 0 l) + (T.b₂.sum fun l a => a * momentCoeff L g 2 l) +
        (T.b₄.sum fun l a => a * momentCoeff L g 4 l)) -
      ∑ n ∈ {1, 3, 5}, ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        (if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * T.priceIntegral h n i j * momentCoeff L g n (i, j) := by
  have hsum_finsupp : ∀ (c : ℕ × ℕ →₀ ℝ) (n : ℕ), n ≤ 5 →
      (∀ l ∈ c.support, l.1 + n / 2 ≤ 20 ∧ l.2 + n / 2 ≤ 20) →
      (boxMean L g (c.sum fun l a => (a : ℂ) • momentOp g n l)).re = c.sum fun l a => a * momentCoeff L g n l := by
    intro c n hn hsupp
    simp only [Finsupp.sum]
    rw [boxMean_sum, re_sum_finset]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [boxMean_real_smul_re, boxMean_momentOp hL h42 hg hg' hn (hsupp l hl)]
  unfold OuterTable.target
  rw [boxMean_sub, Complex.sub_re, boxMean_neg, Complex.neg_re, boxMean_add, Complex.add_re, boxMean_add, Complex.add_re]
  rw [hsum_finsupp T.w 0 (by omega) (fun l hl => by have := hT.harmonics.1 l hl; omega)]
  rw [hsum_finsupp T.b₂ 2 (by omega) (fun l hl => by have := hT.harmonics.2.1 l hl; omega)]
  rw [hsum_finsupp T.b₄ 4 (by omega) (fun l hl => by have := hT.harmonics.2.2 l hl; omega)]
  congr 1
  rw [boxMean_sum, re_sum_finset]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn5 : n ≤ 5 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  rw [boxMean_sum, re_sum_finset]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [boxMean_sum, re_sum_finset]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  have hl : (i, j).1 + n / 2 ≤ 20 ∧ (i, j).2 + n / 2 ≤ 20 := by
    dsimp only
    omega
  have hmom : (boxMean L g (momentOp g n (i, j))).re = momentCoeff L g n (i, j) :=
    boxMean_momentOp hL h42 hg hg' hn5 hl
  rw [boxMean_smul]
  split_ifs <;> simp [hmom]

/-- Extract a strictly increasing sequence from an unboundedly frequent predicate on `ℕ`. -/
private theorem exists_strictMono_of_forall_exists {P : ℕ → Prop} (h : ∀ N, ∃ t ≥ N, P t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  choose next hnext_ge hnext_P using h
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  refine ⟨φ, strictMono_nat_of_lt_succ fun k => ?_, fun k => ?_⟩
  · exact Nat.lt_of_succ_le (hnext_ge (φ k + 1))
  · cases k with
    | zero => exact hnext_P 0
    | succ k => exact hnext_P (φ k + 1)

/-- **The lower limit of the order parameter.** Let `e_0 + e_1 g` be an energy ceiling that is above the one of the witness by at most `Δ`. If a sequence
of tori had smaller values, pass to a subsequence along which all coefficients of the moments converge; then the limit theorem and the dual
inequality contradict each other. -/
theorem neelOrder_of_ceiling (hW : CoupledWitness) {e₀ e₁ g Δ : ℝ} (hE : IsEnergyCeiling e₀ e₁) (hg : 0 ≤ g) (hg' : g ≤ 1 / 5000)
    (hΔ : (1.615 + g * 4.962) * max 0 (e₀ + 0.6679209412 + (e₁ - 0.4061558609) * g) ≤ Δ) {c : ℝ} (hc : 0 ≤ c)
    (h : 1.000002 * c < orderNumerator g - Δ) :
    ∃ c' > c, ∀ᶠ t in atTop, c' ≤ magnetizationSq (side t) g ∧ 3 * c' ≤ neelSq (side t) g := by
  let c₁ : ℝ := (c + (orderNumerator g - Δ) / 1.000002) / 2
  have hc₁_eq : 1.000002 * c₁ = (1.000002 * c + (orderNumerator g - Δ)) / 2 := by
    dsimp only [c₁]
    have h1 : (1.000002 : ℝ) ≠ 0 := by norm_num
    calc 1.000002 * ((c + (orderNumerator g - Δ) / 1.000002) / 2)
        = (1.000002 * c + 1.000002 * ((orderNumerator g - Δ) / 1.000002)) / 2 := by ring
      _ = (1.000002 * c + (orderNumerator g - Δ)) / 2 := by rw [mul_div_cancel₀ _ h1]
  have hc₁_gt : c < c₁ := by linarith
  have hc₁_nonneg : 0 ≤ c₁ := by linarith
  have hc₁_lt : 1.000002 * c₁ < orderNumerator g - Δ := by linarith
  refine ⟨c₁, hc₁_gt, ?_⟩
  suffices hmain : ∀ᶠ t in atTop, c₁ ≤ magnetizationSq (side t) g by
    refine hmain.mono fun t ht => ⟨ht, ?_⟩
    rw [neelSq_eq]
    linarith
  by_contra hnot
  rw [Filter.eventually_atTop] at hnot
  push_neg at hnot
  obtain ⟨φ, hφ, hφ_lt⟩ := exists_strictMono_of_forall_exists hnot
  obtain ⟨T, m, W, hT, hW'⟩ := hW
  let h₀ : ℝ := 1 / 2 ^ 17
  let I₀ : ℝ := 0.018905342
  let R_g : ℝ := 2.196078 * g + 28.792174 * g ^ 2 + 5.447308 * g ^ 3 + 1.384304 * g ^ 4 + 0.134373 * g ^ 5
  change T.IsValid h₀ I₀ 0 at hT
  change W.IsValid T h₀ I₀ at hW'
  have hh0 : (0 : ℝ) < h₀ := by norm_num [h₀]
  have hh1 : h₀ < 1 := by norm_num [h₀]
  have hg_half : g < 1 / 2 := by linarith
  obtain ⟨U_W, V₂, V₄, V, hUW, hV₂, hV₄, hV, hcharge, hU⟩ := hT.square_bounds hh0.le
  have hlim := theorem_1_2_continuum_limit_proof hg hg' (by norm_num : (1 / 5000 : ℝ) < 1 / 2)
    T.toData hh0 hh1 (hT.isCertificate hh0.le) hT.pricesRegular hUW hV₂ hV₄ hV hU
  obtain ⟨ψ, hψ, μ, hμ_tendsto⟩ := hlim.2.1 φ hφ
  let χ : ℕ → ℕ := φ ∘ ψ
  have hχ : StrictMono χ := hφ.comp hψ
  have hside_even : ∀ t : ℕ, Even (side t) := fun t => ⟨t + 2, by unfold side; ring⟩
  have hside_ge : ∀ k : ℕ, 2 * (k + 2) ≤ side (χ k) := fun k => by
    have hk : k ≤ χ k := hχ.id_le k
    unfold side
    omega
  have hμ_cons : ∀ n ∈ ({1, 3, 5} : Finset ℕ), ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      (if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * (-1) ^ (i + j) * μ n (i, j) = 0 := by
    intro n hn
    have hn_cases : n = 1 ∨ n = 3 ∨ n = 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      exact hn
    have hn5 : n ≤ 5 := by omega
    have h_tendsto : Tendsto (fun k => ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        (if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * (-1) ^ (i + j) * momentCoeff (side (χ k)) g n (i, j))
        atTop (nhds (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
          (if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * (-1) ^ (i + j) * μ n (i, j))) := by
      refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ?_
      exact (hμ_tendsto n hn5 (i, j)).const_mul _
    have h_zero : Tendsto (fun k => ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        (if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * (-1) ^ (i + j) * momentCoeff (side (χ k)) g n (i, j))
        atTop (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 19] with k hk
      exact (momentCoeff_conservation (hside_even (χ k)) (by have := hside_ge k; omega) hg hg_half.le hn_cases).symm
    exact tendsto_nhds_unique h_tendsto h_zero
  let Φ : ℝ :=
    -((T.w.sum fun l a => a * μ 0 l) + (T.b₂.sum fun l a => a * μ 2 l) + (T.b₄.sum fun l a => a * μ 4 l)) -
      ∑ n ∈ {1, 3, 5}, ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        (if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * T.priceIntegral h₀ n i j * μ n (i, j)
  have hΦ_tendsto : Tendsto (fun k => (boxMean (side (χ k)) g (T.target h₀ g)).re) atTop (nhds Φ) := by
    have h_rhs : Tendsto (fun k =>
        -((T.w.sum fun l a => a * momentCoeff (side (χ k)) g 0 l) +
          (T.b₂.sum fun l a => a * momentCoeff (side (χ k)) g 2 l) +
          (T.b₄.sum fun l a => a * momentCoeff (side (χ k)) g 4 l)) -
          ∑ n ∈ {1, 3, 5}, ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
            (if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * T.priceIntegral h₀ n i j * momentCoeff (side (χ k)) g n (i, j))
        atTop (nhds Φ) := by
      have ht_fs : ∀ (c : ℕ × ℕ →₀ ℝ) (n : ℕ), n ≤ 5 →
          Tendsto (fun k => c.sum fun l a => a * momentCoeff (side (χ k)) g n l)
            atTop (nhds (c.sum fun l a => a * μ n l)) := by
        intro c n hn
        simp only [Finsupp.sum]
        exact tendsto_finset_sum _ fun l _ => (hμ_tendsto n hn l).const_mul _
      refine (((ht_fs T.w 0 (by omega)).add (ht_fs T.b₂ 2 (by omega))).add (ht_fs T.b₄ 4 (by omega))).neg.sub ?_
      refine tendsto_finset_sum _ fun n hn => tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ?_
      have hn5 : n ≤ 5 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        omega
      exact (hμ_tendsto n hn5 (i, j)).const_mul _
    refine h_rhs.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 19] with k hk
    exact (boxMean_target hT (hside_even (χ k)) (by have := hside_ge k; omega) hg hg_half.le).symm
  have hΦ_ge_eps : ∀ ε : ℝ, 0 < ε →
      0.0001242716 + I₀ - R_g - Δ - (1.615 + g * 4.962) * (1 + g) * ε ≤ Φ := by
    intro ε hε
    obtain ⟨L₀, hL₀⟩ := hE ε hε
    refine ge_of_tendsto hΦ_tendsto ?_
    filter_upwards [Filter.eventually_ge_atTop (max 19 L₀)] with k hk
    have h42 : 42 ≤ side (χ k) := by have := hside_ge k; omega
    have hL₀k : L₀ ≤ side (χ k) := by have := hside_ge k; omega
    have hdual := dual_inequality (hside_even (χ k)) h42 hg hg_half.le hW'
    have hEk := hL₀ (side (χ k)) hL₀k g hg
    have hLpos : (0 : ℝ) < (side (χ k) : ℝ) ^ 2 := by
      have : 0 < side (χ k) := by omega
      positivity
    have hEdiv : groundEnergy (hamiltonian (side (χ k)) g) / (side (χ k) : ℝ) ^ 2 ≤
        e₀ + e₁ * g + ε * (1 + g) := (div_le_iff₀ hLpos).mpr hEk
    have hμ0 : 0 ≤ W.μ 0 := hW'.multiplier.1 0
    have hμ1 : 0 ≤ W.μ 1 := hW'.multiplier.1 1
    have hμ_nonneg : 0 ≤ W.μ 0 + g * W.μ 1 := by nlinarith
    have hμ_le : W.μ 0 + g * W.μ 1 ≤ 1.615 + g * 4.962 := by nlinarith [hW'.multiplier.2.1, hW'.multiplier.2.2]
    have hmax_nonneg : 0 ≤ max 0 (e₀ + 0.6679209412 + (e₁ - 0.4061558609) * g) := le_max_left _ _
    have hmax_ge : e₀ + 0.6679209412 + (e₁ - 0.4061558609) * g ≤
        max 0 (e₀ + 0.6679209412 + (e₁ - 0.4061558609) * g) := le_max_right _ _
    have hterm1 : -(max 0 (e₀ + 0.6679209412 + (e₁ - 0.4061558609) * g)) - ε * (1 + g) ≤
        -0.6679209412 + 0.4061558609 * g - groundEnergy (hamiltonian (side (χ k)) g) / (side (χ k) : ℝ) ^ 2 := by
      linarith
    have hterm2 : (W.μ 0 + g * W.μ 1) * (-(max 0 (e₀ + 0.6679209412 + (e₁ - 0.4061558609) * g)) - ε * (1 + g)) ≤
        (W.μ 0 + g * W.μ 1) * (-0.6679209412 + 0.4061558609 * g -
          groundEnergy (hamiltonian (side (χ k)) g) / (side (χ k) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hterm1 hμ_nonneg
    have hterm3a : (W.μ 0 + g * W.μ 1) * max 0 (e₀ + 0.6679209412 + (e₁ - 0.4061558609) * g) ≤ Δ :=
      (mul_le_mul_of_nonneg_right hμ_le hmax_nonneg).trans hΔ
    have hterm3b : (W.μ 0 + g * W.μ 1) * (ε * (1 + g)) ≤ (1.615 + g * 4.962) * (ε * (1 + g)) :=
      mul_le_mul_of_nonneg_right hμ_le (by positivity)
    have hterm3 : -Δ - (1.615 + g * 4.962) * (1 + g) * ε ≤
        (W.μ 0 + g * W.μ 1) * (-(max 0 (e₀ + 0.6679209412 + (e₁ - 0.4061558609) * g)) - ε * (1 + g)) := by
      have heq1 : (W.μ 0 + g * W.μ 1) * (-(max 0 (e₀ + 0.6679209412 + (e₁ - 0.4061558609) * g)) - ε * (1 + g)) =
          -(W.μ 0 + g * W.μ 1) * max 0 (e₀ + 0.6679209412 + (e₁ - 0.4061558609) * g) -
            (W.μ 0 + g * W.μ 1) * (ε * (1 + g)) := by ring
      have heq2 : (1.615 + g * 4.962) * (1 + g) * ε = (1.615 + g * 4.962) * (ε * (1 + g)) := by ring
      linarith
    dsimp only [R_g]
    linarith
  have hΦ_ge : 0.0001242716 + I₀ - R_g - Δ ≤ Φ := by
    by_contra hlt
    push_neg at hlt
    have hKpos : (0 : ℝ) < (1.615 + g * 4.962) * (1 + g) := by nlinarith
    have hε : 0 < (0.0001242716 + I₀ - R_g - Δ - Φ) / (2 * ((1.615 + g * 4.962) * (1 + g))) := by positivity
    have h1 := hΦ_ge_eps _ hε
    have h2 : (1.615 + g * 4.962) * (1 + g) *
        ((0.0001242716 + I₀ - R_g - Δ - Φ) / (2 * ((1.615 + g * 4.962) * (1 + g)))) =
        (0.0001242716 + I₀ - R_g - Δ - Φ) / 2 := by
      field_simp
    linarith
  let ε₀ : ℝ := (orderNumerator g - Δ - 1.000002 * c₁) / 2
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; linarith
  have hev := hlim.2.2.1 χ μ hχ hμ_tendsto ε₀ hε₀
  obtain ⟨j, hj⟩ := hev.exists
  have hint_0g : MeasureTheory.IntegrableOn (fun k => T.priceAt 0 k / (2 * dispersion g k)) (outerZone h₀) :=
    hlim.2.2.2.1
  have hint_1 : MeasureTheory.IntegrableOn (fun k => T.priceAt 1 k * momentPoly 1 (μ 1) k) (outerZone h₀) :=
    hlim.2.2.2.2 1 (μ 1) (by decide)
  have hint_3 : MeasureTheory.IntegrableOn (fun k => T.priceAt 3 k * momentPoly 3 (μ 3) k) (outerZone h₀) :=
    hlim.2.2.2.2 3 (μ 3) (by decide)
  have hint_5 : MeasureTheory.IntegrableOn (fun k => T.priceAt 5 k * momentPoly 5 (μ 5) k) (outerZone h₀) :=
    hlim.2.2.2.2 5 (μ 5) (by decide)
  have hint_odd : MeasureTheory.IntegrableOn (fun k =>
      T.priceAt 1 k * momentPoly 1 (μ 1) k + T.priceAt 3 k * momentPoly 3 (μ 3) k +
        T.priceAt 5 k * momentPoly 5 (μ 5) k) (outerZone h₀) :=
    MeasureTheory.Integrable.add (MeasureTheory.Integrable.add hint_1 hint_3) hint_5
  have hsplit :
      ∫ k in outerZone h₀, (T.priceAt 0 k / (2 * dispersion g k) +
        (T.priceAt 1 k * momentPoly 1 (μ 1) k + T.priceAt 3 k * momentPoly 3 (μ 3) k +
          T.priceAt 5 k * momentPoly 5 (μ 5) k)) =
      (∫ k in outerZone h₀, T.priceAt 0 k / (2 * dispersion g k)) +
        ∫ k in outerZone h₀, (T.priceAt 1 k * momentPoly 1 (μ 1) k + T.priceAt 3 k * momentPoly 3 (μ 3) k +
          T.priceAt 5 k * momentPoly 5 (μ 5) k) :=
    MeasureTheory.integral_add hint_0g hint_odd
  have hint_le_g := hT.integral_le hh0 hh1 hg hg_half
  have hint_poly := hT.integral_momentPoly μ hμ_cons
  have hI_comb : -(I₀ / (1 - 2 * g)) + I₀ = -(2 * g * I₀ / (1 - 2 * g)) := by
    have h12g : (1 - 2 * g : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  have hmag_lt : (T.toData.s + T.toData.α₀) * magnetizationSq (side (χ j)) g < 1.000002 * c₁ := by
    have hlt1 : (T.toData.s + T.toData.α₀) * magnetizationSq (side (χ j)) g < (T.toData.s + T.toData.α₀) * c₁ :=
      mul_lt_mul_of_pos_left (hφ_lt (ψ j)) hT.normal.1
    have hle2 : (T.toData.s + T.toData.α₀) * c₁ ≤ 1.000002 * c₁ :=
      mul_le_mul_of_nonneg_right hT.normal.2 hc₁_nonneg
    linarith
  change -(1 / (4 * Real.pi ^ 2)) * (∫ k in outerZone h₀, (T.priceAt 0 k / (2 * dispersion g k) +
        (T.priceAt 1 k * momentPoly 1 (μ 1) k + T.priceAt 3 k * momentPoly 3 (μ 3) k +
          T.priceAt 5 k * momentPoly 5 (μ 5) k))) -
      (((cosPolyToReal T.w).sum fun l a => a.1 * μ 0 (l.1.natAbs, l.2.natAbs)) +
        ((cosPolyToReal T.b₂).sum fun l a => a.1 * μ 2 (l.1.natAbs, l.2.natAbs)) +
        ((cosPolyToReal T.b₄).sum fun l a => a.1 * μ 4 (l.1.natAbs, l.2.natAbs))) -
      chargeBound (1 / 5000) h₀ U_W V₂ V₄ V - ε₀ ≤
    (T.toData.s + T.toData.α₀) * magnetizationSq (side (χ j)) g at hj
  rw [OuterTable.cosPolyToReal_sum_natAbs, OuterTable.cosPolyToReal_sum_natAbs,
    OuterTable.cosPolyToReal_sum_natAbs, hsplit] at hj
  have h_lhs_eq :
      -(1 / (4 * Real.pi ^ 2)) * ((∫ k in outerZone h₀, T.priceAt 0 k / (2 * dispersion g k)) +
        ∫ k in outerZone h₀, (T.priceAt 1 k * momentPoly 1 (μ 1) k + T.priceAt 3 k * momentPoly 3 (μ 3) k +
          T.priceAt 5 k * momentPoly 5 (μ 5) k)) -
      ((T.w.sum fun l a => a * μ 0 l) + (T.b₂.sum fun l a => a * μ 2 l) + (T.b₄.sum fun l a => a * μ 4 l)) =
      -(1 / (4 * Real.pi ^ 2) * ∫ k in outerZone h₀, T.priceAt 0 k / (2 * dispersion g k)) + Φ := by
    dsimp only [Φ]
    rw [← hint_poly]
    ring
  rw [h_lhs_eq] at hj
  dsimp only [ε₀] at hj
  have hnum : orderNumerator g = 0.0001242716 - 3.028 / 10 ^ 6 - 2 * g * I₀ / (1 - 2 * g) - R_g := rfl
  linarith

end J1J2NeelLRO
