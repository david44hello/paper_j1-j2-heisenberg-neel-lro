-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import J1J2NeelLRO.Main.T2Laplace
public import J1J2NeelLRO.Main.T1Infrared

/-!
# Theorem 1.2 (2): the bound on a finite torus
-/

public section

open Matrix Finset Filter
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {g : ℝ}

/-- Restricted momentum averages preserve pointwise inequalities. -/
private lemma finite_zoneMean_mono (S : Set (ℝ × ℝ)) {F G : Site L → ℝ}
    (hFG : ∀ q, angle q ∈ S → F q ≤ G q) :
    zoneMean S F ≤ zoneMean S G := by
  classical
  unfold zoneMean
  apply mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply Finset.sum_le_sum
  intro q _
  split_ifs with hk
  · exact hFG q hk
  · exact le_rfl

/-- Restricted momentum averages are additive. -/
private lemma finite_zoneMean_add (S : Set (ℝ × ℝ)) (F G : Site L → ℝ) :
    zoneMean S (fun q => F q + G q) = zoneMean S F + zoneMean S G := by
  classical
  unfold zoneMean
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  by_cases hk : angle q ∈ S <;> simp [hk]

/-- Every spectral moment of nonnegative integral order is nonnegative. -/
private lemma finite_moment_nonneg (n : ℕ) (q : Site L) :
    0 ≤ moment g n q := by
  have hH := hamiltonian_isHermitian (L := L) g
  have hz :
      spectralIntegral (hamiltonian L g) (fourierMode q) (fun _ : ℝ => 0) = 0 := by
    simpa only [zero_mul] using
      (spectralIntegral_const_mul hH (fourierMode q) 0 (fun _ : ℝ => 1))
  change 0 ≤ spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => ω ^ n)
  rw [← hz]
  apply spectralIntegral_mono hH (fourierMode q)
  intro ω hω
  exact pow_nonneg (le_of_lt hω) n

/-- A positive central square contains the zero momentum. -/
private lemma finite_outer_momentum_ne_zero {h : ℝ} (h0 : 0 < h)
    (q : Site L) (hk : angle q ∈ outerZone h) :
    q ≠ 0 := by
  intro hq
  subst q
  have hc : angle (0 : Site L) ∈ centralSquare h := by
    constructor <;>
      simpa [angle] using (le_of_lt (mul_pos Real.pi_pos h0))
  exact hk.2 hc

/-- The average of an isolated zero mode is its value divided by the number of sites. -/
private lemma finite_zero_mode_zoneMean {h : ℝ} (h0 : 0 < h)
    (F : Site L → ℝ) :
    zoneMean (centralSquare h) (fun q => if q = 0 then F q else 0) =
      (1 / (L : ℝ) ^ 2) * F 0 := by
  classical
  have hc : angle (0 : Site L) ∈ centralSquare h := by
    constructor <;>
      simpa [angle] using (le_of_lt (mul_pos Real.pi_pos h0))
  unfold zoneMean
  congr 1
  rw [Finset.sum_eq_single (0 : Site L)]
  · simp [hc]
  · intro q _ hq
    simp [hq]
  · intro hz
    simp at hz

/-- Every torus momentum lies in the closed Brillouin square. -/
private lemma finite_angle_mem_box (q : Site L) :
    angle q ∈ Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi := by
  have hLp : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast (NeZero.pos L)
  have hc (x : ZMod L) :
      2 * Real.pi * (x.valMinAbs : ℝ) / (L : ℝ) ∈
        Set.Icc (-Real.pi) Real.pi := by
    have hlo : -(L : ℝ) ≤ (x.valMinAbs : ℝ) * 2 := by
      exact_mod_cast (le_of_lt x.valMinAbs_mem_Ioc.1)
    have hhi : (x.valMinAbs : ℝ) * 2 ≤ (L : ℝ) := by
      exact_mod_cast x.valMinAbs_mem_Ioc.2
    have hlo' := mul_le_mul_of_nonneg_left hlo Real.pi_pos.le
    have hhi' := mul_le_mul_of_nonneg_left hhi Real.pi_pos.le
    constructor
    · apply (le_div_iff₀ hLp).2
      nlinarith only [hlo']
    · apply (div_le_iff₀ hLp).2
      nlinarith only [hhi']
  exact ⟨hc q.1, hc q.2⟩

/-- The central square and the outer zone partition all torus momenta. -/
private lemma finite_zoneMean_partition (h : ℝ) (F : Site L → ℝ) :
    zoneMean Set.univ F =
      zoneMean (outerZone h) F + zoneMean (centralSquare h) F := by
  classical
  unfold zoneMean
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  by_cases hc : angle q ∈ centralSquare h
  · have ho : angle q ∉ outerZone h := by
      intro ho
      exact ho.2 hc
    simp [hc, ho]
  · have ho : angle q ∈ outerZone h :=
      ⟨finite_angle_mem_box q, hc⟩
    simp [hc, ho]

/-- Simultaneous cyclic rotation of the two spin components preserves their ground correlation. -/
private lemma finite_spin_correlation_cyclic (a : Fin 3) (i j : Site L) :
    groundMean (hamiltonian L g) (spin (a + 1) i * spin (a + 1) j) =
      groundMean (hamiltonian L g) (spin a i * spin a j) := by
  classical
  obtain ⟨U, hU, hU', hspin, hexchange⟩ :=
    exists_axis_rotation (V := Site L)
  have hUH : U * hamiltonian L g = hamiltonian L g * U := by
    simp only [hamiltonian, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc, hexchange]
  have hprod :
      U * (spin a i * spin a j) * Uᴴ =
        spin (a + 1) i * spin (a + 1) j := by
    calc
      U * (spin a i * spin a j) * Uᴴ =
          (U * spin a i * Uᴴ) * (U * spin a j * Uᴴ) := by
        symm
        calc
          (U * spin a i * Uᴴ) * (U * spin a j * Uᴴ) =
              U * spin a i * (Uᴴ * U) * spin a j * Uᴴ := by
            noncomm_ring
          _ = U * (spin a i * spin a j) * Uᴴ := by
            rw [hU']
            simp only [mul_one]
            noncomm_ring
      _ = spin (a + 1) i * spin (a + 1) j := by
        rw [hspin a i, hspin a j]
  rw [← hprod]
  exact groundMean_conj hU hUH (hamiltonian_isHermitian (L := L) g)
    (spin a i * spin a j)

/-- The longitudinal and transverse two-spin ground correlations agree. -/
private lemma finite_spin_correlation_xz (i j : Site L) :
    groundMean (hamiltonian L g) (spin 2 i * spin 2 j) =
      groundMean (hamiltonian L g) (spin 0 i * spin 0 j) := by
  have h01 := finite_spin_correlation_cyclic (g := g) (0 : Fin 3) i j
  have h12 := finite_spin_correlation_cyclic (g := g) (1 : Fin 3) i j
  simpa using h12.trans h01

/-- Integrating the certificate inequality and applying the infrared bound controls its outer-zone contribution. -/
theorem OuterData.integrated_outer_certificate_bound
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    {κ : Type} [Fintype κ] {r : ℕ} (D : OuterData κ r) {h : ℝ}
    (hD : D.IsCertificate h) (q : Site L) (hk : angle q ∈ outerZone h)
    (hE : 0 < dispersion g (angle q)) :
    spectralIntegral (hamiltonian L g) (fourierMode q) (D.Psi (angle q)) ≤
      D.price 0 (angle q) / (2 * dispersion g (angle q)) +
        (D.price 1 (angle q) * moment g 1 q +
          D.price 3 (angle q) * moment g 3 q +
          D.price 5 (angle q) * moment g 5 q) +
        (realTrigPoly D.w (angle q) * moment g 0 q +
          realTrigPoly D.b₂ (angle q) * moment g 2 q +
          realTrigPoly D.b₄ (angle q) * moment g 4 q) := by
  have hH := hamiltonian_isHermitian (L := L) g
  have hmono :=
    spectralIntegral_mono hH (fourierMode q)
      (f₁ := fun ω => D.Psi (angle q) ω)
      (f₂ := fun ω =>
        D.price 0 (angle q) * ω⁻¹ +
          D.price 1 (angle q) * ω ^ 1 +
          D.price 3 (angle q) * ω ^ 3 +
          D.price 5 (angle q) * ω ^ 5 +
          realTrigPoly D.w (angle q) * ω ^ 0 +
          realTrigPoly D.b₂ (angle q) * ω ^ 2 +
          realTrigPoly D.b₄ (angle q) * ω ^ 4)
      (by
        intro ω hω
        have hcert := hD.2.2.2.2 (angle q) hk ω hω
        simpa only [div_eq_mul_inv, pow_one, pow_zero, mul_one] using
          (sub_nonneg.mp hcert))
  simp only [spectralIntegral_add hH, spectralIntegral_const_mul hH] at hmono
  have hir :=
    (theorem_1_1_infrared_bound_proof hL h4 hg hg' q hE).2
  have hinv :
      spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => ω⁻¹) ≤
        (1 / dispersion g (angle q)) / 2 := by
    linarith
  have hprice : 0 ≤ D.price 0 (angle q) :=
    hD.2.2.2.1 (angle q) hk
  have hpriced :
      D.price 0 (angle q) *
          spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => ω⁻¹) ≤
        D.price 0 (angle q) / (2 * dispersion g (angle q)) := by
    calc
      D.price 0 (angle q) *
          spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => ω⁻¹) ≤
          D.price 0 (angle q) * ((1 / dispersion g (angle q)) / 2) :=
        mul_le_mul_of_nonneg_left hinv hprice
      _ = D.price 0 (angle q) / (2 * dispersion g (angle q)) := by
        field_simp [ne_of_gt hE] <;> ring
  simp only [moment]
  linarith

/-- Averaging the integrated certificate controls the whole outer zone. -/
theorem OuterData.integrated_outer_certificate_zone_bound
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g < 1 / 2)
    {κ : Type} [Fintype κ] {r : ℕ} (D : OuterData κ r) {h : ℝ}
    (h0 : 0 < h) (hD : D.IsCertificate h) :
    zoneMean (L := L) (outerZone h) (fun q =>
        spectralIntegral (hamiltonian L g) (fourierMode q) (D.Psi (angle q))) ≤
      zoneMean (L := L) (outerZone h) (fun q =>
        D.price 0 (angle q) / (2 * dispersion g (angle q)) +
          (D.price 1 (angle q) * moment g 1 q +
            D.price 3 (angle q) * moment g 3 q +
            D.price 5 (angle q) * moment g 5 q)) +
      zoneMean (L := L) (outerZone h) (fun q =>
        realTrigPoly D.w (angle q) * moment g 0 q +
          realTrigPoly D.b₂ (angle q) * moment g 2 q +
          realTrigPoly D.b₄ (angle q) * moment g 4 q) := by
  calc
    _ ≤ zoneMean (L := L) (outerZone h) (fun q =>
        (D.price 0 (angle q) / (2 * dispersion g (angle q)) +
          (D.price 1 (angle q) * moment g 1 q +
            D.price 3 (angle q) * moment g 3 q +
            D.price 5 (angle q) * moment g 5 q)) +
        (realTrigPoly D.w (angle q) * moment g 0 q +
          realTrigPoly D.b₂ (angle q) * moment g 2 q +
          realTrigPoly D.b₄ (angle q) * moment g 4 q)) := by
      apply finite_zoneMean_mono
      intro q hk
      have hq := finite_outer_momentum_ne_zero h0 q hk
      have hdisp :=
        (theorem_1_1_gaussian_domination_proof hL h4 hg (le_of_lt hg')).2.2.2.2
          hg' q hq
      exact OuterData.integrated_outer_certificate_bound
        hL h4 hg (le_of_lt hg') D hD q hk (lt_of_lt_of_le hdisp.2 hdisp.1)
    _ = _ := finite_zoneMean_add _ _ _

/-- The constant part of the certificate kernel contributes its value at zero times the total spectral mass. -/
theorem OuterData.spectralIntegral_Psi_split
    {κ : Type} [Fintype κ] {r : ℕ} (D : OuterData κ r) (q : Site L) :
    spectralIntegral (hamiltonian L g) (fourierMode q) (D.Psi (angle q)) =
      D.Psi (angle q) 0 * moment g 0 q +
        spectralIntegral (hamiltonian L g) (fourierMode q)
          (fun ω => D.Psi (angle q) ω - D.Psi (angle q) 0) := by
  have hH := hamiltonian_isHermitian (L := L) g
  calc
    _ = spectralIntegral (hamiltonian L g) (fourierMode q)
        (fun ω => D.Psi (angle q) 0 * ω ^ 0 +
          (D.Psi (angle q) ω - D.Psi (angle q) 0)) := by
      apply spectralIntegral_congr hH (fourierMode q)
      intro ω _
      simp only [pow_zero, mul_one]
      ring
    _ = _ := by
      rw [spectralIntegral_add hH, spectralIntegral_const_mul hH]
      rfl

/-- The central charge bounds the central contribution apart from the explicitly retained zero mode. -/
theorem OuterData.central_certificate_zone_bound
    {κ : Type} [Fintype κ] {r : ℕ} (D : OuterData κ r) (h : ℝ) :
    zoneMean (L := L) (centralSquare h) (fun q =>
        spectralIntegral (hamiltonian L g) (fourierMode q) (D.Psi (angle q))) ≤
      zoneMean (L := L) (centralSquare h) (fun q =>
        realTrigPoly D.w (angle q) * moment g 0 q +
          realTrigPoly D.b₂ (angle q) * moment g 2 q +
          realTrigPoly D.b₄ (angle q) * moment g 4 q) +
        D.centralCharge L g h +
        zoneMean (L := L) (centralSquare h) (fun q =>
          if q = 0 then
            (D.Psi (angle q) 0 - realTrigPoly D.w (angle q)) * moment g 0 q
          else 0) := by
  classical
  calc
    _ ≤ zoneMean (L := L) (centralSquare h) (fun q =>
        (realTrigPoly D.w (angle q) * moment g 0 q +
          realTrigPoly D.b₂ (angle q) * moment g 2 q +
          realTrigPoly D.b₄ (angle q) * moment g 4 q) +
        ((if q = 0 then 0 else
            max (D.Psi (angle q) 0 - realTrigPoly D.w (angle q)) 0 * moment g 0 q) +
          (max (-realTrigPoly D.b₂ (angle q)) 0 * moment g 2 q +
            max (-realTrigPoly D.b₄ (angle q)) 0 * moment g 4 q +
            spectralIntegral (hamiltonian L g) (fourierMode q)
              (fun ω => D.Psi (angle q) ω - D.Psi (angle q) 0))) +
        (if q = 0 then
          (D.Psi (angle q) 0 - realTrigPoly D.w (angle q)) * moment g 0 q
        else 0)) := by
      apply finite_zoneMean_mono
      intro q _
      have hm0 := finite_moment_nonneg (g := g) 0 q
      have hm2 := finite_moment_nonneg (g := g) 2 q
      have hm4 := finite_moment_nonneg (g := g) 4 q
      have hb2 :
          (-realTrigPoly D.b₂ (angle q)) * moment g 2 q ≤
            max (-realTrigPoly D.b₂ (angle q)) 0 * moment g 2 q :=
        mul_le_mul_of_nonneg_right
          (le_max_left (-realTrigPoly D.b₂ (angle q)) 0) hm2
      have hb4 :
          (-realTrigPoly D.b₄ (angle q)) * moment g 4 q ≤
            max (-realTrigPoly D.b₄ (angle q)) 0 * moment g 4 q :=
        mul_le_mul_of_nonneg_right
          (le_max_left (-realTrigPoly D.b₄ (angle q)) 0) hm4
      have hsplit := D.spectralIntegral_Psi_split (g := g) q
      by_cases hz : q = 0
      · simp only [if_pos hz]
        nlinarith only [hsplit, hb2, hb4]
      · have hb0 :
            (D.Psi (angle q) 0 - realTrigPoly D.w (angle q)) * moment g 0 q ≤
              max (D.Psi (angle q) 0 - realTrigPoly D.w (angle q)) 0 *
                moment g 0 q :=
          mul_le_mul_of_nonneg_right
            (le_max_left (D.Psi (angle q) 0 - realTrigPoly D.w (angle q)) 0) hm0
        simp only [if_neg hz]
        nlinarith only [hsplit, hb2, hb4, hb0]
    _ = _ := by
      simp only [OuterData.centralCharge, finite_zoneMean_add]

/-- The retained zero-mode term has coefficient `s + α₀`. -/
theorem OuterData.central_certificate_zero_mode
    {κ : Type} [Fintype κ] {r : ℕ} (D : OuterData κ r) {h : ℝ}
    (h0 : 0 < h) :
    zoneMean (L := L) (centralSquare h) (fun q =>
      if q = 0 then
        (D.Psi (angle q) 0 - realTrigPoly D.w (angle q)) * moment g 0 q
      else 0) =
      (D.s + D.α₀) * (moment g 0 (0 : Site L) / (L : ℝ) ^ 2) := by
  rw [finite_zero_mode_zoneMean h0]
  have hzangle : angle (0 : Site L) = (0, 0) := by
    simp [angle]
  rw [hzangle]
  simp only [OuterData.s, OuterData.α₀, div_eq_mul_inv]
  ring

/-- Spectral integration commutes with finite sums. -/
private lemma finite_spectralIntegral_sum (q : Site L) {ι : Type*}
    (s : Finset ι) (f : ι → ℝ → ℝ) :
    spectralIntegral (hamiltonian L g) (fourierMode q)
        (fun ω => ∑ a ∈ s, f a ω) =
      ∑ a ∈ s, spectralIntegral (hamiltonian L g) (fourierMode q) (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty, zero_mul] using
        (spectralIntegral_const_mul (hamiltonian_isHermitian (L := L) g)
          (fourierMode q) 0 (fun _ : ℝ => 1))
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [spectralIntegral_add (hamiltonian_isHermitian (L := L) g), ih]

/-- The last index in a triple finite sum may be summed first. -/
private lemma finite_sum_swap_last {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  classical
  calc
    _ = ∑ a, ∑ c, ∑ b, f a b c := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

/-- Positive Laplace matrices and a positive profile give a nonnegative full certificate average. -/
theorem OuterData.laplace_zoneMean_nonneg
    {κ : Type} [Fintype κ] {r : ℕ} (D : OuterData κ r)
    (hR : ∀ θ ∈ Set.Icc 0 Real.pi, (D.R θ).PosSemidef)
    (hLaplace : ∀ (ax : Bool) (p : ZMod L),
      (laplaceMatrix g (fun a : Option κ => a.elim 0 D.rate) r ax p).PosSemidef) :
    0 ≤ zoneMean (L := L) Set.univ (fun q =>
      spectralIntegral (hamiltonian L g) (fourierMode q) (D.Psi (angle q))) := by
  classical
  have hH := hamiltonian_isHermitian (L := L) g
  have hc : (0 : ℝ) < 1 / (L : ℝ) := by
    have hLp : (0 : ℝ) < (L : ℝ) := by
      exact_mod_cast (NeZero.pos L)
    positivity
  have hθ (p : ZMod L) :
      |2 * Real.pi * (p.valMinAbs : ℝ) / (L : ℝ)| ∈
        Set.Icc 0 Real.pi := by
    refine ⟨abs_nonneg _, ?_⟩
    have hb := (finite_angle_mem_box (0, p)).2
    exact abs_le.mpr hb
  let S (ax : Bool) (p q : ZMod L) : ℝ :=
    ∑ u : Option κ × Fin r, ∑ v : Option κ × Fin r,
      D.R |2 * Real.pi * (p.valMinAbs : ℝ) / (L : ℝ)| u v *
        Real.cos ((u.2 + v.2 + 1 : ℝ) *
          (2 * Real.pi * (q.valMinAbs : ℝ) / (L : ℝ))) *
        spectralIntegral (hamiltonian L g)
          (fourierMode (if ax then (p, q) else (q, p)))
          (laplaceKernel (u.1.elim 0 D.rate) (v.1.elim 0 D.rate))
  let T (ax : Bool) (p : ZMod L) : ℝ :=
    ∑ q : ZMod L, S ax p q
  have hpair (ax : Bool) (p : ZMod L) :
      (∑ u : Option κ × Fin r, ∑ v : Option κ × Fin r,
        D.R |2 * Real.pi * (p.valMinAbs : ℝ) / (L : ℝ)| u v *
          laplaceMatrix g (fun a : Option κ => a.elim 0 D.rate) r ax p u v) =
        (1 / (L : ℝ)) * T ax p := by
    dsimp only [T, S]
    simp only [laplaceMatrix, Finset.mul_sum]
    rw [finite_sum_swap_last]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hT (ax : Bool) (p : ZMod L) : 0 ≤ T ax p := by
    have hp :=
      ((hR _ (hθ p)).hadamard (hLaplace ax p)).dotProduct_mulVec_nonneg
        (fun _ : Option κ × Fin r => (1 : ℝ))
    have hp' :
        0 ≤ ∑ u : Option κ × Fin r, ∑ v : Option κ × Fin r,
          D.R |2 * Real.pi * (p.valMinAbs : ℝ) / (L : ℝ)| u v *
            laplaceMatrix g (fun a : Option κ => a.elim 0 D.rate) r ax p u v := by
      simpa [dotProduct, Matrix.mulVec, Matrix.hadamard_apply] using hp
    rw [hpair] at hp'
    by_contra hn
    exact (not_lt_of_ge hp')
      (mul_neg_of_pos_of_neg hc (lt_of_not_ge hn))
  have htotal : 0 ≤ (∑ p : ZMod L, T false p) + ∑ p : ZMod L, T true p :=
    add_nonneg
      (Finset.sum_nonneg fun p _ => hT false p)
      (Finset.sum_nonneg fun p _ => hT true p)
  have hpoint (x y : ZMod L) :
      spectralIntegral (hamiltonian L g) (fourierMode (x, y))
          (D.Psi (angle (x, y))) =
        (1 / 2) * (S false y x + S true x y) := by
    change
      spectralIntegral (hamiltonian L g) (fourierMode (x, y))
        (fun ω => (1 / 2) *
          ∑ u : Option κ × Fin r, ∑ v : Option κ × Fin r,
            (D.R |(angle (x, y)).2| u v *
                Real.cos ((u.2 + v.2 + 1 : ℝ) * (angle (x, y)).1) +
              D.R |(angle (x, y)).1| u v *
                Real.cos ((u.2 + v.2 + 1 : ℝ) * (angle (x, y)).2)) *
              laplaceKernel (u.1.elim 0 D.rate) (v.1.elim 0 D.rate) ω) =
        _
    rw [spectralIntegral_const_mul hH]
    simp_rw [finite_spectralIntegral_sum, spectralIntegral_const_mul hH]
    dsimp only [S, angle]
    simp only [Bool.false_eq_true, if_false, if_true, add_mul,
      Finset.sum_add_distrib]
  have hswap :
      (∑ x : ZMod L, ∑ y : ZMod L, S false y x) =
        ∑ p : ZMod L, T false p := by
    dsimp only [T]
    rw [Finset.sum_comm]
  have heq :
      zoneMean (L := L) Set.univ (fun q =>
        spectralIntegral (hamiltonian L g) (fourierMode q) (D.Psi (angle q))) =
        ((1 / (L : ℝ) ^ 2) * (1 / 2)) *
          ((∑ p : ZMod L, T false p) + ∑ p : ZMod L, T true p) := by
    calc
      _ = (1 / (L : ℝ) ^ 2) *
          ∑ x : ZMod L, ∑ y : ZMod L,
            (1 / 2) * (S false y x + S true x y) := by
        simp only [zoneMean, Set.mem_univ, if_true]
        rw [Fintype.sum_prod_type]
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        exact hpoint x y
      _ = (1 / (L : ℝ) ^ 2) *
          ((1 / 2) *
            ((∑ x : ZMod L, ∑ y : ZMod L, S false y x) +
              ∑ x : ZMod L, ∑ y : ZMod L, S true x y)) := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      _ = _ := by
        rw [hswap]
        change
          (1 / (L : ℝ) ^ 2) *
              ((1 / 2) *
                ((∑ p : ZMod L, T false p) + ∑ p : ZMod L, T true p)) =
            ((1 / (L : ℝ) ^ 2) * (1 / 2)) *
              ((∑ p : ZMod L, T false p) + ∑ p : ZMod L, T true p)
        ring
  rw [heq]
  exact mul_nonneg (by positivity) htotal

/-- A total spin component acts on a local spin by the usual infinitesimal rotation. -/
private lemma finite_totalSpin_spin_commutator (i : Site L) :
    (totalSpin (0 : Fin 3) : Op (Site L)) * spin 1 i -
        spin 1 i * totalSpin 0 =
      Complex.I • spin 2 i := by
  classical
  simp only [totalSpin, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · have hprod :
        spin (0 : Fin 3) i * spin 1 i =
          (Complex.I / 2) • spin 2 i := by
      simpa using (spin_mul_cyclic (0 : Fin 3) i)
    have hrev :
        spin (1 : Fin 3) i * spin 0 i =
          -(spin 0 i * spin 1 i) :=
      spin_anticommute (a := 1) (b := 0) (by decide) i
    simp only [hrev, hprod, sub_neg_eq_add, ← add_smul]
    congr 1
    ring
  · intro j _ hji
    exact sub_eq_zero.mpr (spin_commute hji 0 1)
  · simp

/-- Local longitudinal spins have no matrix elements between singlet ground states. -/
private lemma finite_spin_ground_block_zero
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (i : Site L) :
    groundProj (hamiltonian L g) * spin 2 i * groundProj (hamiltonian L g) = 0 := by
  classical
  have hH := hamiltonian_isHermitian (L := L) g
  have hsinglet :=
    (theorem_1_1_unique_ground_state_proof hL h4 hg hg').2.1
  have hP :
      (groundProj (hamiltonian L g))ᴴ = groundProj (hamiltonian L g) :=
    (groundProj_isHermitian hH).eq
  have hTP :
      (totalSpin (0 : Fin 3) : Op (Site L)) *
          groundProj (hamiltonian L g) = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact hsinglet _ (groundProj_mulVec_mem hH _) (0 : Fin 3)
  have hT :
      (totalSpin (0 : Fin 3) : Op (Site L))ᴴ = totalSpin 0 := by
    simp only [totalSpin, Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact (spin_isHermitian 0 j).eq
  have hPT :
      groundProj (hamiltonian L g) *
          (totalSpin (0 : Fin 3) : Op (Site L)) = 0 := by
    simpa only [Matrix.conjTranspose_mul, hP, hT, Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hTP
  have hcomm :=
    congrArg
      (fun B : Op (Site L) =>
        groundProj (hamiltonian L g) * B * groundProj (hamiltonian L g))
      (finite_totalSpin_spin_commutator (L := L) i)
  have hz :
      groundProj (hamiltonian L g) *
          ((totalSpin (0 : Fin 3) : Op (Site L)) * spin 1 i -
            spin 1 i * totalSpin 0) *
          groundProj (hamiltonian L g) = 0 := by
    calc
      _ =
          (groundProj (hamiltonian L g) * totalSpin 0) *
              spin 1 i * groundProj (hamiltonian L g) -
            groundProj (hamiltonian L g) * spin 1 i *
              (totalSpin 0 * groundProj (hamiltonian L g)) := by
        noncomm_ring
      _ = 0 := by
        rw [hPT, hTP]
        simp
  rw [hz] at hcomm
  have hi :
      Complex.I •
          (groundProj (hamiltonian L g) * spin 2 i *
            groundProj (hamiltonian L g)) = 0 := by
    simpa only [mul_smul_comm, smul_mul_assoc] using hcomm.symm
  exact (smul_eq_zero.mp hi).resolve_left Complex.I_ne_zero

/-- The zero Fourier mode is the normalized sum of the staggered longitudinal spins. -/
private lemma finite_fourierMode_zero :
    fourierMode (0 : Site L) =
      (1 / L : ℂ) • ∑ i : Site L, (stag i : ℂ) • spin 2 i := by
  simp [fourierMode, planeWave, angle]

/-- At zero momentum the spectral mass equals the full equal-time correlation. -/
theorem zero_mode_moment_eq_static_correlation
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) :
    moment g 0 (0 : Site L) =
      (groundMean (hamiltonian L g)
        ((fourierMode (0 : Site L))ᴴ * fourierMode (0 : Site L))).re := by
  classical
  have hH := hamiltonian_isHermitian (L := L) g
  have hP :
      (groundProj (hamiltonian L g))ᴴ = groundProj (hamiltonian L g) :=
    (groundProj_isHermitian hH).eq
  have hspin (i : Site L) :
      groundProj (hamiltonian L g) * spin 2 i *
          groundProj (hamiltonian L g) = 0 :=
    finite_spin_ground_block_zero hL h4 hg hg' i
  have hblock :
      groundProj (hamiltonian L g) * fourierMode (0 : Site L) *
          groundProj (hamiltonian L g) = 0 := by
    rw [finite_fourierMode_zero]
    simp only [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
      hspin, smul_zero, Finset.sum_const_zero]
  have hblock' :
      groundProj (hamiltonian L g) * (fourierMode (0 : Site L))ᴴ *
          groundProj (hamiltonian L g) = 0 := by
    simpa only [Matrix.conjTranspose_mul, hP, Matrix.conjTranspose_zero,
      mul_assoc] using congrArg Matrix.conjTranspose hblock
  have hground :
      groundMean (hamiltonian L g)
          ((fourierMode (0 : Site L))ᴴ * groundProj (hamiltonian L g) *
            fourierMode (0 : Site L)) = 0 := by
    unfold groundMean
    have hm :
        groundProj (hamiltonian L g) *
            ((fourierMode (0 : Site L))ᴴ * groundProj (hamiltonian L g) *
              fourierMode (0 : Site L)) =
          (groundProj (hamiltonian L g) * (fourierMode (0 : Site L))ᴴ *
            groundProj (hamiltonian L g)) * fourierMode (0 : Site L) := by
      noncomm_ring
    rw [hm, hblock', zero_mul, Matrix.trace_zero, zero_div]
  change
    spectralIntegral (hamiltonian L g) (fourierMode (0 : Site L))
        (fun ω => ω ^ 0) = _
  simp only [pow_zero]
  rw [spectralIntegral_one hH, hground, sub_zero]

/-- Expanding the zero Fourier mode gives the normalized longitudinal correlation sum. -/
private lemma finite_zero_mode_static_expansion :
    (groundMean (hamiltonian L g)
        ((fourierMode (0 : Site L))ᴴ * fourierMode (0 : Site L))).re /
        (L : ℝ) ^ 2 =
      (1 / (L : ℝ) ^ 4) * ∑ i : Site L, ∑ j : Site L,
        stag i * stag j *
          (groundMean (hamiltonian L g) (spin 2 i * spin 2 j)).re := by
  classical
  have hsum (B : Site L → Op (Site L)) :
      groundMean (hamiltonian L g) (∑ i, B i) =
        ∑ i, groundMean (hamiltonian L g) (B i) := by
    simp only [groundMean, Finset.mul_sum, Matrix.trace_sum, Finset.sum_div]
  have hsmul (c : ℂ) (B : Op (Site L)) :
      groundMean (hamiltonian L g) (c • B) =
        c * groundMean (hamiltonian L g) B := by
    simp only [groundMean, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    ring
  have hspin (i : Site L) : (spin (2 : Fin 3) i)ᴴ = spin 2 i :=
    (spin_isHermitian 2 i).eq
  have hA :
      (fourierMode (0 : Site L))ᴴ = fourierMode (0 : Site L) := by
    simp [finite_fourierMode_zero, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum, hspin]
  have hprod :
      (fourierMode (0 : Site L))ᴴ * fourierMode (0 : Site L) =
        ((1 / (L : ℂ)) * (1 / (L : ℂ))) •
          ∑ i : Site L, ∑ j : Site L,
            ((stag i : ℂ) * (stag j : ℂ)) • (spin 2 i * spin 2 j) := by
    rw [hA]
    simp only [finite_fourierMode_zero]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hexp :
      groundMean (hamiltonian L g)
          ((fourierMode (0 : Site L))ᴴ * fourierMode (0 : Site L)) =
        (((1 / (L : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ i : Site L, ∑ j : Site L,
            ((stag i * stag j : ℝ) : ℂ) *
              groundMean (hamiltonian L g) (spin 2 i * spin 2 j) := by
    rw [hprod]
    simp [hsum, hsmul, pow_two, Finset.mul_sum, mul_assoc]
  have hre :
      (groundMean (hamiltonian L g)
          ((fourierMode (0 : Site L))ᴴ * fourierMode (0 : Site L))).re =
        (1 / (L : ℝ)) ^ 2 *
          ∑ i : Site L, ∑ j : Site L,
            stag i * stag j *
              (groundMean (hamiltonian L g) (spin 2 i * spin 2 j)).re := by
    rw [hexp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_sum, zero_mul, sub_zero]
  rw [hre]
  simp only [div_eq_mul_inv, one_mul, inv_pow]
  ring

/-- The zero-momentum spectral mass per site is the squared staggered magnetization. -/
theorem zero_mode_moment_div_card_eq_magnetizationSq
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) :
    moment g 0 (0 : Site L) / (L : ℝ) ^ 2 = magnetizationSq L g := by
  rw [zero_mode_moment_eq_static_correlation hL h4 hg hg']
  rw [finite_zero_mode_static_expansion (L := L) (g := g)]
  unfold magnetizationSq
  simp_rw [finite_spin_correlation_xz (g := g)]

/-- The proof of `theorem_1_2_finite_torus_bound`, see `MainTheorems.lean`. -/
theorem theorem_1_2_finite_torus_bound_proof (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g < 1 / 2)
    {κ : Type} [Fintype κ] {r : ℕ} (hr : 2 * r ≤ L) (D : OuterData κ r) {h : ℝ} (h0 : 0 < h) (h1 : h < 1)
    (hD : D.IsCertificate h) :
    -zoneMean (L := L) (outerZone h) (fun q => D.price 0 (angle q) / (2 * dispersion g (angle q)) +
          (D.price 1 (angle q) * moment g 1 q + D.price 3 (angle q) * moment g 3 q +
            D.price 5 (angle q) * moment g 5 q)) -
        zoneMean (L := L) Set.univ (fun q => realTrigPoly D.w (angle q) * moment g 0 q +
          realTrigPoly D.b₂ (angle q) * moment g 2 q + realTrigPoly D.b₄ (angle q) * moment g 4 q) -
        D.centralCharge L g h ≤
      (D.s + D.α₀) * magnetizationSq L g := by
  have houter :=
    OuterData.integrated_outer_certificate_zone_bound hL h4 hg hg' D h0 hD
  have hcentral :=
    OuterData.central_certificate_zone_bound (L := L) (g := g) D h
  rw [D.central_certificate_zero_mode (L := L) (g := g) h0] at hcentral
  have hrate : ∀ a : Option κ, 0 ≤ a.elim 0 D.rate := by
    intro a
    cases a with
    | none => exact le_rfl
    | some a => exact le_of_lt (hD.1 a)
  have hLaplace :
      ∀ (ax : Bool) (p : ZMod L),
        (laplaceMatrix g (fun a : Option κ => a.elim 0 D.rate) r ax p).PosSemidef := by
    intro ax p
    exact
      (theorem_1_2_laplace_reflection_positivity_proof hL h4 hg (le_of_lt hg')).2
        (fun a : Option κ => a.elim 0 D.rate) r ax p hrate (by omega)
  have hpsi :=
    D.laplace_zoneMean_nonneg (L := L) (g := g) hD.2.2.1 hLaplace
  have hmag :=
    zero_mode_moment_div_card_eq_magnetizationSq hL h4 hg (le_of_lt hg')
  rw [hmag] at hcentral
  have hpartitionPsi :=
    finite_zoneMean_partition (L := L) h (fun q =>
      spectralIntegral (hamiltonian L g) (fourierMode q) (D.Psi (angle q)))
  have hpartitionPoly :=
    finite_zoneMean_partition (L := L) h (fun q =>
      realTrigPoly D.w (angle q) * moment g 0 q +
        realTrigPoly D.b₂ (angle q) * moment g 2 q +
        realTrigPoly D.b₄ (angle q) * moment g 4 q)
  linarith only [houter, hcentral, hpsi, hpartitionPsi, hpartitionPoly]

end J1J2NeelLRO
