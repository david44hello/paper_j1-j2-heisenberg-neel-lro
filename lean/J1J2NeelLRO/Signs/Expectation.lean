-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Signs.PulseNorm
public import J1J2NeelLRO.Signs.Logarithm
import all J1J2NeelLRO.Signs.Frame

/-!
# The expectation of the flips in a state
-/

public section

open Matrix Finset Complex
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace J1J2NeelLRO

namespace Frame
variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {𝓕 : Frame V E ι}

private theorem flipR_sq (hF : 𝓕.IsGood) (i : ι) : 𝓕.flipR i * 𝓕.flipR i = 𝓕.actR i := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (𝓕.flip i x)]
  · simp only [flipR, actR, hF.flip_flip, true_and]
    by_cases h : 𝓕.flip i x = x
    · simp [h]
    · have h' : ¬ x = 𝓕.flip i x := fun e => h e.symm
      by_cases hy : y = x <;> simp [h, h', hy]
  · intro z _ hz
    simp only [flipR]
    rw [if_neg (fun h => hz h.1), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem flipR_cube (hF : 𝓕.IsGood) (i : ι) : 𝓕.flipR i * 𝓕.flipR i * 𝓕.flipR i = 𝓕.flipR i := by
  rw [flipR_sq hF]
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · simp only [flipR, actR, true_and]
    by_cases h : 𝓕.flip i x ≠ x
    · rw [if_pos h, one_mul]
    · rw [if_neg h, if_neg (fun h' => h h'.2), zero_mul]
  · intro z _ hz
    simp only [actR]
    rw [if_neg (fun h => hz h.1), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem flipR_symm (hF : 𝓕.IsGood) (i : ι) (x y : Conf V) : 𝓕.flipR i x y = 𝓕.flipR i y x := by
  simp only [flipR]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨h1, h2⟩
    rw [h1, hF.flip_flip]
    exact ⟨rfl, fun h => h2 h.symm⟩
  · rintro ⟨h1, h2⟩
    rw [h1, hF.flip_flip]
    exact ⟨rfl, fun h => h2 h.symm⟩

private theorem exp_list_sum {n : Type*} [Fintype n] [DecidableEq n] (l : List (Matrix n n ℂ)) (hc : ∀ A ∈ l, ∀ B ∈ l, Commute A B) :
    NormedSpace.exp l.sum = (l.map NormedSpace.exp).prod := by
  induction l with
  | nil => simp
  | cons A l ih =>
    rw [List.sum_cons, List.map_cons, List.prod_cons, Matrix.exp_add_of_commute, ih]
    · exact fun B hB B' hB' => hc B (List.mem_cons_of_mem _ hB) B' (List.mem_cons_of_mem _ hB')
    · exact Commute.list_sum_right _ _ fun B hB => hc A List.mem_cons_self B (List.mem_cons_of_mem _ hB)

/-- **From the norm of the pulses to the state.** If `‖∏ (1 + κ P_i - a X_i) e^(tL)‖ ≤ (1 + θ)^n e^(tλ)` and the exponents `κ'` fit to `κ`, then every state `ρ` satisfies
`a ∑ ρ(X_i) ≥ κ' ∑ ρ(P_i) - n θ - t (λ - ρ(L))`. -/
theorem expectation_of_norm_pulse (hF : 𝓕.IsGood) {t κ κ' a θ lam : ℝ} (hθ : 0 ≤ θ) (h1 : Real.exp (κ' - a) ≤ 1 + κ - a) (h2 : Real.exp (κ' + a) ≤ 1 + κ + a)
    (h : ‖𝓕.pulse κ (-a) univ * NormedSpace.exp (t • 𝓕.gen univ)‖ ≤ (1 + θ) ^ Fintype.card ι * Real.exp (t * lam)) {ρ : Op V} (hρ : IsState ρ) :
    κ' * ∑ i, (ρ * (𝓕.actR i).map (Complex.ofReal : ℝ → ℂ)).trace.re - Fintype.card ι * θ -
        t * (lam - (ρ * (𝓕.gen univ).map (Complex.ofReal : ℝ → ℂ)).trace.re) ≤
      a * ∑ i, (ρ * (𝓕.flipR i).map (Complex.ofReal : ℝ → ℂ)).trace.re := by
  classical
  set φ : ROp V →+* Op V := Complex.ofRealHom.mapMatrix with hφ
  have hφm : ∀ A : ROp V, A.map (Complex.ofReal : ℝ → ℂ) = φ A := fun _ => rfl
  have hφs : ∀ (c : ℝ) (A : ROp V), φ (c • A) = (c : ℂ) • φ A := by
    intro c A
    ext x y
    simp [hφ]
  set X : ι → Op V := fun i => φ (𝓕.flipR i) with hX
  have hP : ∀ i, φ (𝓕.actR i) = X i * X i := fun i => by rw [hX]; simp only; rw [← map_mul, flipR_sq hF]
  have hXh : ∀ i, (X i).IsHermitian := by
    intro i
    ext x y
    simp only [hX, hφ, Matrix.conjTranspose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe]
    rw [flipR_symm hF i y x]
    exact Complex.conj_ofReal _
  have hX3 : ∀ i, X i * X i * X i = X i := fun i => by simp only [hX]; rw [← map_mul, ← map_mul, flipR_cube hF]
  have hXc : ∀ i j, Commute (X i) (X j) := by
    intro i j
    by_cases h : i = j
    · rw [h]
    · have h1 : 𝓕.flipR i * 𝓕.flipR j = 𝓕.flipR j * 𝓕.flipR i :=
        IsLocal.commute (hF.disjoint i j h) (flipR_isLocal hF i) (flipR_isLocal hF j)
      change φ _ * φ _ = φ _ * φ _
      rw [← map_mul, h1, map_mul]
  -- the exponents and the factors
  set k : ι → Op V := fun i => (κ' : ℂ) • (X i * X i) - (a : ℂ) • X i with hk
  set u : ι → Op V := fun i => 1 + (κ : ℂ) • (X i * X i) - (a : ℂ) • X i with hu
  have hkX : ∀ i j, Commute (k i) (X j) := fun i j =>
    ((((hXc i j).mul_left (hXc i j)).smul_left _).sub_left ((hXc i j).smul_left _))
  have hkk : ∀ i j, Commute (k i) (k j) := fun i j =>
    ((((hkX i j).mul_right (hkX i j)).smul_right _).sub_right ((hkX i j).smul_right _))
  have huX : ∀ i j, Commute (u i) (X j) := fun i j =>
    (((Commute.one_left _).add_left (((hXc i j).mul_left (hXc i j)).smul_left _)).sub_left ((hXc i j).smul_left _))
  have huu : ∀ i j, Commute (u i) (u j) := fun i j =>
    (((Commute.one_right _).add_right (((huX i j).mul_right (huX i j)).smul_right _)).sub_right ((huX i j).smul_right _))
  have hku : ∀ i j, Commute (k i) (u j) := fun i j =>
    (((Commute.one_right _).add_right (((hkX i j).mul_right (hkX i j)).smul_right _)).sub_right ((hkX i j).smul_right _))
  set l : List ι := (univ : Finset ι).sort (· ≤ ·) with hl
  have hsum : ∀ f : ι → Op V, (l.map f).sum = ∑ i, f i := by
    intro f
    rw [← List.sum_toFinset f (Finset.sort_nodup _ _), Finset.sort_toFinset]
  set K : Op V := ∑ i, k i with hK
  have hexpK : NormedSpace.exp K = (l.map fun i => NormedSpace.exp (k i)).prod := by
    rw [hK, ← hsum k, exp_list_sum, List.map_map]
    · rfl
    · intro A hA B hB
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hA
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hB
      exact hkk i j
  have hpulse : φ (𝓕.pulse κ (-a) univ) = (l.map u).prod := by
    unfold Frame.pulse
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, map_add, map_one, map_neg, hφs, hP, hu, hX, neg_smul, sub_eq_add_neg]
  -- the matrix inequality
  have hKF : (φ (𝓕.pulse κ (-a) univ) - NormedSpace.exp K).PosSemidef := by
    have h3 := list_prod_mono (l.map fun i => (NormedSpace.exp (k i), u i)) (by
      intro q hq
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
      refine ⟨?_, exp_flip_le (hXh i) (hX3 i) h1 h2⟩
      have hki : (k i).IsHermitian := by
        have hr : ∀ (c : ℝ) (A : Op V), A.IsHermitian → ((c : ℂ) • A).IsHermitian := by
          intro c A hA
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]
          congr 1
          exact Complex.conj_ofReal c
        refine (hr _ _ ?_).sub (hr _ _ (hXh i))
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (hXh i).eq]
      exact Matrix.nonneg_iff_posSemidef.mp (IsSelfAdjoint.exp_nonneg hki)) (by
      intro q hq q' hq'
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq'
      exact ⟨(hkk i j).exp_left.exp_right, (hku i j).exp_left, huu i j⟩)
    rw [List.map_map, List.map_map] at h3
    rw [hpulse, hexpK]
    exact h3
  have hKh : K.IsHermitian := by
    have hr : ∀ (c : ℝ) (A : Op V), A.IsHermitian → ((c : ℂ) • A).IsHermitian := by
      intro c A hA
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]
      congr 1
      exact Complex.conj_ofReal c
    rw [Matrix.IsHermitian, hK, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Matrix.IsHermitian.eq ((hr _ _ ?_).sub (hr _ _ (hXh i)))
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (hXh i).eq]
  have hSh : (φ (t • 𝓕.gen univ)).IsHermitian := by
    ext x y
    simp only [hφ, Matrix.conjTranspose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe]
    have h3 : (t • 𝓕.gen univ) y x = (t • 𝓕.gen univ) x y := by
      simp only [Matrix.smul_apply, gen, Matrix.sum_apply]
      congr 1
      exact Finset.sum_congr rfl fun e _ => (bond_isHermitian hF e).apply x y
    rw [h3]
    exact Complex.conj_ofReal _
  have hFh : (φ (𝓕.pulse κ (-a) univ)).IsHermitian := by
    have h3 := hKF.isHermitian.add hKh.exp
    rwa [sub_add_cancel] at h3
  set C : ℝ := (1 + θ) ^ Fintype.card ι * Real.exp (t * lam) with hC
  have hC0 : 0 < C := by positivity
  have hnorm : ‖φ (𝓕.pulse κ (-a) univ) * NormedSpace.exp (φ (t • 𝓕.gen univ))‖ ≤ C := by
    rw [← hφm (t • 𝓕.gen univ), ← exp_map_ofReal, hφm, ← map_mul, ← hφm, norm_map_ofReal]
    exact h
  have hfin := add_le_log_of_norm_le hKh hSh hFh hKF hC0 hnorm
  have htr := (Complex.nonneg_iff.mp (trace_mul_nonneg hρ.1 hfin)).1
  have hlog : Real.log C ≤ Fintype.card ι * θ + t * lam := by
    rw [hC, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    have h3 : Real.log (1 + θ) ≤ θ := by have := Real.log_le_sub_one_of_pos (show 0 < 1 + θ by linarith); linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
    linarith
  have hexpand : (ρ * ((Real.log C : ℂ) • 1 - (K + φ (t • 𝓕.gen univ)))).trace.re =
      Real.log C - (κ' * ∑ i, (ρ * φ (𝓕.actR i)).trace.re - a * ∑ i, (ρ * φ (𝓕.flipR i)).trace.re) -
        t * (ρ * φ (𝓕.gen univ)).trace.re := by
    have h3 : (ρ * K).trace.re = κ' * ∑ i, (ρ * φ (𝓕.actR i)).trace.re - a * ∑ i, (ρ * φ (𝓕.flipR i)).trace.re := by
      rw [hK, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hk, hP]
      simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
      rfl
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hρ.2,
      hφs, Matrix.mul_smul, Matrix.trace_smul, Complex.sub_re, Complex.add_re, h3, smul_eq_mul, smul_eq_mul, mul_one, Complex.ofReal_re,
      Complex.re_ofReal_mul]
    ring
  rw [hexpand] at htr
  simp only [hφm]
  linarith

end Frame

end J1J2NeelLRO
