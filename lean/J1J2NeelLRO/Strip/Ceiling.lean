-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Strip.Patch

/-!
# The energy ceilings
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

/-- **The energy ceiling of a strip certificate** for patches of `n` cells. Take `K → ∞` strips in `patch_energy`, and tori with `L → ∞`. -/
theorem isEnergyCeiling_of_strip {D : ℕ} {δ r₀ r₁ c₀ c₁ : ℝ} (h : StripCertificate D δ r₀ r₁ c₀ c₁) {n : ℕ} (hn : 1 ≤ n) :
    IsEnergyCeiling (r₀ - c₀ / n + 66 * (n - 1) * δ / 96) (r₁ - c₁ / n + 68 * (n - 1) * δ / 96) := by
  set U₀ : ℝ := r₀ - c₀ / n + 66 * (n - 1) * δ / 96
  set U₁ : ℝ := r₁ - c₁ / n + 68 * (n - 1) * δ / 96
  intro ε hε
  let C : ℝ := 1 + |U₀| + |U₁|
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * C / ε)
  let K : ℕ := K₀ + 2
  have hK : 2 ≤ K := Nat.le_add_left 2 K₀
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM : 0 < 2 * n := by omega
  have hN : 0 < 12 * K := by omega
  let b₀ : ℝ := 12 * (n : ℝ) + ((K : ℝ) - 1) * (24 * (n : ℝ)) * U₀
  let b₁ : ℝ := 12 * (n : ℝ) + ((K : ℝ) - 1) * (24 * (n : ℝ)) * U₁
  let B : ℝ := 1 + |b₀| + |b₁|
  have hB : 0 < B := by dsimp only [B]; linarith [abs_nonneg b₀, abs_nonneg b₁]
  let η : ℝ := ε / (2 * B)
  have hη : 0 < η := div_pos hε (by linarith)
  have hCK : C / (K : ℝ) ≤ ε / 2 := by
    have h1 : 2 * C / ε < (K : ℝ) := by
      have hle : (K₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.le_add_right K₀ 2)
      linarith
    have h2 : 2 * C < (K : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    rw [div_le_iff₀ hKpos]
    have h3 : ε / 2 * (K : ℝ) = (K : ℝ) * ε / 2 := by ring
    linarith
  have hU₀K : (1 / 2 - U₀) / (K : ℝ) ≤ ε / 2 :=
    (div_le_div_of_nonneg_right (by dsimp only [C]; linarith [neg_le_abs U₀, abs_nonneg U₁]) hKpos.le).trans hCK
  have hU₁K : (1 / 2 - U₁) / (K : ℝ) ≤ ε / 2 :=
    (div_le_div_of_nonneg_right (by dsimp only [C]; linarith [neg_le_abs U₁, abs_nonneg U₀]) hKpos.le).trans hCK
  have hηB : η * B = ε / 2 := by
    dsimp only [η]
    rw [← div_div, div_mul_cancel₀ _ hB.ne']
  let q₀ : ℝ := 1 / (24 * (n : ℝ) * (K : ℝ))
  have hq₀_eq : (1 : ℝ) / (((2 * n : ℕ) : ℝ) * ((12 * K : ℕ) : ℝ)) = q₀ := by
    dsimp only [q₀]
    congr 1
    push_cast
    ring
  have hq₀_mul : ∀ U : ℝ, q₀ * (12 * (n : ℝ) + ((K : ℝ) - 1) * (24 * (n : ℝ)) * U) = U + (1 / 2 - U) / (K : ℝ) := by
    intro U
    have h24 : (24 * (n : ℝ) * (K : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hnpos.ne') hKpos.ne'
    apply mul_right_cancel₀ h24
    calc q₀ * (12 * (n : ℝ) + ((K : ℝ) - 1) * (24 * (n : ℝ)) * U) * (24 * (n : ℝ) * (K : ℝ))
        = (1 / (24 * (n : ℝ) * (K : ℝ)) * (24 * (n : ℝ) * (K : ℝ))) *
            (12 * (n : ℝ) + ((K : ℝ) - 1) * (24 * (n : ℝ)) * U) := by dsimp only [q₀]; ring
      _ = 12 * (n : ℝ) + ((K : ℝ) - 1) * (24 * (n : ℝ)) * U := by
            rw [div_mul_cancel₀ 1 h24, one_mul]
      _ = U * (24 * (n : ℝ) * (K : ℝ)) + (1 / 2 - U) * (24 * (n : ℝ)) := by ring
      _ = U * (24 * (n : ℝ) * (K : ℝ)) + ((1 / 2 - U) / (K : ℝ) * (K : ℝ)) * (24 * (n : ℝ)) := by
            rw [div_mul_cancel₀ _ hKpos.ne']
      _ = (U + (1 / 2 - U) / (K : ℝ)) * (24 * (n : ℝ) * (K : ℝ)) := by ring
  have hq₀b₀ : q₀ * b₀ = U₀ + (1 / 2 - U₀) / (K : ℝ) := hq₀_mul U₀
  have hq₀b₁ : q₀ * b₁ = U₁ + (1 / 2 - U₁) / (K : ℝ) := hq₀_mul U₁
  obtain ⟨L₁, hL₁⟩ := Metric.tendsto_atTop.mp (tendsto_copies hM hN) η hη
  refine ⟨max 4 L₁, ?_⟩
  intro L _ hL g hg
  have h4 : 4 ≤ L := le_trans (le_max_left 4 L₁) hL
  have hL1 : L₁ ≤ L := le_trans (le_max_right 4 L₁) hL
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  let N_L : ℝ := (((L - 1) / (2 * n) * ((L - 1) / (12 * K)) : ℕ) : ℝ)
  have hNL : 0 ≤ N_L := Nat.cast_nonneg _
  have hpatch : groundEnergy (pairHam (rectCoupling g (2 * n) (12 * K))) ≤ b₀ + b₁ * g := by
    calc groundEnergy (pairHam (rectCoupling g (2 * n) (12 * K)))
        ≤ 12 * (n : ℝ) * (1 + g) + ((K : ℝ) - 1) * (24 * (n : ℝ)) * (U₀ + g * U₁) :=
          patch_energy h hn hK hg
      _ = b₀ + b₁ * g := by dsimp only [b₀, b₁]; ring
  have hE : groundEnergy (hamiltonian L g) ≤ N_L * (b₀ + b₁ * g) :=
    (groundEnergy_torus_le h4 g hM hN).trans (mul_le_mul_of_nonneg_left hpatch hNL)
  let q : ℝ := N_L / (L : ℝ) ^ 2
  have hdist : |q - q₀| < η := by
    have hd := hL₁ L hL1
    rw [Real.dist_eq, hq₀_eq] at hd
    exact hd
  have hqb₀_err : (q - q₀) * b₀ ≤ ε / 2 := by
    calc (q - q₀) * b₀
        ≤ |(q - q₀) * b₀| := le_abs_self _
      _ = |q - q₀| * |b₀| := abs_mul _ _
      _ ≤ η * |b₀| := mul_le_mul_of_nonneg_right hdist.le (abs_nonneg b₀)
      _ ≤ η * B := mul_le_mul_of_nonneg_left (by dsimp only [B]; linarith [abs_nonneg b₁]) hη.le
      _ = ε / 2 := hηB
  have hqb₁_err : (q - q₀) * b₁ ≤ ε / 2 := by
    calc (q - q₀) * b₁
        ≤ |(q - q₀) * b₁| := le_abs_self _
      _ = |q - q₀| * |b₁| := abs_mul _ _
      _ ≤ η * |b₁| := mul_le_mul_of_nonneg_right hdist.le (abs_nonneg b₁)
      _ ≤ η * B := mul_le_mul_of_nonneg_left (by dsimp only [B]; linarith [abs_nonneg b₀]) hη.le
      _ = ε / 2 := hηB
  have hqb₀ : q * b₀ ≤ U₀ + ε := by
    have hsplit : q * b₀ = q₀ * b₀ + (q - q₀) * b₀ := by ring
    linarith
  have hqb₁ : q * b₁ ≤ U₁ + ε := by
    have hsplit : q * b₁ = q₀ * b₁ + (q - q₀) * b₁ := by ring
    linarith
  have hqb : q * (b₀ + b₁ * g) ≤ U₀ + U₁ * g + ε * (1 + g) := by
    have h1 : (q * b₁) * g ≤ (U₁ + ε) * g := mul_le_mul_of_nonneg_right hqb₁ hg
    have h2 : q * (b₀ + b₁ * g) = q * b₀ + (q * b₁) * g := by ring
    have h3 : U₀ + U₁ * g + ε * (1 + g) = (U₀ + ε) + (U₁ + ε) * g := by ring
    linarith
  have hLsq : (L : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hLpos.ne'
  have hNL_eq : N_L = q * (L : ℝ) ^ 2 := by
    dsimp only [q]
    exact (div_mul_cancel₀ N_L hLsq).symm
  calc groundEnergy (hamiltonian L g)
      ≤ N_L * (b₀ + b₁ * g) := hE
    _ = q * (b₀ + b₁ * g) * (L : ℝ) ^ 2 := by rw [hNL_eq]; ring
    _ ≤ (U₀ + U₁ * g + ε * (1 + g)) * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hqb (sq_nonneg (L : ℝ))

theorem IsEnergyCeiling.mono {e₀ e₁ f₀ f₁ : ℝ} (h : IsEnergyCeiling e₀ e₁) (h₀ : e₀ ≤ f₀) (h₁ : e₁ ≤ f₁) :
    IsEnergyCeiling f₀ f₁ := by
  intro ε hε
  obtain ⟨L₀, hL₀⟩ := h ε hε
  refine ⟨L₀, ?_⟩
  intro L _ hL g hg
  refine (hL₀ L hL g hg).trans ?_
  have h2 : e₁ * g ≤ f₁ * g := mul_le_mul_of_nonneg_right h₁ hg
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (L : ℝ))

/-- The proof of `theorem_energy_ceilings`, see `MainTheorems.lean`. -/
theorem theorem_energy_ceilings_proof :
    (RotatedStrip → IsEnergyCeiling (-0.6679209412) 0.4061558609) ∧
    (AveragedStrip → IsEnergyCeiling (-0.6679122292) 0.4061696555) ∧
    (NarrowStrip → IsEnergyCeiling (-0.6649709172) 0.3965521250) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold RotatedStrip at h
    exact (isEnergyCeiling_of_strip h (n := 899701) (by norm_num)).mono (by norm_num) (by norm_num)
  · unfold AveragedStrip at h
    exact (isEnergyCeiling_of_strip h (n := 110112) (by norm_num)).mono (by norm_num) (by norm_num)
  · unfold NarrowStrip at h
    exact (isEnergyCeiling_of_strip h (n := 200000) (by norm_num)).mono (by norm_num) (by norm_num)

end J1J2NeelLRO
