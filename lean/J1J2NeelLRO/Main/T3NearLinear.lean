-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Signs.Torus
public import J1J2NeelLRO.Signs.Packing

/-!
# Theorem 1.3 (1): the near-linear bound
-/

public section

open Matrix Finset Filter

namespace J1J2NeelLRO

private theorem rate_base_pos {p : ℕ} (hp : 2 ≤ p) : 0 < 4 * (9 * (p : ℝ) - 8) ^ 2 := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have : 0 < 9 * (p : ℝ) - 8 := by linarith
  positivity

open Classical in
/-- The constant of the rate for cores of `p` sites. -/
private noncomputable def rateConstant (p d : ℕ) : ℝ :=
  if h : 1 ≤ d ∧ 2 ≤ p then
    (exists_rate_constant p d h.1 (rate_base_pos h.2)).choose
  else 0

private theorem rateConstant_spec {p d : ℕ} (hd : 1 ≤ d) (hp : 2 ≤ p) : ∀ x δ y dens : ℝ, -1 ≤ x → 0 ≤ δ → 0 ≤ y →
    1 / (4 * (9 * (p : ℝ) - 8) ^ 2) ≤ dens →
    (∀ R : ℕ, 1 ≤ R → ∀ b : ℝ, b = (1 / 512) ^ d / ∏ j ∈ range d, ((R : ℝ) + j) →
      b / 4 * y - 16 / 3 * 16 ^ (p - 1) * (1 / 4) ^ R - 8 * (1 / 256) * δ / (dens * b) ≤ x) →
        -(rateConstant p d * δ * (1 + |Real.log δ|) ^ d) ≤ x := by
  have h : 1 ≤ d ∧ 2 ≤ p := ⟨hd, hp⟩
  unfold rateConstant
  rw [dif_pos h]
  exact (exists_rate_constant p d h.1 (rate_base_pos h.2)).choose_spec.2

/-- The proof of `theorem_1_3_near_linear_sign_loss`, see `MainTheorems.lean`. -/
theorem theorem_1_3_near_linear_sign_loss_proof : ∃ K : ℕ → ℕ → ℝ, ∀ (C : Finset (ℤ × ℤ)) (f : Conf C → Conf C) (d : ℕ),
    2 ≤ C.card → IsConnectedCore C → IsBalancedFlip f → 1 ≤ d → (∀ x, ExchangeReach d x (f x)) →
    ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → Set.InjOn (shift (0 : Site L)) C →
      (∃ T : Finset (Site L), IsPacking C (8 * (C.card - 1)) T ∧ L ^ 2 ≤ 4 * (9 * C.card - 8) ^ 2 * T.card) ∧
      ∀ ρ : Op (Site L), IsState ρ →
        (∀ T : Finset (Site L), T.Nonempty → IsPacking C (8 * (C.card - 1)) T →
          (∀ R : ℕ, 1 ≤ R → ∀ b : ℝ, b = (1 / 512) ^ d / ∏ j ∈ range d, ((R : ℝ) + j) →
            b / 4 * meanOver T ρ (activeOp f) - 16 / 3 * 16 ^ (C.card - 1) * (1 / 4) ^ R -
                8 * (1 / 256) * energyDefect ρ / (T.card / (L : ℝ) ^ 2 * b) ≤
              meanOver T ρ (flipOp f)) ∧
          (L ^ 2 ≤ 4 * (9 * C.card - 8) ^ 2 * T.card →
            -(K C.card d * energyDefect ρ * (1 + |Real.log (energyDefect ρ)|) ^ d) ≤ meanOver T ρ (flipOp f))) ∧
        -(K C.card d * energyDefect ρ * (1 + |Real.log (energyDefect ρ)|) ^ d) ≤ meanOver univ ρ (flipOp f) := by
  refine ⟨rateConstant, ?_⟩
  intro C f d hp hconn hf hd hreach L _ hL h4 hC
  have hC0 : C.Nonempty := Finset.card_pos.mp (by omega)
  have hcard : C.card + 8 * (C.card - 1) = 9 * C.card - 8 := by omega
  have hpacking : ∃ T : Finset (Site L), T.Nonempty ∧ IsPacking C (8 * (C.card - 1)) T ∧ L ^ 2 ≤ 4 * (9 * C.card - 8) ^ 2 * T.card := by
    have h := exists_packing (L := L) hC0 hconn (8 * (C.card - 1))
    rwa [hcard] at h
  have hLr : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    positivity
  have hB : (0 : ℝ) < 9 * (C.card : ℝ) - 8 := by
    have : (2 : ℝ) ≤ C.card := by exact_mod_cast hp
    linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨T, -, h1, h2⟩ := hpacking
    exact ⟨T, h1, h2⟩
  intro ρ hρ
  -- the bound (4.3) and its consequence for a dense packing
  have hb : ∀ T : Finset (Site L), T.Nonempty → IsPacking C (8 * (C.card - 1)) T →
      ∀ R : ℕ, 1 ≤ R → ∀ b : ℝ, b = (1 / 512) ^ d / ∏ j ∈ range d, ((R : ℝ) + j) →
        b / 4 * meanOver T ρ (activeOp f) - 16 / 3 * 16 ^ (C.card - 1) * (1 / 4) ^ R -
            8 * (1 / 256) * energyDefect ρ / (T.card / (L : ℝ) ^ 2 * b) ≤ meanOver T ρ (flipOp f) :=
    fun T hT hpack R hR b hbR => sign_bound_connected hL h4 hp hC hconn hf hd hreach hρ hT hpack hR hbR
  have hc : ∀ T : Finset (Site L), T.Nonempty → IsPacking C (8 * (C.card - 1)) T → L ^ 2 ≤ 4 * (9 * C.card - 8) ^ 2 * T.card →
      -(rateConstant C.card d * energyDefect ρ * (1 + |Real.log (energyDefect ρ)|) ^ d) ≤ meanOver T ρ (flipOp f) := by
    intro T hT hpack hdens
    obtain ⟨h1, h2, -⟩ := abs_meanOver_flipOp_le hC hf hρ hT
    refine rateConstant_spec hd hp _ _ _ (T.card / (L : ℝ) ^ 2) (abs_le.mp h1).1 (energyDefect_nonneg hρ) h2 ?_ (hb T hT hpack)
    rw [div_le_div_iff₀ (by positivity) hLr, one_mul]
    have h3 : ((L ^ 2 : ℕ) : ℝ) ≤ ((4 * (9 * C.card - 8) ^ 2 * T.card : ℕ) : ℝ) := by exact_mod_cast hdens
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega)] at h3
    push_cast at h3
    linarith
  refine ⟨fun T hT hpack => ⟨hb T hT hpack, hc T hT hpack⟩, ?_⟩
  obtain ⟨T, hT, hpack, hdens⟩ := hpacking
  rw [meanOver_univ_eq hT]
  have h1 : ∀ s : Site L, -(rateConstant C.card d * energyDefect ρ * (1 + |Real.log (energyDefect ρ)|) ^ d) ≤
      meanOver (T.map (Equiv.addRight s).toEmbedding) ρ (flipOp f) := fun s =>
    hc _ (hT.map) (hpack.translate s) (by rwa [Finset.card_map])
  have hcardL : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by simp [Site, ZMod.card, sq]
  have h2 := Finset.sum_le_sum fun s (_ : s ∈ (univ : Finset (Site L))) => h1 s
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardL] at h2
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hLr, mul_comm]
  exact h2

end J1J2NeelLRO
