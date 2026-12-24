-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Signs.Average
public import J1J2NeelLRO.Main.T1Unique
public import J1J2NeelLRO.Main.T2Moments
public import J1J2NeelLRO.Spin.LowestSector
public import J1J2NeelLRO.Strip.Exchange
public import J1J2NeelLRO.Witness.Null
import all J1J2NeelLRO.Spin.LowestSector
import all J1J2NeelLRO.Signs.Gauge
import all J1J2NeelLRO.Signs.Average
import all J1J2NeelLRO.Witness.Null

/-!
# The probabilities in a singlet state
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace J1J2NeelLRO

/-! ### One step of the weight -/

/-- Let `S` map the range of the projection `P` into the range of the projection `Q`, injectively because of `S^* S P = S S^* P + c P` with `c ≥ 1`. Then a state that
commutes with `S`, `S^*` and `P` has at most the probability of `Q` on `P`. -/
private theorem trace_le_of_step {n : Type*} [Fintype n] [DecidableEq n] {S P Q σ : Matrix n n ℂ} (hP : Pᴴ = P) (hPP : P * P = P)
    (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) (hQSP : Q * (S * P) = S * P) (h2 : Sᴴ * σ = σ * Sᴴ) (h3 : P * σ = σ * P)
    {c : ℝ} (hc : 1 ≤ c) (hSS : Sᴴ * S * P = S * Sᴴ * P + (c : ℂ) • P) (hσ : σ.PosSemidef) : (σ * P).trace.re ≤ (σ * Q).trace.re := by
  obtain ⟨T, hT⟩ : ∃ T, T = S * P := ⟨_, rfl⟩
  rw [← hT] at hQSP
  have hTh : Tᴴ = P * Sᴴ := by rw [hT, Matrix.conjTranspose_mul, hP]
  have hTP : T * P = T := by rw [hT, Matrix.mul_assoc, hPP]
  obtain ⟨B, hB⟩ : ∃ B, B = Tᴴ * T + (1 - P) := ⟨_, rfl⟩
  have hPpsd : P.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [hP, hPP] at h
  have hBpos : B.PosDef := by
    have h1 : B = 1 + ((Sᴴ * P)ᴴ * (Sᴴ * P) + ((c - 1 : ℝ) : ℂ) • P) := by
      have h4 : Tᴴ * T = P * (Sᴴ * S * P) := by rw [hTh, hT]; simp only [Matrix.mul_assoc]
      rw [hB, h4, hSS, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP, Matrix.mul_add, Matrix.mul_smul, hPP]
      simp only [Matrix.mul_assoc]
      push_cast
      module
    rw [h1]
    exact Matrix.PosDef.one.add_posSemidef ((Matrix.posSemidef_conjTranspose_mul_self _).add
      (hPpsd.smul (Complex.zero_le_real.mpr (by linarith))))
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hBpos.isUnit
  have hB1 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hdet
  have hB2 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hdet
  have hBi : (B⁻¹)ᴴ = B⁻¹ := hBpos.isHermitian.inv.eq
  have hAP : Tᴴ * T * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, hTP, sub_self]
  have hPA : (1 - P) * (Tᴴ * T) = 0 := by
    rw [hTh, Matrix.sub_mul, Matrix.one_mul]
    simp only [← Matrix.mul_assoc]
    rw [hPP, sub_self]
  have hPc : (1 - P) * (1 - P) = 1 - P := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
  have e1 : B⁻¹ * (1 - P) = 1 - P := by
    have h : B * (1 - P) = 1 - P := by rw [hB, Matrix.add_mul, hAP, hPc, zero_add]
    calc B⁻¹ * (1 - P) = B⁻¹ * (B * (1 - P)) := by rw [h]
      _ = 1 - P := by rw [← Matrix.mul_assoc, hB2, Matrix.one_mul]
  have e2 : (1 - P) * B⁻¹ = 1 - P := by
    have h : (1 - P) * B = 1 - P := by rw [hB, Matrix.mul_add, hPA, hPc, zero_add]
    calc (1 - P) * B⁻¹ = (1 - P) * B * B⁻¹ := by rw [h]
      _ = 1 - P := by rw [Matrix.mul_assoc, hB1, Matrix.mul_one]
  have hA : Tᴴ * T = B - (1 - P) := by rw [hB, add_sub_cancel_right]
  have hTz : T * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hTP, sub_self]
  obtain ⟨R, hR⟩ : ∃ R, R = T * B⁻¹ * Tᴴ := ⟨_, rfl⟩
  have hRh : Rᴴ = R := by
    rw [hR, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hBi, Matrix.mul_assoc]
  have hRR : R * R = R := by
    calc R * R = T * (B⁻¹ * (Tᴴ * T) * B⁻¹) * Tᴴ := by rw [hR]; simp only [Matrix.mul_assoc]
      _ = T * (B⁻¹ - (1 - P)) * Tᴴ := by rw [hA, Matrix.mul_sub, hB2, e1, Matrix.sub_mul, Matrix.one_mul, e2]
      _ = R := by rw [Matrix.mul_sub, hTz, sub_zero, ← hR]
  have hQR : Q * R = R := by rw [hR, Matrix.mul_assoc T, ← Matrix.mul_assoc Q, hQSP]
  have hRQ : R * Q = R := by
    have h := congrArg Matrix.conjTranspose hQR
    rwa [Matrix.conjTranspose_mul, hQ, hRh] at h
  have hpsd : (Q - R).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (Q - R)
    have h4 : (Q - R)ᴴ * (Q - R) = Q - R := by
      rw [Matrix.conjTranspose_sub, hQ, hRh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQQ, hQR, hRQ, hRR, sub_self, sub_zero]
    rwa [h4] at h
  have htr : (σ * R).trace = (σ * P).trace := by
    have h4 : Tᴴ * σ = σ * Tᴴ := by rw [hTh, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h3, Matrix.mul_assoc]
    calc (σ * R).trace = (σ * (T * B⁻¹) * Tᴴ).trace := by rw [hR]; simp only [Matrix.mul_assoc]
      _ = (Tᴴ * σ * (T * B⁻¹)).trace := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      _ = (σ * (Tᴴ * T * B⁻¹)).trace := by rw [h4]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA, Matrix.sub_mul, hB1, e2, sub_sub_cancel]
  rw [← htr]
  exact trace_mul_mono hσ hpsd

/-- The projection onto the configurations with `k` up spins. -/
private def weightP (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) : Op V := Matrix.diagonal fun x => if upCount x = k then 1 else 0

private theorem weightP_star {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) : (weightP V k)ᴴ = weightP V k := by
  rw [weightP, Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split_ifs <;> simp

private theorem weightP_sq {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) : weightP V k * weightP V k = weightP V k := by
  rw [weightP, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> simp

private theorem weightP_commute {V : Type} [Fintype V] [DecidableEq V] {σ : Op V} (hc : totalSpin 2 * σ = σ * totalSpin 2) (k : ℕ) :
    weightP V k * σ = σ * weightP V k := by
  ext x y
  rw [weightP, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : upCount x = upCount y
  · rw [h, mul_comm]
  · rw [eq_zero_of_commute_totalSpin_two hc h, mul_zero, zero_mul]

private theorem totalSpin_two_mul_weightP {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) :
    totalSpin 2 * weightP V k = ((k : ℂ) - (Fintype.card V : ℂ) / 2) • weightP V k := by
  ext x y
  rw [weightP, Matrix.mul_diagonal, totalSpin_two_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases h : x = y
  · subst h
    by_cases hk : upCount x = k
    · simp [hk]
    · simp [hk]
  · simp [h]

private theorem upCount_of_ne_zero {V : Type} [Fintype V] [DecidableEq V] {A : Op V} {e : ℂ}
    (h : totalSpin 2 * A = A * totalSpin 2 + e • A) {x y : Conf V} (hA : A x y ≠ 0) : (upCount x : ℂ) = upCount y + e := by
  have h1 := congrFun (congrFun h x) y
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single x, Finset.sum_eq_single y] at h1
  · rw [totalSpin_two_apply, totalSpin_two_apply, if_pos rfl, if_pos rfl, smul_eq_mul] at h1
    have h2 : ((upCount x : ℂ) - (upCount y + e)) * A x y = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hA)
  · intro z _ hz; rw [totalSpin_two_apply, if_neg hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz; rw [totalSpin_two_apply, if_neg (Ne.symm hz), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem weightP_mul_step {V : Type} [Fintype V] [DecidableEq V] {A : Op V} {k k' : ℕ}
    (h : ∀ x y, A x y ≠ 0 → upCount y = k → upCount x = k') : weightP V k' * (A * weightP V k) = A * weightP V k := by
  ext x y
  rw [weightP, Matrix.diagonal_mul, weightP, Matrix.mul_diagonal]
  by_cases hA : A x y = 0
  · simp [hA]
  · by_cases hy : upCount y = k
    · rw [if_pos (h x y hA hy), one_mul]
    · simp [hy]

private theorem trace_mul_weightP {V : Type} [Fintype V] [DecidableEq V] (σ : Op V) (k : ℕ) :
    (σ * weightP V k).trace.re = ∑ x, if upCount x = k then (σ x x).re else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, weightP, Matrix.mul_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

/-- **The middle sector.** In a state of four spins that commutes with the total spin, the probability of two spins up is at least `1/5`. For a state that commutes with the total spin the eigenspaces are
invariant under `S^±`; for `s ≥ 1` the operator `S^-` is injective on the vectors of weight `s` (`‖S^- v‖^2 = ‖S^+ v‖^2 + 2 s ‖v‖^2`), so in each eigenspace the weight `s - 1` has at least the dimension of the weight `s`.
So the probability of the weight `0` is the largest of the five. -/
theorem middle_sector_probability {V : Type} [Fintype V] [DecidableEq V] (hV : Fintype.card V = 4) {σ : Op V} (hσ : IsState σ)
    (hc : ∀ a, totalSpin a * σ = σ * totalSpin a) : 1 / 5 ≤ ∑ x : Conf V, if upCount x = 2 then (σ x x).re else 0 := by
  set p : ℕ → ℝ := fun k => ∑ x : Conf V, if upCount x = k then (σ x x).re else 0 with hp
  have hcomm := weightP_commute (hc 2)
  have hdown : ∀ k, 3 ≤ k → p k ≤ p (k - 1) := by
    intro k hk
    have hc' : (1 : ℝ) ≤ 2 * k - 4 := by have : (3 : ℝ) ≤ k := by exact_mod_cast hk
                                         linarith
    have h := trace_le_of_step (S := spinMinus) (P := weightP V k) (Q := weightP V (k - 1)) (σ := σ) (weightP_star k) (weightP_sq k)
      (weightP_star _) (weightP_sq _) (weightP_mul_step fun x y hA hy => by
        have h1 := upCount_of_ne_zero (e := -1) (by rw [totalSpin_two_mul_spinMinus, neg_one_smul, sub_eq_add_neg]) hA
        have h2 : (upCount x : ℂ) + 1 = upCount y := by rw [h1]; ring
        have h3 : upCount x + 1 = upCount y := by exact_mod_cast h2
        omega) (by rw [spinMinus_conjTranspose]; exact spinPlus_commute hc) (hcomm k) hc' (by
        rw [spinMinus_conjTranspose, eq_add_of_sub_eq spinPlus_mul_spinMinus_sub, Matrix.add_mul, Matrix.smul_mul, totalSpin_two_mul_weightP, hV, smul_smul,
          add_comm]
        congr 2
        push_cast; ring) hσ.1
    rwa [trace_mul_weightP, trace_mul_weightP] at h
  have hup : ∀ k, k ≤ 1 → p k ≤ p (k + 1) := by
    intro k hk
    have hc' : (1 : ℝ) ≤ 4 - 2 * k := by have : (k : ℝ) ≤ 1 := by exact_mod_cast hk
                                         linarith
    have h := trace_le_of_step (S := spinPlus) (P := weightP V k) (Q := weightP V (k + 1)) (σ := σ) (weightP_star k) (weightP_sq k)
      (weightP_star _) (weightP_sq _) (weightP_mul_step fun x y hA hy => by
        have h1 := upCount_of_ne_zero (e := 1) (by rw [totalSpin_two_mul_spinPlus, one_smul]) hA
        have h3 : upCount x = upCount y + 1 := by exact_mod_cast h1
        omega) (by rw [spinPlus_conjTranspose]; exact spinMinus_commute hc) (hcomm k) hc' (by
        have h1 : spinMinus (V := V) * spinPlus = spinPlus * spinMinus - (2 : ℂ) • totalSpin 2 := by rw [← spinPlus_mul_spinMinus_sub]; abel
        rw [spinPlus_conjTranspose, h1, Matrix.sub_mul, Matrix.smul_mul, totalSpin_two_mul_weightP, hV, smul_smul, sub_eq_add_neg, ← neg_smul]
        congr 2
        push_cast; ring) hσ.1
    rwa [trace_mul_weightP, trace_mul_weightP] at h
  have hsum : ∑ k ∈ range 5, p k = 1 := by
    rw [hp, Finset.sum_comm]
    have h1 : ∀ x : Conf V, (∑ k ∈ range 5, if upCount x = k then (σ x x).re else 0) = (σ x x).re := by
      intro x
      rw [Finset.sum_ite_eq, if_pos]
      have : upCount x ≤ Fintype.card V := Finset.card_le_univ _
      rw [hV] at this
      exact Finset.mem_range.mpr (by omega)
    simp only [h1]
    rw [← Complex.re_sum]
    exact (congrArg Complex.re hσ.2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  have h43 := hdown 4 (by norm_num)
  have h32 := hdown 3 (by norm_num)
  have h01 := hup 0 (by norm_num)
  have h12 := hup 1 (by norm_num)
  norm_num at h43 h32 h01 h12
  change 1 / 5 ≤ p 2
  linarith

variable {L : ℕ} [NeZero L] {g : ℝ}

theorem groundState_isState (L : ℕ) [NeZero L] (g : ℝ) : IsState (groundState L g) := by
  have hH := hamiltonian_isHermitian (L := L) g
  have hpos : (0 : ℝ) < Module.finrank ℂ (groundSpace (hamiltonian L g)) := by exact_mod_cast finrank_groundSpace_pos hH
  have htr : (groundProj (hamiltonian L g)).trace = ((Module.finrank ℂ (groundSpace (hamiltonian L g)) : ℝ) : ℂ) := by
    rw [trace_groundProj hH]; norm_num
  constructor
  · rw [groundState, htr, ← Complex.ofReal_inv]
    exact (groundProj_posSemidef hH).smul (Complex.zero_le_real.mpr (by positivity))
  · rw [groundState, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀]
    rw [htr]
    exact_mod_cast hpos.ne'

theorem groundState_eigen (L : ℕ) [NeZero L] (g : ℝ) : hamiltonian L g * groundState L g = (groundEnergy (hamiltonian L g) : ℂ) • groundState L g := by
  rw [groundState, Matrix.mul_smul, mul_groundProj (hamiltonian_isHermitian g), smul_comm]

/-! ### Reduced density matrices -/

private theorem trace_groundState_mul (B : Op (Site L)) : (groundState L g * B).trace = groundMean (hamiltonian L g) B := by
  rw [groundState, groundMean, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem totalSpin_mul_groundState (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) (a : Fin 3) :
    totalSpin a * groundState L g = 0 := by
  have h2 : totalSpin a * groundProj (hamiltonian L g) = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    simpa using (theorem_1_1_unique_ground_state_proof hL h4 hg hg').2.1 _ (groundProj_mulVec_mem (hamiltonian_isHermitian g) v) a
  rw [groundState, Matrix.mul_smul, h2, smul_zero]

/-- The reduced density matrix on the image of `φ`. -/
private noncomputable def reducedOn {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] (φ : A → V) (ρ : Op V) : Op A :=
  fun x y => (ρ * embed φ (Matrix.single y x 1)).trace

private theorem trace_reducedOn_mul {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] (φ : A → V) (ρ : Op V) (b : Op A) :
    (reducedOn φ ρ * b).trace = (ρ * embed φ b).trace := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single b]
  simp only [embed_sum, Finset.mul_sum, Matrix.trace_sum]
  rw [Finset.sum_comm]
  have hl : (reducedOn φ ρ * b).trace = ∑ x, ∑ y, reducedOn φ ρ x y * b y x := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [hl]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have h : Matrix.single y x (b y x) = b y x • Matrix.single y x (1 : ℂ) := by rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h, embed_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, reducedOn, mul_comm]

private theorem reducedOn_isState {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] {φ : A → V} (hφ : Function.Injective φ)
    {ρ : Op V} (hρ : IsState ρ) : IsState (reducedOn φ ρ) := by
  constructor
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · ext x y
      rw [Matrix.conjTranspose_apply, reducedOn, reducedOn, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.1.isHermitian.eq,
        embed_conjTranspose, Matrix.conjTranspose_single, star_one, Matrix.trace_mul_comm]
    · have h : star v ⬝ᵥ reducedOn φ ρ *ᵥ v = (reducedOn φ ρ * Matrix.vecMulVec v (star v)).trace := by
        rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
      rw [h, trace_reducedOn_mul]
      exact trace_mul_nonneg hρ.1 (embed_posSemidef hφ (Matrix.posSemidef_vecMulVec_self_star v))
  · have h := trace_reducedOn_mul φ ρ 1
    rwa [Matrix.mul_one, embed_one, Matrix.mul_one, hρ.2] at h

private theorem reducedOn_commute {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] {φ : A → V} (hφ : Function.Injective φ)
    {ρ : Op V} {a : Fin 3} (h : totalSpin a * ρ = ρ * totalSpin a) : totalSpin a * reducedOn φ ρ = reducedOn φ ρ * totalSpin a := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro b
  have h1 : (reducedOn φ ρ * (totalSpin a * b - b * totalSpin a)).trace = 0 := by
    rw [trace_reducedOn_mul, embed_totalSpin_commutator hφ, Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, ← h, sub_eq_zero,
      Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero] at h1
  calc (totalSpin a * reducedOn φ ρ * b).trace = (reducedOn φ ρ * (b * totalSpin a)).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← h1, Matrix.mul_assoc]

/-- The gauge does not change diagonal operators. -/
private theorem gauge_of_diagonal {B : Op (Site L)} (h : ∀ x y, x ≠ y → B x y = 0) : gauge B = B := by
  ext x y
  rw [gauge]
  by_cases hxy : x = y
  · subst hxy
    rw [gaugeSign_sq, Complex.ofReal_one, one_mul]
  · rw [h x y hxy, mul_zero]

private theorem place_of_diagonal {C : Finset (ℤ × ℤ)} {b : Op C} (h : ∀ x y, x ≠ y → b x y = 0) (t : Site L) (x y : Conf (Site L)) (hxy : x ≠ y) :
    place b t x y = 0 := by
  unfold place
  by_cases h1 : ∀ j, (∀ c ∈ C, j ≠ shift t c) → x j = y j
  · rw [if_pos h1]
    refine h _ _ fun h2 => hxy (funext fun j => ?_)
    by_cases h3 : ∀ c ∈ C, j ≠ shift t c
    · exact h1 j h3
    · push Not at h3
      obtain ⟨c, hc, rfl⟩ := h3
      exact congrFun h2 ⟨c, hc⟩
  · rw [if_neg h1]

private theorem shift_injective_of {C : Finset (ℤ × ℤ)} (hC : Set.InjOn (shift (0 : Site L)) C) (t : Site L) :
    Function.Injective fun c : C => shift t (c : ℤ × ℤ) := fun c d h => Subtype.ext (shift_injOn hC t c.2 d.2 h)

private theorem le_meanOver_univ {C : Finset (ℤ × ℤ)} (ρ : Op (Site L)) (b : Op C) {c : ℝ} (h : ∀ t, c ≤ (ρ * gauge (place b t)).trace.re) :
    c ≤ meanOver univ ρ b := by
  have hcard : (0 : ℝ) < (univ : Finset (Site L)).card := by exact_mod_cast Finset.card_pos.mpr Finset.univ_nonempty
  rw [meanOver, one_div, ← div_eq_inv_mul, le_div_iff₀ hcard, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun t _ => h t

/-- A core of four sites in the ground state: the sum of the mean probabilities of the configurations with two spins up is at least `1/5`. The reduced density matrix of a singlet commutes with the
total spin of the core, and the gauge does not change the diagonal entries. -/
theorem sum_meanProb_middle (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) {C : Finset (ℤ × ℤ)} (hC : Set.InjOn (shift (0 : Site L)) C) (hp : C.card = 4) :
    1 / 5 ≤ ∑ x : Conf C, if upCount x = 2 then meanProb C (groundState L g) x else 0 := by
  have hρ := groundState_isState L g
  have hdiag : ∀ x : Conf C, ∀ u v : Conf C, u ≠ v → (Matrix.single x x (1 : ℂ)) u v = 0 := by
    intro x u v huv
    rw [Matrix.single_apply, if_neg]
    rintro ⟨h1, h2⟩
    exact huv (h1.symm.trans h2)
  have hent : ∀ (x : Conf C) (t : Site L), (groundState L g * gauge (place (Matrix.single x x 1) t)).trace =
      reducedOn (fun c : C => shift t (c : ℤ × ℤ)) (groundState L g) x x := by
    intro x t
    rw [gauge_of_diagonal (place_of_diagonal (hdiag x) t), place_eq_embed]
    rfl
  have hcard : Fintype.card C = 4 := by rw [Fintype.card_coe, hp]
  have hloc : ∀ t : Site L, 1 / 5 ≤ ∑ x : Conf C, if upCount x = 2 then (groundState L g * gauge (place (Matrix.single x x 1) t)).trace.re else 0 := by
    intro t
    simp only [hent]
    refine middle_sector_probability hcard (reducedOn_isState (shift_injective_of hC t) hρ) fun a => reducedOn_commute (shift_injective_of hC t) ?_
    have h1 := totalSpin_mul_groundState hL h4 hg hg' a
    have h2 := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, (totalSpin_isHermitian a).eq, hρ.1.isHermitian.eq, Matrix.conjTranspose_zero] at h2
    rw [h1, h2]
  have hcardL : (0 : ℝ) < (univ : Finset (Site L)).card := by exact_mod_cast Finset.card_pos.mpr Finset.univ_nonempty
  have hsum : (∑ x : Conf C, if upCount x = 2 then meanProb C (groundState L g) x else 0) =
      (1 / ((univ : Finset (Site L)).card : ℝ)) * ∑ t : Site L, ∑ x : Conf C,
        if upCount x = 2 then (groundState L g * gauge (place (Matrix.single x x 1) t)).trace.re else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rfl
    · simp
  rw [hsum, one_div (((univ : Finset (Site L)).card : ℝ)), ← div_eq_inv_mul, le_div_iff₀ hcardL, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun t _ => hloc t

/-- Two sites in the ground state have opposite spins with the probability at least `1/3`: `P = 1/2 - 2 S^z S^z`, and the mean of `S_i^z S_j^z` is a third of the one of `S_i · S_j ≤ 1/4`. -/
theorem meanOver_pairFlip_active (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) {u : ℤ × ℤ} (hu : shift (0 : Site L) (0, 0) ≠ shift 0 u) :
    1 / 3 ≤ meanOver univ (groundState L g) (activeOp (pairFlip u)) := by
  have hH := hamiltonian_isHermitian (L := L) g
  have hu0 : ((0, 0) : ℤ × ℤ) ≠ u := fun h => hu (by rw [← h])
  set c0 : ({(0, 0), u} : Finset (ℤ × ℤ)) := ⟨(0, 0), by simp⟩ with hc0
  set cu : ({(0, 0), u} : Finset (ℤ × ℤ)) := ⟨u, by simp⟩ with hcu
  have hcne : c0 ≠ cu := fun h => hu0 (congrArg Subtype.val h)
  -- the active configurations have opposite spins
  have hact : ∀ x : Conf ({(0, 0), u} : Finset (ℤ × ℤ)), pairFlip u x ≠ x ↔ x c0 ≠ x cu := by
    intro x
    have hdef : pairFlip u x = x ∘ Equiv.swap c0 cu := rfl
    rw [hdef]
    constructor
    · intro h hx
      apply h
      funext c
      by_cases h1 : c = c0
      · simp [h1, hx]
      · by_cases h2 : c = cu
        · simp [h2, hx]
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · intro h hx
      have := congrFun hx c0
      simp at this
      exact h this.symm
  have hop : activeOp (pairFlip u) = (1 / 2 : ℂ) • 1 - (2 : ℂ) • (spin 2 c0 * spin 2 cu) := by
    ext x y
    have hsp : (spin 2 c0 * spin 2 cu : Op ({(0, 0), u} : Finset (ℤ × ℤ))) x y =
        if x = y then ((if x c0 = true then (1 : ℂ) else 0) - 1 / 2) * ((if x cu = true then (1 : ℂ) else 0) - 1 / 2) else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · rw [spin_two_apply, spin_two_apply, if_pos rfl]
        split_ifs <;> simp
      · intro z _ hz; rw [spin_two_apply, if_neg (Ne.symm hz), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, hsp, activeOp, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [hact, true_and, if_true]
      cases h1 : x c0 <;> cases h2 : x cu <;> simp <;> norm_num
    · simp [hxy]
  refine le_meanOver_univ _ _ fun t => ?_
  have hdiag : ∀ x y : Conf ({(0, 0), u} : Finset (ℤ × ℤ)), x ≠ y → activeOp (pairFlip u) x y = 0 := fun x y h => if_neg fun h' => h h'.1
  have hinj : Function.Injective fun c : ({(0, 0), u} : Finset (ℤ × ℤ)) => shift t (c : ℤ × ℤ) := by
    refine shift_injective_of (L := L) ?_ t
    intro c hc d hd h
    have hc' : c = (0, 0) ∨ c = u := by simpa using hc
    have hd' : d = (0, 0) ∨ d = u := by simpa using hd
    rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
    · rfl
    · exact absurd h hu
    · exact absurd h.symm hu
    · rfl
  rw [gauge_of_diagonal (place_of_diagonal hdiag t), place_eq_embed, hop, embed_sub, embed_smul, embed_smul, embed_one, ← embed_mul hinj, embed_spin hinj,
    embed_spin hinj, trace_groundState_mul, Moments.groundMean_sub, Moments.groundMean_smul, Moments.groundMean_smul, groundMean_one hH]
  have hne : shift t ((c0 : ({(0, 0), u} : Finset (ℤ × ℤ))) : ℤ × ℤ) ≠ shift t (cu : ℤ × ℤ) := fun h => hcne (hinj h)
  have h1 := Moments.groundMean_exchange_le g hne
  rw [Moments.groundMean_exchange, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul] at h1
  rw [show (1 / 2 : ℂ) * 1 = ((1 / 2 : ℝ) : ℂ) by norm_num, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  linarith

/-- A central spin and four others: `S_0 · (S_1 + … + S_4) ≥ -3/2` in every state. -/
private theorem star_lower {V : Type} [Fintype V] [DecidableEq V] {ρ : Op V} (hρ : IsState ρ) {c : V} {v : Fin 4 → V} (hv : Function.Injective v)
    (h0 : ∀ k, v k ≠ c) : -(3 / 2) ≤ (ρ * ∑ k, exchange c (v k)).trace.re := by
  set X : Op V := ∑ k, exchange c (v k) with hX
  have hXh : Xᴴ = X := by
    rw [hX, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => (exchange_isHermitian c (v k)).eq
  set x : ℝ := (ρ * X).trace.re with hx
  have h1 : 0 ≤ (ρ * ((X - (x : ℂ) • 1)ᴴ * (X - (x : ℂ) • 1))).trace.re :=
    (Complex.nonneg_iff.mp (trace_mul_nonneg hρ.1 (Matrix.posSemidef_conjTranspose_mul_self _))).1
  have h2 : (X - (x : ℂ) • 1)ᴴ * (X - (x : ℂ) • 1) = X * X - ((2 * x : ℝ) : ℂ) • X + ((x ^ 2 : ℝ) : ℂ) • 1 := by
    have h3 : ((x : ℂ) • (1 : Op V))ᴴ = (x : ℂ) • 1 := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; congr 1; exact Complex.conj_ofReal x
    rw [Matrix.conjTranspose_sub, hXh, h3]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
    push_cast
    module
  have hself : ∀ i : V, (exchange i i : Op V) = (3 / 4 : ℂ) • 1 := by
    intro i
    simp only [exchange, spin_sq, Fin.sum_univ_three]
    module
  have h4 : (ρ * ∑ k, ∑ l, exchange (v k) (v l)).trace.re ≤ 6 := by
    simp only [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    calc _ ≤ ∑ k : Fin 4, ∑ l : Fin 4, (if l = k then (3 / 4 : ℝ) else 1 / 4) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          split_ifs with h
          · rw [h, hself, hρ.trace_mul_smul_one]; norm_num
          · exact (bond_bounds hρ fun h' => h (hv h').symm).2
      _ = 6 := by simp only [Fin.sum_univ_four]; norm_num [Fin.ext_iff]
  rw [h2, Moments.central_sq hv h0, ← hX, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_sub, hρ.trace_mul_smul_one, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num] at h1
  simp only [smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at h1
  nlinarith

/-- **(4.2).** Every ground state of `H_L(g)` has the energy defect `δ ≤ 5 g / 4`, because `-3 N/4 ≤ V_L ≤ N/2`: `2 V_L` is a sum of central spins times the sum of their four diagonal neighbors. -/
theorem energyDefect_groundState_le (h4 : 4 ≤ L) (hg : 0 ≤ g) {ρ : Op (Site L)} (hρ : IsState ρ)
    (hE : hamiltonian L g * ρ = (groundEnergy (hamiltonian L g) : ℂ) • ρ) : energyDefect ρ ≤ 5 / 4 * g := by
  haveI : Fact (1 < L) := ⟨by omega⟩
  haveI : Fact (2 < L) := ⟨by omega⟩
  have hLr : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    positivity
  have hcard : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by simp [Site, ZMod.card, sq]
  have hH0 := hamiltonian_isHermitian (L := L) 0
  have hH := hamiltonian_isHermitian (L := L) g
  set W : Op (Site L) := ∑ i : Site L, (exchange i (i + (1, 1)) + exchange i (i + (1, -1))) with hW
  have hHg : hamiltonian L g = hamiltonian L 0 + (g : ℂ) • W := by
    simp only [hamiltonian, hW]
    push_cast
    module
  have h1ne : (1 : ZMod L) ≠ 0 := one_ne_zero
  have h2ne : (1 : ZMod L) + 1 ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod L) = 0 := by push_cast; rw [← h]; ring
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
  have hne : ∀ (i : Site L) (y : ZMod L), i ≠ i + (1, y) := by
    intro i y h
    have := congrArg Prod.fst h
    simp at this
  -- the ground state of `g = 0` as a trial state
  have h1 : groundEnergy (hamiltonian L g) ≤ groundEnergy (hamiltonian L 0) + g * ((L : ℝ) ^ 2 / 2) := by
    have hs := groundState_isState L 0
    have h2 := groundEnergy_le_trace hH hs
    have h3 : (groundState L 0 * hamiltonian L 0).trace = (groundEnergy (hamiltonian L 0) : ℂ) := by
      rw [Matrix.trace_mul_comm, groundState_eigen, Matrix.trace_smul, hs.2, smul_eq_mul, mul_one]
    have h4 : (groundState L 0 * W).trace.re ≤ (L : ℝ) ^ 2 / 2 := by
      rw [hW, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      calc _ ≤ ∑ _i : Site L, (1 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
            have := (bond_bounds hs (hne i 1)).2
            have := (bond_bounds hs (hne i (-1))).2
            linarith
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
    rw [hHg, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, h3, smul_eq_mul, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, ← hHg] at h2
    have := mul_le_mul_of_nonneg_left h4 hg
    linarith
  -- the diagonal bonds in the state `ρ`
  have h5 : -(3 / 4 * (L : ℝ) ^ 2) ≤ (ρ * W).trace.re := by
    set F : Site L → Site L → ℝ := fun i d => (ρ * exchange i (i + d)).trace.re with hF
    have hWF : (ρ * W).trace.re = ∑ i, (F i (1, 1) + F i (1, -1)) := by
      rw [hW, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    have hshift : ∀ d : Site L, ∑ i, F i (-d) = ∑ i, F i d := by
      intro d
      refine Fintype.sum_equiv (Equiv.addRight (-d)) _ _ fun i => ?_
      simp only [hF, Equiv.coe_addRight, neg_add_cancel_right]
      rw [exchange_comm]
    have hstar : ∀ i : Site L, -(3 / 2) ≤ F i (1, 1) + F i (1, -1) + (F i (-(1, 1)) + F i (-(1, -1))) := by
      intro i
      have hinj : Function.Injective (![i + (1, 1), i + (1, -1), i + -(1, 1), i + -(1, -1)] : Fin 4 → Site L) := by
        have hn : (1 : ZMod L) ≠ -1 := fun h => h2ne (by nth_rw 1 [h]; ring)
        intro a b hab
        fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; simp [Prod.ext_iff, hn, hn.symm] at hab)
      have h := star_lower hρ (c := i) hinj (by
        intro k
        fin_cases k <;> simp [Prod.ext_iff])
      simp only [Fin.sum_univ_four, Matrix.mul_add, Matrix.trace_add, Complex.add_re] at h
      simp only [hF]
      simpa [add_assoc] using h
    have h6 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Site L))) => hstar i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hshift, hshift] at h6
    rw [hWF, Finset.sum_add_distrib]
    linarith
  have h7 : (ρ * hamiltonian L 0).trace.re = groundEnergy (hamiltonian L g) - g * (ρ * W).trace.re := by
    have h8 : (ρ * hamiltonian L g).trace = (groundEnergy (hamiltonian L g) : ℂ) := by
      rw [Matrix.trace_mul_comm, hE, Matrix.trace_smul, hρ.2, smul_eq_mul, mul_one]
    have h9 := congrArg Complex.re h8
    rw [hHg, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, ← hHg, Complex.ofReal_re] at h9
    linarith
  rw [energyDefect, h7, div_le_iff₀ hLr]
  have h10 := mul_le_mul_of_nonneg_left h5 hg
  nlinarith

end J1J2NeelLRO
