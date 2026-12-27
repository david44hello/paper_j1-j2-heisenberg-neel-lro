-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import J1J2NeelLRO.Strip.ContractionError
public import J1J2NeelLRO.Strip.Gates
public import J1J2NeelLRO.Strip.Exchange
public import J1J2NeelLRO.Spin.Embed

/-!
# Part 2, Steps 3–4 and Assembly: Rounded strip data to exact `StripCertificate`

This module completes the formalization of Part 2 of `checks/COMPUTER_CHECKS.md`:
1. Monotonicity of `StripCertificate` and `RotatedStrip → AveragedStrip`.
2. Operator-norm bounds `‖S_u · S_v‖ ≤ 3/4` and `‖S_u · S_v + 1/4‖ ≤ 1/2`.
3. Partial-trace reduction of one 48-site strip (`stripOneState`) to `leftChain`, and Step 4
   initial-state drift error (`≤ δ` per strip met by a bond and its gates).
4. Exact bond classification for all 48 nearest bonds (`30, 10, 4, 4`; `18` gate-meeting; `t₀ = 66`)
   and 48 diagonal bonds (`28, 6, 8, 6`; `20` gate-meeting; `t₁ = 68`), plus crossing subsets.
5. Single-bond error budget (`≤ (3/4)(n_b ε + 12 d) + t_b δ`) and simultaneous construction of the
   exact `StripCertificate` witness `(B, p, ε_drift, G)` from `RoundedStripCheck`.
-/

@[expose] public section

open Matrix Finset Complex
open scoped ComplexOrder MatrixOrder

namespace J1J2NeelLRO

open MatrixNorms

/-! ### Monotonicity of `StripCertificate` and `RotatedStrip → AveragedStrip` -/

/-- Any `StripCertificate` remains valid when the drift and upper energy bounds are weakened and
the crossing lower bounds are lowered. -/
theorem StripCertificate.mono {D : ℕ} {δ r₀ r₁ c₀ c₁ δ' r₀' r₁' c₀' c₁' : ℝ}
    (h : StripCertificate D δ r₀ r₁ c₀ c₁)
    (hδ : δ ≤ δ') (hr₀ : r₀ ≤ r₀') (hr₁ : r₁ ≤ r₁') (hc₀ : c₀' ≤ c₀) (hc₁ : c₁' ≤ c₁) :
    StripCertificate D δ' r₀' r₁' c₀' c₁' := by
  rcases h with ⟨B, p, ε, G, hB, hp0, hp1, hdrift, hsum, hG, hb0, hb1, hcb0, hcb1⟩
  exact ⟨B, p, ε, G, hB, hp0, hp1, hdrift, hsum.trans hδ, hG,
    hb0.trans hr₀, hb1.trans hr₁, hc₀.trans hcb0, hc₁.trans hcb1⟩

/-- The rotated strip tensors satisfy the weaker `AveragedStrip` bounds (Part 2, penultimate paragraph). -/
theorem rotatedStrip_implies_averagedStrip (h : RotatedStrip) : AveragedStrip :=
  h.mono (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Operator norm bounds for `exchange u v` -/

theorem opNormLE_exchange {V : Type*} [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    OpNormLE (exchange u v) (3 / 4) := by
  have hH : (exchange u v).IsHermitian := exchange_isHermitian u v
  apply opNormLE_of_isHermitian_eigenvalues hH (by norm_num)
  intro i
  have hlo := exchange_add_posSemidef huv
  have hhi := quarter_sub_exchange_posSemidef huv
  let U : Op V := hH.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let ei : Conf V → ℂ := U *ᵥ (fun k => if k = i then (1 : ℂ) else 0)
  have hnorm_ei : star ei ⬝ᵥ ei = 1 := by
    rw [dotProduct_mulVec_conjTranspose, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    simp [dotProduct]
  have heig_vec : exchange u v *ᵥ ei = (hH.eigenvalues i : ℂ) • ei := by
    have hspec := hermitian_spectral_eq hH
    calc exchange u v *ᵥ ei
        = (U * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Uᴴ) *ᵥ (U *ᵥ fun k => if k = i then (1 : ℂ) else 0) := by
          rw [← hspec]
      _ = U *ᵥ (Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) *ᵥ ((Uᴴ * U) *ᵥ fun k => if k = i then (1 : ℂ) else 0)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U *ᵥ ((hH.eigenvalues i : ℂ) • (fun k => if k = i then (1 : ℂ) else 0)) := by
          rw [hUU, Matrix.one_mulVec]
          congr 1; funext k; by_cases hk : k = i <;> simp [Matrix.mulVec_diagonal, hk]
      _ = (hH.eigenvalues i : ℂ) • ei := by rw [Matrix.mulVec_smul]
  have hquad_lo : 0 ≤ (star ei ⬝ᵥ ((exchange u v + (3 / 4 : ℂ) • 1) *ᵥ ei)).re :=
    (Complex.le_def.mp (hlo.dotProduct_mulVec_nonneg ei)).1
  have hquad_hi : 0 ≤ (star ei ⬝ᵥ (((1 / 4 : ℂ) • 1 - exchange u v) *ᵥ ei)).re :=
    (Complex.le_def.mp (hhi.dotProduct_mulVec_nonneg ei)).1
  have hval_lo : (star ei ⬝ᵥ ((exchange u v + (3 / 4 : ℂ) • 1) *ᵥ ei)).re = hH.eigenvalues i + 3 / 4 := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig_vec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, hnorm_ei]
    simp [smul_eq_mul]
  have hval_hi : (star ei ⬝ᵥ (((1 / 4 : ℂ) • 1 - exchange u v) *ᵥ ei)).re = 1 / 4 - hH.eigenvalues i := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig_vec, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, hnorm_ei]
    simp [smul_eq_mul]
  rw [hval_lo] at hquad_lo
  rw [hval_hi] at hquad_hi
  rw [abs_le]
  constructor <;> linarith

/-! ### Exact window-to-strips decomposition and one-strip partial trace (`stripWindowSite`, `stripMidActions` in `Defs.lean`) -/

/-- Bijection between `Fin 2 × Fin 48` (strip, position) and `Window = Fin 4 × Fin 24`. -/
def stripWindowEquiv : Fin 2 × Fin 48 ≃ Window where
  toFun p := stripWindowSite p.1 p.2
  invFun w := (⟨w.2.1 / 12, by omega⟩, ⟨24 * (w.1.1 / 2) + 12 * (w.1.1 % 2) + w.2.1 % 12, by omega⟩)
  left_inv := fun ⟨k, m⟩ => by
    apply Prod.ext
    · ext; simp [stripWindowSite, windowSite]; omega
    · ext; simp [stripWindowSite, windowSite]; omega
  right_inv := fun ⟨x, y⟩ => by
    apply Prod.ext
    · ext; simp [stripWindowSite, windowSite]; omega
    · ext; simp [stripWindowSite, windowSite]; omega

/-- The exact 48-site state of a single strip starting from boundary matrix `σ` at site `0`. -/
def stripOneState {D : ℕ} (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ)
    (σ : Matrix (Fin D) (Fin D) ℂ) : Op (Fin 48) := fun s t =>
  (σ * (List.ofFn fun m : Fin 48 => B (Fin.ofNat 24 m.1) (s m)).prod *
    ((List.ofFn fun m : Fin 48 => B (Fin.ofNat 24 m.1) (t m)).prod)ᴴ).trace

/-- Transfer prefix: applying `i₀` site transfer steps to `σ`. -/
def transferPrefix {D : ℕ} (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) (i₀ : ℕ)
    (σ : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  leftChain B (List.ofFn fun r : Fin i₀ => (Fin.ofNat 24 r.1, none)) σ

/-- Exact reduced density matrix on `A ⊆ [i₀, i₁]` obtained by starting from boundary matrix `σ`
at site `i₀` and contracting through site `i₁`. -/
def shiftedReduced {D : ℕ} (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ)
    (σ : Matrix (Fin D) (Fin D) ℂ) (i₀ i₁ : ℕ) (h₁ : i₁ < 48) (A : Finset (Fin 48)) :
    Op (A : Set (Fin 48)) := fun x y =>
  (leftChain B (stripMidActions i₀ i₁ h₁ A x y) σ).trace

/-- General MPS chain partial-trace identity on `n` sites: tracing out sites outside `A` equals
the trace of the corresponding `leftChain`. -/
theorem mps_partial_trace {D n : ℕ} (site : Fin n → Fin 24)
    (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ)
    (A : Finset (Fin n)) (σ : Matrix (Fin D) (Fin D) ℂ)
    (x y : Conf (A : Set (Fin n))) :
    (∑ e : Conf ((A : Set (Fin n))ᶜ : Set (Fin n)),
      (σ * (List.ofFn fun m : Fin n => B (site m) (join (A : Set (Fin n)) x e m)).prod *
        ((List.ofFn fun m : Fin n => B (site m) (join (A : Set (Fin n)) y e m)).prod)ᴴ).trace) =
      (leftChain B (List.ofFn fun m : Fin n =>
        (site m, if h : m ∈ A then some (y ⟨m, h⟩, x ⟨m, h⟩) else none)) σ).trace := by
  classical
  induction n generalizing σ with
  | zero =>
    have huniq : Unique (Conf ((A : Set (Fin 0))ᶜ : Set (Fin 0))) := inferInstance
    simp [leftChain, List.ofFn_zero]
  | succ n ih =>
    let A' : Finset (Fin n) := Finset.univ.filter fun m : Fin n => m.succ ∈ A
    let x' : Conf (A' : Set (Fin n)) := fun m => x ⟨m.1.succ, (Finset.mem_filter.mp m.2).2⟩
    let y' : Conf (A' : Set (Fin n)) := fun m => y ⟨m.1.succ, (Finset.mem_filter.mp m.2).2⟩
    rw [List.ofFn_succ, leftChain]
    by_cases h0 : (0 : Fin (n + 1)) ∈ A
    · rw [dif_pos h0]
      let eEquiv : Conf ((A : Set (Fin (n + 1)))ᶜ : Set (Fin (n + 1))) ≃
          Conf ((A' : Set (Fin n))ᶜ : Set (Fin n)) :=
        { toFun := fun e m => e ⟨m.1.succ, fun hm => m.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩
          invFun := fun e' m =>
            if hm : m.1 = 0 then (m.2 (hm ▸ h0)).elim
            else e' ⟨m.1.pred hm, fun hm' => m.2 (by
              have h1 := (Finset.mem_filter.mp hm').2
              simpa [Fin.succ_pred] using h1)⟩
          left_inv := fun e => by
            funext ⟨m, hm⟩
            have hm0 : m ≠ 0 := fun h => hm (h ▸ h0)
            simp [hm0]
          right_inv := fun e' => by
            funext ⟨m, hm⟩
            simp }
      rw [← eEquiv.symm.sum_comp]
      have hterm (e' : Conf ((A' : Set (Fin n))ᶜ : Set (Fin n))) :
          (σ * (List.ofFn fun m : Fin (n + 1) => B (site m) (join (A : Set (Fin (n + 1))) x (eEquiv.symm e') m)).prod *
            ((List.ofFn fun m : Fin (n + 1) => B (site m) (join (A : Set (Fin (n + 1))) y (eEquiv.symm e') m)).prod)ᴴ).trace =
          (leftStep B (site 0) (some (y ⟨0, h0⟩, x ⟨0, h0⟩)) σ *
            (List.ofFn fun m : Fin n => B (site m.succ) (join (A' : Set (Fin n)) x' e' m)).prod *
            ((List.ofFn fun m : Fin n => B (site m.succ) (join (A' : Set (Fin n)) y' e' m)).prod)ᴴ).trace := by
        rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Matrix.conjTranspose_mul]
        have hx0 : join (A : Set (Fin (n + 1))) x (eEquiv.symm e') 0 = x ⟨0, h0⟩ := by simp [join, h0]
        have hy0 : join (A : Set (Fin (n + 1))) y (eEquiv.symm e') 0 = y ⟨0, h0⟩ := by simp [join, h0]
        have hxs (m : Fin n) : join (A : Set (Fin (n + 1))) x (eEquiv.symm e') m.succ =
            join (A' : Set (Fin n)) x' e' m := by
          by_cases hm : m.succ ∈ A
          · have hm' : m ∈ A' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
            simp [join, hm, hm', x']
          · have hm' : m ∉ A' := fun h => hm (Finset.mem_filter.mp h).2
            simp [join, hm, hm', eEquiv]
        have hys (m : Fin n) : join (A : Set (Fin (n + 1))) y (eEquiv.symm e') m.succ =
            join (A' : Set (Fin n)) y' e' m := by
          by_cases hm : m.succ ∈ A
          · have hm' : m ∈ A' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
            simp [join, hm, hm', y']
          · have hm' : m ∉ A' := fun h => hm (Finset.mem_filter.mp h).2
            simp [join, hm, hm', eEquiv]
        simp_rw [hx0, hy0, hxs, hys]
        simp only [leftStep]
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (B (site 0) (y ⟨0, h0⟩))ᴴ]
        simp only [Matrix.mul_assoc]
      simp_rw [hterm]
      have hih := ih (fun m => site m.succ) A' (leftStep B (site 0) (some (y ⟨0, h0⟩, x ⟨0, h0⟩)) σ) x' y'
      convert hih using 2
      congr 1; apply congrArg List.ofFn; funext m
      by_cases hm : m.succ ∈ A
      · have hm' : m ∈ A' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
        simp [hm, hm', x', y']
      · have hm' : m ∉ A' := fun h => hm (Finset.mem_filter.mp h).2
        simp [hm, hm']
    · rw [dif_neg h0]
      let eEquiv : Conf ((A : Set (Fin (n + 1)))ᶜ : Set (Fin (n + 1))) ≃
          Bool × Conf ((A' : Set (Fin n))ᶜ : Set (Fin n)) :=
        { toFun := fun e => (e ⟨0, h0⟩, fun m => e ⟨m.1.succ, fun hm => m.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩)
          invFun := fun p m =>
            if hm : m.1 = 0 then p.1
            else p.2 ⟨m.1.pred hm, fun hm' => m.2 (by
              have h1 := (Finset.mem_filter.mp hm').2
              simpa [Fin.succ_pred] using h1)⟩
          left_inv := fun e => by
            funext ⟨m, hm⟩
            by_cases hm0 : m = 0
            · subst hm0; simp
            · simp [hm0]
          right_inv := fun ⟨s, e'⟩ => by
            apply Prod.ext
            · simp
            · funext ⟨m, hm⟩; simp }
      rw [← eEquiv.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      have hterm (e' : Conf ((A' : Set (Fin n))ᶜ : Set (Fin n))) :
          (∑ s : Bool, (σ * (List.ofFn fun m : Fin (n + 1) => B (site m) (join (A : Set (Fin (n + 1))) x (eEquiv.symm (s, e')) m)).prod *
            ((List.ofFn fun m : Fin (n + 1) => B (site m) (join (A : Set (Fin (n + 1))) y (eEquiv.symm (s, e')) m)).prod)ᴴ).trace) =
          (leftStep B (site 0) none σ *
            (List.ofFn fun m : Fin n => B (site m.succ) (join (A' : Set (Fin n)) x' e' m)).prod *
            ((List.ofFn fun m : Fin n => B (site m.succ) (join (A' : Set (Fin n)) y' e' m)).prod)ᴴ).trace := by
        simp only [leftStep, Finset.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Matrix.conjTranspose_mul]
        have hx0 : join (A : Set (Fin (n + 1))) x (eEquiv.symm (s, e')) 0 = s := by simp [join, h0, eEquiv]
        have hy0 : join (A : Set (Fin (n + 1))) y (eEquiv.symm (s, e')) 0 = s := by simp [join, h0, eEquiv]
        have hxs (m : Fin n) : join (A : Set (Fin (n + 1))) x (eEquiv.symm (s, e')) m.succ =
            join (A' : Set (Fin n)) x' e' m := by
          by_cases hm : m.succ ∈ A
          · have hm' : m ∈ A' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
            simp [join, hm, hm', x']
          · have hm' : m ∉ A' := fun h => hm (Finset.mem_filter.mp h).2
            simp [join, hm, hm', eEquiv]
        have hys (m : Fin n) : join (A : Set (Fin (n + 1))) y (eEquiv.symm (s, e')) m.succ =
            join (A' : Set (Fin n)) y' e' m := by
          by_cases hm : m.succ ∈ A
          · have hm' : m ∈ A' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
            simp [join, hm, hm', y']
          · have hm' : m ∉ A' := fun h => hm (Finset.mem_filter.mp h).2
            simp [join, hm, hm', eEquiv]
        simp_rw [hx0, hy0, hxs, hys]
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (B (site 0) s)ᴴ]
        simp only [Matrix.mul_assoc]
      simp_rw [hterm]
      have hih := ih (fun m => site m.succ) A' (leftStep B (site 0) none σ) x' y'
      convert hih using 2
      congr 1; apply congrArg List.ofFn; funext m
      by_cases hm : m.succ ∈ A
      · have hm' : m ∈ A' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
        simp [hm, hm', x', y']
      · have hm' : m ∉ A' := fun h => hm (Finset.mem_filter.mp h).2
        simp [hm, hm']

private theorem leftStep_none_posSemidef {D : ℕ} (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ)
    (i : Fin 24) {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosSemidef) :
    (leftStep B i none σ).PosSemidef :=
  Matrix.posSemidef_sum _ fun s _ => hσ.conjTranspose_mul_mul_same (B i s)

private theorem trace_leftStep_none {D : ℕ} {B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1) (i : Fin 24) (σ : Matrix (Fin D) (Fin D) ℂ) :
    (leftStep B i none σ).trace = σ.trace := by
  simp only [leftStep, Matrix.trace_sum]
  have h1 : (∑ s : Bool, ((B i s)ᴴ * σ * B i s).trace) =
      (σ * ∑ s : Bool, B i s * (B i s)ᴴ).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_assoc (B i s)ᴴ, Matrix.trace_mul_comm (B i s)ᴴ, Matrix.mul_assoc]
  rw [h1, hB i, Matrix.mul_one]

theorem leftChain_append {D : ℕ} (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ)
    (L₁ L₂ : List (Fin 24 × SiteAction)) (σ : Matrix (Fin D) (Fin D) ℂ) :
    leftChain B (L₁ ++ L₂) σ = leftChain B L₂ (leftChain B L₁ σ) := by
  induction L₁ generalizing σ with
  | nil => rfl
  | cons p rest ih => exact ih (leftStep B p.1 p.2 σ)

theorem trace_leftChain_none {D : ℕ} {B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1) (L : List (Fin 24 × SiteAction))
    (hnone : ∀ p ∈ L, p.2 = none) (σ : Matrix (Fin D) (Fin D) ℂ) :
    (leftChain B L σ).trace = σ.trace := by
  induction L generalizing σ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨i, act⟩
    have hact : act = none := hnone (i, act) (List.mem_cons_self ..)
    subst hact
    rw [leftChain, ih (fun q hq => hnone q (List.mem_cons_of_mem _ hq))]
    exact trace_leftStep_none hB i σ

/-- Partial trace of `stripOneState B σ` on `A ⊆ [i₀, i₁]` equals `shiftedReduced` with
transferred initial boundary matrix `transferPrefix B i₀ σ`. -/
theorem reduced_stripOneState_eq_shiftedReduced {D : ℕ}
    {B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ} (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1)
    (σ : Matrix (Fin D) (Fin D) ℂ) {i₀ i₁ : ℕ} (h₀₁ : i₀ ≤ i₁) (h₁ : i₁ < 48)
    (A : Finset (Fin 48)) (hA : ∀ m ∈ A, i₀ ≤ m.1 ∧ m.1 ≤ i₁) :
    reduced (A : Set (Fin 48)) (stripOneState B σ) =
      shiftedReduced B (transferPrefix B i₀ σ) i₀ i₁ h₁ A := by
  classical
  ext x y
  unfold reduced stripOneState shiftedReduced transferPrefix
  rw [mps_partial_trace (fun m : Fin 48 => Fin.ofNat 24 m.1) B A σ x y]
  -- Split `List.ofFn` on `Fin 48` into prefix `0..i₀-1`, middle `i₀..i₁`, and suffix `i₁+1..47`.
  let f : Fin 48 → Fin 24 × SiteAction :=
    fun m => (Fin.ofNat 24 m.1, if h : m ∈ A then some (y ⟨m, h⟩, x ⟨m, h⟩) else none)
  let pre : List (Fin 24 × SiteAction) := List.ofFn fun r : Fin i₀ => (Fin.ofNat 24 r.1, none)
  let mid : List (Fin 24 × SiteAction) := stripMidActions i₀ i₁ h₁ A x y
  let suf : List (Fin 24 × SiteAction) := List.ofFn fun r : Fin (48 - (i₁ + 1)) => (Fin.ofNat 24 (i₁ + 1 + r.1), none)
  have hlist : List.ofFn f = pre ++ mid ++ suf := by
    apply List.ext_getElem
    · simp [pre, mid, suf, stripMidActions]; omega
    · intro k hk₁ hk₂
      have hk48 : k < 48 := by simpa using hk₁
      simp only [List.getElem_ofFn, f]
      by_cases hk0 : k < i₀
      · have hnot : (⟨k, hk48⟩ : Fin 48) ∉ A := fun hm => by
          have := (hA ⟨k, hk48⟩ hm).1; dsimp only at this; omega
        rw [List.getElem_append_left (by simp [pre, mid, stripMidActions]; omega),
          List.getElem_append_left (by simp [pre]; omega)]
        simp [pre, hnot]
      · by_cases hk1 : k < i₁ + 1
        · rw [List.getElem_append_left (by simp [pre, mid, stripMidActions]; omega),
            List.getElem_append_right (by simp [pre]; omega)]
          simp only [pre, List.length_ofFn, mid, stripMidActions, List.getElem_ofFn]
          have hpos : (⟨i₀ + (k - i₀), by omega⟩ : Fin 48) = ⟨k, hk48⟩ := by
            apply Fin.ext; dsimp only; omega
          simp only [hpos]
          congr 1
          have : i₀ + (k - i₀) = k := by omega
          rw [this]
        · have hnot : (⟨k, hk48⟩ : Fin 48) ∉ A := fun hm => by
            have := (hA ⟨k, hk48⟩ hm).2; dsimp only at this; omega
          rw [List.getElem_append_right (by simp [pre, mid, stripMidActions]; omega)]
          simp only [pre, mid, stripMidActions, suf, List.length_append, List.length_ofFn, List.getElem_ofFn]
          have hadd : i₁ + 1 + (k - (i₀ + (i₁ + 1 - i₀))) = k := by omega
          simp [hadd, hnot]
  rw [hlist, leftChain_append, leftChain_append, trace_leftChain_none hB suf]
  intro p hp
  simp only [suf, List.mem_ofFn] at hp
  rcases hp with ⟨r, rfl⟩
  rfl

/-- `shiftedReduced B σ i₀ i₁ h₁ A` is positive semidefinite whenever `σ.PosSemidef`, and is a
state whenever `IsState σ` and `B` is normalized. -/
theorem shiftedReduced_posSemidef {D : ℕ} (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ)
    {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosSemidef) {i₀ i₁ : ℕ} (h₁ : i₁ < 48)
    (A : Finset (Fin 48)) (hA : ∀ m ∈ A, i₀ ≤ m.1 ∧ m.1 ≤ i₁) :
    (shiftedReduced B σ i₀ i₁ h₁ A).PosSemidef := by
  classical
  -- Express `shiftedReduced` as the partial trace of a `(i₁ + 1 - i₀)`-site `chainState`-like PSD matrix!
  let n := i₁ + 1 - i₀
  let site : Fin n → Fin 24 := fun r => Fin.ofNat 24 (i₀ + r.1)
  let A' : Finset (Fin n) := Finset.univ.filter fun r : Fin n => (⟨i₀ + r.1, by omega⟩ : Fin 48) ∈ A
  let M : Op (Fin n) := fun s t =>
    (σ * (List.ofFn fun r : Fin n => B (site r) (s r)).prod *
      ((List.ofFn fun r : Fin n => B (site r) (t r)).prod)ᴴ).trace
  have hM_psd : M.PosSemidef := by
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hσ.nonneg
    rw [Matrix.star_eq_conjTranspose] at hC
    let W : Matrix (Conf (Fin n)) (Fin D × Fin D) ℂ :=
      Matrix.of fun s q => (C * (List.ofFn fun r : Fin n => B (site r) (s r)).prod) q.1 q.2
    have hMeq : M = W * Wᴴ := by
      ext s t
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [W, Matrix.of_apply, Matrix.conjTranspose_apply, M]
      have h1 : (σ * (List.ofFn fun r : Fin n => B (site r) (s r)).prod *
            ((List.ofFn fun r : Fin n => B (site r) (t r)).prod)ᴴ).trace =
          ((C * (List.ofFn fun r : Fin n => B (site r) (s r)).prod) *
            (C * (List.ofFn fun r : Fin n => B (site r) (t r)).prod)ᴴ).trace := by
        rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ Cᴴ]
        simp only [hC, Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hMeq]
    exact Matrix.posSemidef_self_mul_conjTranspose W
  let eA : (A : Set (Fin 48)) ≃ (A' : Set (Fin n)) :=
    { toFun := fun m => ⟨⟨m.1.1 - i₀, by have := hA m.1 m.2; omega⟩, by
        simp only [A', Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have h := hA m.1 m.2
        have hpos : (⟨i₀ + (m.1.1 - i₀), by omega⟩ : Fin 48) = m.1 := by
          apply Fin.ext; dsimp only; omega
        simpa [hpos] using m.2⟩
      invFun := fun r => ⟨⟨i₀ + r.1.1, by omega⟩, (Finset.mem_filter.mp r.2).2⟩
      left_inv := fun ⟨m, hm⟩ => by apply Subtype.ext; apply Fin.ext; dsimp only; have := hA m hm; omega
      right_inv := fun ⟨r, hr⟩ => by apply Subtype.ext; ext; simp }
  have hred_eq : shiftedReduced B σ i₀ i₁ h₁ A =
      (reduced (A' : Set (Fin n)) M).submatrix (fun x => x ∘ eA.symm) (fun y => y ∘ eA.symm) := by
    ext x y
    simp only [Matrix.submatrix_apply, reduced, M, shiftedReduced]
    rw [mps_partial_trace site B A' σ (x ∘ eA.symm) (y ∘ eA.symm)]
    congr 2
    unfold stripMidActions
    congr 1; funext r
    have hmem : r ∈ A' ↔ (⟨i₀ + r.1, by omega⟩ : Fin 48) ∈ A := by
      simp [A']
    by_cases hr : (⟨i₀ + r.1, by omega⟩ : Fin 48) ∈ A
    · have hr' : r ∈ A' := hmem.mpr hr
      simp only [site, dif_pos hr, dif_pos hr', Function.comp_apply, eA, Equiv.coe_fn_symm_mk]
    · have hr' : r ∉ A' := fun h => hr (hmem.mp h)
      simp only [site, dif_neg hr, dif_neg hr']
  have hred_psd : (reduced (A' : Set (Fin n)) M).PosSemidef := by
    let P (e : Conf ((A' : Set (Fin n))ᶜ : Set (Fin n))) : Matrix (Conf (A' : Set (Fin n))) (Conf (Fin n)) ℂ :=
      Matrix.of fun x s => if s = join (A' : Set (Fin n)) x e then 1 else 0
    have hsum : reduced (A' : Set (Fin n)) M = ∑ e, P e * M * (P e)ᴴ := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply,
        reduced, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    exact Matrix.posSemidef_sum _ fun e _ => by
      simpa [Matrix.conjTranspose_conjTranspose] using hM_psd.mul_mul_conjTranspose_same (P e)
  rw [hred_eq]
  exact hred_psd.submatrix (fun x => x ∘ eA.symm)

theorem trace_shiftedReduced {D : ℕ} {B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1) (σ : Matrix (Fin D) (Fin D) ℂ)
    {i₀ i₁ : ℕ} (h₁ : i₁ < 48) (A : Finset (Fin 48)) (hA : ∀ m ∈ A, i₀ ≤ m.1 ∧ m.1 ≤ i₁) :
    (shiftedReduced B σ i₀ i₁ h₁ A).trace = σ.trace := by
  classical
  -- Summing `shiftedReduced x x` over `x : Conf A` turns every `some (x m, x m)` into `none`!
  let n := i₁ + 1 - i₀
  let site : Fin n → Fin 24 := fun r => Fin.ofNat 24 (i₀ + r.1)
  have h1 : ∀ (k : ℕ) (site : Fin k → Fin 24) (S : Finset (Fin k)) (τ : Matrix (Fin D) (Fin D) ℂ),
      (∑ x : Conf (S : Set (Fin k)),
        (leftChain B (List.ofFn fun r : Fin k => (site r, if h : r ∈ S then some (x ⟨r, h⟩, x ⟨r, h⟩) else none)) τ).trace) =
        τ.trace := by
    intro k
    induction k with
    | zero =>
      intro site S τ
      have huniq : Unique (Conf (S : Set (Fin 0))) := inferInstance
      simp [leftChain, List.ofFn_zero]
    | succ k ih =>
      intro site S τ
      let S' : Finset (Fin k) := Finset.univ.filter fun r : Fin k => r.succ ∈ S
      by_cases h0 : (0 : Fin (k + 1)) ∈ S
      · let e : Conf (S : Set (Fin (k + 1))) ≃ Bool × Conf (S' : Set (Fin k)) :=
          { toFun := fun x => (x ⟨0, h0⟩, fun r => x ⟨r.1.succ, (Finset.mem_filter.mp r.2).2⟩)
            invFun := fun p m =>
              if hm : m.1 = 0 then p.1
              else p.2 ⟨m.1.pred hm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := m.2; simpa [Fin.succ_pred] using this⟩⟩
            left_inv := fun x => by
              funext ⟨m, hm⟩
              by_cases hm0 : m = 0
              · subst hm0; simp
              · simp [hm0]
            right_inv := fun ⟨s, x'⟩ => by
              apply Prod.ext
              · simp
              · funext ⟨r, hr⟩; simp }
        rw [← e.symm.sum_comp, Fintype.sum_prod_type]
        have hstep (s : Bool) :
            (∑ x' : Conf (S' : Set (Fin k)),
              (leftChain B (List.ofFn fun r : Fin (k + 1) =>
                (site r, if h : r ∈ S then some (e.symm (s, x') ⟨r, h⟩, e.symm (s, x') ⟨r, h⟩) else none)) τ).trace) =
              ((B (site 0) s)ᴴ * τ * B (site 0) s).trace := by
          have hrewrite (x' : Conf (S' : Set (Fin k))) :
              leftChain B (List.ofFn fun r : Fin (k + 1) =>
                (site r, if h : r ∈ S then some (e.symm (s, x') ⟨r, h⟩, e.symm (s, x') ⟨r, h⟩) else none)) τ =
              leftChain B (List.ofFn fun r : Fin k =>
                (site r.succ, if h : r ∈ S' then some (x' ⟨r, h⟩, x' ⟨r, h⟩) else none))
                ((B (site 0) s)ᴴ * τ * B (site 0) s) := by
            rw [List.ofFn_succ, leftChain, dif_pos h0]
            simp only [leftStep, e, Equiv.coe_fn_symm_mk, ↓reduceDIte]
            congr 1; congr 1; funext r
            by_cases hr : r.succ ∈ S
            · have hr' : r ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
              simp [hr, hr']
            · have hr' : r ∉ S' := fun h => hr (Finset.mem_filter.mp h).2
              simp [hr, hr']
          simp_rw [hrewrite]
          exact ih (fun r => site r.succ) S' _
        simp_rw [hstep, ← Matrix.trace_sum]
        exact trace_leftStep_none hB (site 0) τ
      · let e : Conf (S : Set (Fin (k + 1))) ≃ Conf (S' : Set (Fin k)) :=
          { toFun := fun x r => x ⟨r.1.succ, (Finset.mem_filter.mp r.2).2⟩
            invFun := fun x' m =>
              if hm : m.1 = 0 then (h0 (hm ▸ m.2)).elim
              else x' ⟨m.1.pred hm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := m.2; simpa [Fin.succ_pred] using this⟩⟩
            left_inv := fun x => by
              funext ⟨m, hm⟩
              have hm0 : m ≠ 0 := fun h => h0 (h ▸ hm)
              simp [hm0]
            right_inv := fun x' => by funext ⟨r, hr⟩; simp }
        rw [← e.symm.sum_comp]
        have hrewrite (x' : Conf (S' : Set (Fin k))) :
            leftChain B (List.ofFn fun r : Fin (k + 1) =>
              (site r, if h : r ∈ S then some (e.symm x' ⟨r, h⟩, e.symm x' ⟨r, h⟩) else none)) τ =
            leftChain B (List.ofFn fun r : Fin k =>
              (site r.succ, if h : r ∈ S' then some (x' ⟨r, h⟩, x' ⟨r, h⟩) else none))
              (leftStep B (site 0) none τ) := by
          rw [List.ofFn_succ, leftChain, dif_neg h0]
          congr 1; congr 1; funext r
          by_cases hr : r.succ ∈ S
          · have hr' : r ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
            simp [hr, hr', e]
          · have hr' : r ∉ S' := fun h => hr (Finset.mem_filter.mp h).2
            simp [hr, hr']
        simp_rw [hrewrite]
        rw [ih (fun r => site r.succ) S' (leftStep B (site 0) none τ)]
        exact trace_leftStep_none hB (site 0) τ
  let A' : Finset (Fin n) := Finset.univ.filter fun r : Fin n => (⟨i₀ + r.1, by omega⟩ : Fin 48) ∈ A
  let eA : (A : Set (Fin 48)) ≃ (A' : Set (Fin n)) :=
    { toFun := fun m => ⟨⟨m.1.1 - i₀, by have := hA m.1 m.2; omega⟩, by
        simp only [A', Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have h := hA m.1 m.2
        have hpos : (⟨i₀ + (m.1.1 - i₀), by omega⟩ : Fin 48) = m.1 := by
          apply Fin.ext; dsimp only; omega
        simpa [hpos] using m.2⟩
      invFun := fun r => ⟨⟨i₀ + r.1.1, by omega⟩, (Finset.mem_filter.mp r.2).2⟩
      left_inv := fun ⟨m, hm⟩ => by apply Subtype.ext; apply Fin.ext; dsimp only; have := hA m hm; omega
      right_inv := fun ⟨r, hr⟩ => by apply Subtype.ext; ext; simp }
  let eConf : Conf (A : Set (Fin 48)) ≃ Conf (A' : Set (Fin n)) :=
    { toFun := fun x r => x (eA.symm r)
      invFun := fun x' m => x' (eA m)
      left_inv := fun x => by funext m; simp
      right_inv := fun x' => by funext r; simp }
  simp only [Matrix.trace, Matrix.diag_apply, shiftedReduced]
  rw [← eConf.symm.sum_comp]
  have hmatch (x' : Conf (A' : Set (Fin n))) :
      stripMidActions i₀ i₁ h₁ A (eConf.symm x') (eConf.symm x') =
        List.ofFn fun r : Fin n => (site r, if h : r ∈ A' then some (x' ⟨r, h⟩, x' ⟨r, h⟩) else none) := by
    unfold stripMidActions
    congr 1; funext r
    have hmem : r ∈ A' ↔ (⟨i₀ + r.1, by omega⟩ : Fin 48) ∈ A := by simp [A']
    by_cases hr : (⟨i₀ + r.1, by omega⟩ : Fin 48) ∈ A
    · have hr' : r ∈ A' := hmem.mpr hr
      simp only [site, dif_pos hr, dif_pos hr', eConf, Equiv.coe_fn_symm_mk]
      have heq : eA ⟨⟨i₀ + r.1, by omega⟩, hr⟩ = ⟨r, hr'⟩ := by
        apply Subtype.ext; ext; simp [eA]
      rw [heq]
    · have hr' : r ∉ A' := fun h => hr (hmem.mp h)
      simp only [site, dif_neg hr, dif_neg hr']
  simp_rw [hmatch]
  exact h1 n site A' σ

theorem shiftedReduced_isState {D : ℕ} {B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1) {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : IsState σ)
    {i₀ i₁ : ℕ} (h₁ : i₁ < 48) (A : Finset (Fin 48)) (hA : ∀ m ∈ A, i₀ ≤ m.1 ∧ m.1 ≤ i₁) :
    IsState (shiftedReduced B σ i₀ i₁ h₁ A) :=
  ⟨shiftedReduced_posSemidef B hσ.1 h₁ A hA, by rw [trace_shiftedReduced hB σ h₁ A hA, hσ.2]⟩

theorem shiftedReduced_sub {D : ℕ} (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ)
    (σ₁ σ₂ : Matrix (Fin D) (Fin D) ℂ) {i₀ i₁ : ℕ} (h₁ : i₁ < 48) (A : Finset (Fin 48)) :
    shiftedReduced B (σ₁ - σ₂) i₀ i₁ h₁ A = shiftedReduced B σ₁ i₀ i₁ h₁ A - shiftedReduced B σ₂ i₀ i₁ h₁ A := by
  ext x y
  simp only [shiftedReduced, Matrix.sub_apply]
  have hlin : ∀ L : List (Fin 24 × SiteAction), ∀ τ₁ τ₂ : Matrix (Fin D) (Fin D) ℂ,
      leftChain B L (τ₁ - τ₂) = leftChain B L τ₁ - leftChain B L τ₂ := by
    intro L
    induction L with
    | nil => intro _ _; rfl
    | cons p rest ih => intro τ₁ τ₂; rw [leftChain, leftChain, leftChain, leftStep_sub, ih]
  rw [hlin, Matrix.trace_sub]

/-! ### Step 4: Transfer prefix drift bound (`≤ 2δ` in trace norm, `≤ δ` per strip) -/

theorem transferPrefix_drift {D : ℕ} {B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1)
    {p : Fin 24 → Fin D → ℝ} (hp1 : ∀ i, ∑ a, p i a = 1)
    {ε : Fin 24 → ℝ} {δ : ℝ} (hε : ∀ i, 0 ≤ ε i)
    (hdrift : ∀ i, TraceNormLE (∑ s, (B i s)ᴴ * diagonal (fun a => (p i a : ℂ)) * B i s -
      diagonal (fun a => (p (i + 1) a : ℂ))) (ε i))
    (hsum : ∑ i, ε i ≤ δ) (i₀ : ℕ) (hi₀ : i₀ ≤ 48) :
    ∃ P Q : Matrix (Fin D) (Fin D) ℂ, P.PosSemidef ∧ Q.PosSemidef ∧
      transferPrefix B i₀ (diagonal (fun a => (p 0 a : ℂ))) -
        diagonal (fun a => (p (Fin.ofNat 24 i₀) a : ℂ)) = P - Q ∧
      P.trace.re ≤ δ ∧ Q.trace.re ≤ δ := by
  let σ : ℕ → Matrix (Fin D) (Fin D) ℂ := fun k => diagonal (fun a => (p (Fin.ofNat 24 k) a : ℂ))
  have htr_step (k : ℕ) :
      TraceNormLE (transferPrefix B k (σ 0) - σ k) (∑ j ∈ Finset.range k, ε (Fin.ofNat 24 j)) := by
    induction k with
    | zero =>
      simp only [transferPrefix, List.ofFn_zero, leftChain, Finset.range_zero, Finset.sum_empty, sub_self]
      exact ⟨0, 0, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, by simp, by simp⟩
    | succ k ih =>
      have hpre : transferPrefix B (k + 1) (σ 0) =
          leftStep B (Fin.ofNat 24 k) none (transferPrefix B k (σ 0)) := by
        unfold transferPrefix
        have hlist : (List.ofFn fun r : Fin (k + 1) => (Fin.ofNat 24 r.1, (none : SiteAction))) =
            (List.ofFn fun r : Fin k => (Fin.ofNat 24 r.1, (none : SiteAction))) ++
              [(Fin.ofNat 24 k, none)] := by
          rw [List.ofFn_succ', List.concat_eq_append]
          rfl
        rw [hlist, leftChain_append]
        rfl
      have hstep : TraceNormLE (leftStep B (Fin.ofNat 24 k) none (transferPrefix B k (σ 0) - σ k))
          (∑ j ∈ Finset.range k, ε (Fin.ofNat 24 j)) := by
        rcases ih with ⟨P, Q, hP, hQ, hPQ, htr⟩
        refine ⟨leftStep B (Fin.ofNat 24 k) none P, leftStep B (Fin.ofNat 24 k) none Q,
          leftStep_none_posSemidef B _ hP, leftStep_none_posSemidef B _ hQ, by rw [hPQ, leftStep_sub], ?_⟩
        rw [trace_leftStep_none hB _ P, trace_leftStep_none hB _ Q]
        exact htr
      have hloc : TraceNormLE (leftStep B (Fin.ofNat 24 k) none (σ k) - σ (k + 1)) (ε (Fin.ofNat 24 k)) := by
        have hsucc : Fin.ofNat 24 (k + 1) = Fin.ofNat 24 k + 1 := by
          ext; simp [Fin.val_add]
        simpa only [σ, hsucc, leftStep] using hdrift (Fin.ofNat 24 k)
      rcases hstep with ⟨P₁, Q₁, hP₁, hQ₁, heq₁, htr₁⟩
      rcases hloc with ⟨P₂, Q₂, hP₂, hQ₂, heq₂, htr₂⟩
      refine ⟨P₁ + P₂, Q₁ + Q₂, hP₁.add hP₂, hQ₁.add hQ₂, ?_, ?_⟩
      · rw [hpre]
        have : leftStep B (Fin.ofNat 24 k) none (transferPrefix B k (σ 0)) - σ (k + 1) =
            leftStep B (Fin.ofNat 24 k) none (transferPrefix B k (σ 0) - σ k) +
              (leftStep B (Fin.ofNat 24 k) none (σ k) - σ (k + 1)) := by
          rw [leftStep_sub]; abel
        rw [this, heq₁, heq₂]; abel
      · rw [Finset.sum_range_succ, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re]
        linarith
  have hsum_le : ∑ j ∈ Finset.range i₀, ε (Fin.ofNat 24 j) ≤ 2 * δ := by
    have h48 : ∑ j ∈ Finset.range i₀, ε (Fin.ofNat 24 j) ≤ ∑ j ∈ Finset.range 48, ε (Fin.ofNat 24 j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi₀) fun j _ _ => hε _
    have hsplit : ∑ j ∈ Finset.range 48, ε (Fin.ofNat 24 j) = 2 * ∑ i : Fin 24, ε i := by
      have h1 : Finset.range 48 = Finset.range 24 ∪ Finset.Ico 24 48 := by decide
      have hd : Disjoint (Finset.range 24) (Finset.Ico 24 48) := by decide
      rw [h1, Finset.sum_union hd]
      have hs1 : ∑ j ∈ Finset.range 24, ε (Fin.ofNat 24 j) = ∑ i : Fin 24, ε i := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => ε (Fin.ofNat 24 j)) 24]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; ext; exact Nat.mod_eq_of_lt i.isLt
      have hs2 : ∑ j ∈ Finset.Ico 24 48, ε (Fin.ofNat 24 j) = ∑ i : Fin 24, ε i := by
        refine Finset.sum_bij (fun j hj => (⟨j - 24, by
          have := (Finset.mem_Ico.mp hj).2; omega⟩ : Fin 24)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb hab
          simp only [Finset.mem_Ico] at ha hb
          have := congrArg Fin.val hab; dsimp only at this; omega
        · intro i _
          have hi := i.isLt
          refine ⟨i.1 + 24, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by apply Fin.ext; dsimp only; omega⟩
        · intro j hj
          simp only [Finset.mem_Ico] at hj
          congr 1; apply Fin.ext; simp [Fin.ofNat]; omega
      rw [hs1, hs2, two_mul]
    linarith
  rcases traceNormLE_mono (htr_step i₀) hsum_le with ⟨P, Q, hP, hQ, hPQ, htr⟩
  have htr_pre : (transferPrefix B i₀ (σ 0)).trace = 1 := by
    rw [transferPrefix, trace_leftChain_none hB]
    · simp only [σ, Matrix.trace_diagonal, ← Complex.ofReal_sum, hp1, Complex.ofReal_one]
    · intro q hq; simp only [List.mem_ofFn] at hq; rcases hq with ⟨r, rfl⟩; rfl
  have htr_sig : (σ i₀).trace = 1 := by
    simp only [σ, Matrix.trace_diagonal, ← Complex.ofReal_sum, hp1, Complex.ofReal_one]
  have htr_eq : P.trace.re = Q.trace.re := by
    have h0 : (P - Q).trace = 0 := by rw [← hPQ, Matrix.trace_sub, htr_pre, htr_sig, sub_self]
    rw [Matrix.trace_sub] at h0
    exact congrArg Complex.re (sub_eq_zero.mp h0)
  exact ⟨P, Q, hP, hQ, hPQ, by linarith, by linarith⟩

/-! ### Exact bond classification for the 48 nearest and 48 diagonal bonds (`BondClass`, `inGate0`, `inGate1`, `classifyBond`, bond lists, and allowances are in `Defs.lean`) -/

/-- The trace-norm multiplier `n_b` of each bond class (`8, 192, 546, 12288`). -/
def bondFactor : BondClass → ℕ
  | .noGate => 8
  | .oneGateBoth => 192
  | .oneGateOne => 546
  | .twoGates => 12288

/-- Number of strips met by the bond together with its incident gates (`1` or `2`). -/
def bondStrips : BondClass → ℕ
  | .noGate => 1
  | _ => 2

/-- Whether the bond meets at least one seam gate. -/
def bondMeetsGate : BondClass → Bool
  | .noGate => false
  | _ => true

/-- Exact combinatorics table from Part 2, Step 3 & Step 4 of `COMPUTER_CHECKS.md`. -/
theorem bondList_counts :
    -- Nearest (48 bonds): 30 noGate, 10 oneGateBoth, 4 oneGateOne, 4 twoGates; 18 meet gate; t₀ = 66
    ((nearestBondList.map fun b => bondFactor (classifyBond b.1 b.2)).sum =
      30 * 8 + 10 * 192 + 4 * 546 + 4 * 12288) ∧
    ((nearestBondList.filter fun b => bondMeetsGate (classifyBond b.1 b.2)).length = 18) ∧
    ((nearestBondList.map fun b => bondStrips (classifyBond b.1 b.2)).sum = 66) ∧
    -- Diagonal (48 bonds): 28 noGate, 6 oneGateBoth, 8 oneGateOne, 6 twoGates; 20 meet gate; t₁ = 68
    ((diagonalBondList.map fun b => bondFactor (classifyBond b.1 b.2)).sum =
      28 * 8 + 6 * 192 + 8 * 546 + 6 * 12288) ∧
    ((diagonalBondList.filter fun b => bondMeetsGate (classifyBond b.1 b.2)).length = 20) ∧
    ((diagonalBondList.map fun b => bondStrips (classifyBond b.1 b.2)).sum = 68) ∧
    -- Crossing nearest (12 bonds): ≤ full nearest allowances
    ((crossingNearestList.map fun b => bondFactor (classifyBond b.1 b.2)).sum ≤
      30 * 8 + 10 * 192 + 4 * 546 + 4 * 12288) ∧
    ((crossingNearestList.filter fun b => bondMeetsGate (classifyBond b.1 b.2)).length ≤ 18) ∧
    ((crossingNearestList.map fun b => bondStrips (classifyBond b.1 b.2)).sum ≤ 66) ∧
    -- Crossing diagonal (24 bonds): ≤ full diagonal allowances
    ((crossingDiagonalList.map fun b => bondFactor (classifyBond b.1 b.2)).sum ≤
      28 * 8 + 6 * 192 + 8 * 546 + 6 * 12288) ∧
    ((crossingDiagonalList.filter fun b => bondMeetsGate (classifyBond b.1 b.2)).length ≤ 20) ∧
    ((crossingDiagonalList.map fun b => bondStrips (classifyBond b.1 b.2)).sum ≤ 68) := by
  decide

/-- The cruder allowance `ℓ = (3/2)(12288 ε + 12 d)` used for `D = 512` dominates both `ℓ_0` and `ℓ_1`. -/
theorem coarseAllowance_ge {ε d : ℝ} (hε : 0 ≤ ε) (hd : 0 ≤ d) :
    nearestAllowance ε d ≤ (3 / 2 : ℝ) * (12288 * ε + 12 * d) ∧
    diagonalAllowance ε d ≤ (3 / 2 : ℝ) * (12288 * ε + 12 * d) := by
  unfold nearestAllowance diagonalAllowance
  constructor <;> nlinarith

/-! ### Exact single-bond rounding evaluation and Step 3 + Step 4 comparison (`gateMap0`, `gateMap1`, `stripKronOp`, `RoundedBondEval` are in `Defs.lean`) -/

theorem gateMap0_injective : Function.Injective gateMap0 := by decide
theorem gateMap1_injective : Function.Injective gateMap1 := by decide

theorem gateMap0_range_iff (w : Window) : (∃ q, gateMap0 q = w) ↔ inGate0 w = true := by
  revert w; decide

theorem gateMap1_range_iff (w : Window) : (∃ q, gateMap1 q = w) ↔ inGate1 w = true := by
  revert w; decide

theorem gateMap_disjoint (q₀ q₁ : Fin 2 × Fin 4) : gateMap0 q₀ ≠ gateMap1 q₁ := by
  revert q₀ q₁; decide

/-- Bijection between a window subset `S = image (stripWindowSite 0) A₀ ∪ image (stripWindowSite 1) A₁`
and the disjoint union `A₀ ⊕ A₁`. -/
noncomputable def stripSubsetEquiv {A₀ A₁ : Finset (Fin 48)} {S : Finset Window}
    (hS_eq : S = A₀.image (stripWindowSite 0) ∪ A₁.image (stripWindowSite 1)) :
    (S : Set Window) ≃ (A₀ : Set (Fin 48)) ⊕ (A₁ : Set (Fin 48)) := by
  classical
  have hsw0 (m : Fin 48) : stripWindowEquiv.symm (stripWindowSite 0 m) = (0, m) :=
    stripWindowEquiv.left_inv (0, m)
  have hsw1 (m : Fin 48) : stripWindowEquiv.symm (stripWindowSite 1 m) = (1, m) :=
    stripWindowEquiv.left_inv (1, m)
  exact Equiv.ofBijective
    (fun w : (S : Set Window) =>
      let p := stripWindowEquiv.symm w.1
      if hk : p.1 = 0 then
        Sum.inl ⟨p.2, by
          have hw : w.1 ∈ A₀.image (stripWindowSite 0) ∪ A₁.image (stripWindowSite 1) := hS_eq ▸ w.2
          rcases Finset.mem_union.mp hw with h0 | h1
          · rcases Finset.mem_image.mp h0 with ⟨m, hm, hmw⟩
            have hpm : p = (0, m) := by dsimp only [p]; rw [← hmw]; exact hsw0 m
            simpa [hpm] using hm
          · rcases Finset.mem_image.mp h1 with ⟨m, _, hmw⟩
            have hpm : p = (1, m) := by dsimp only [p]; rw [← hmw]; exact hsw1 m
            have h01 : (0 : Fin 2) = 1 := hk.symm.trans (congrArg Prod.fst hpm)
            simp at h01⟩
      else
        Sum.inr ⟨p.2, by
          have hw : w.1 ∈ A₀.image (stripWindowSite 0) ∪ A₁.image (stripWindowSite 1) := hS_eq ▸ w.2
          rcases Finset.mem_union.mp hw with h0 | h1
          · rcases Finset.mem_image.mp h0 with ⟨m, _, hmw⟩
            have hpm : p = (0, m) := by dsimp only [p]; rw [← hmw]; exact hsw0 m
            exact absurd (congrArg Prod.fst hpm) hk
          · rcases Finset.mem_image.mp h1 with ⟨m, hm, hmw⟩
            have hpm : p = (1, m) := by dsimp only [p]; rw [← hmw]; exact hsw1 m
            simpa [hpm] using hm⟩)
    (by
      constructor
      · intro w₁ w₂ h
        apply Subtype.ext
        apply stripWindowEquiv.symm.injective
        by_cases hk₁ : (stripWindowEquiv.symm w₁.1).1 = 0 <;>
          by_cases hk₂ : (stripWindowEquiv.symm w₂.1).1 = 0
        · simp only [hk₁, hk₂, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at h
          exact Prod.ext (hk₁.trans hk₂.symm) h
        · simp [hk₁, hk₂] at h
        · simp [hk₁, hk₂] at h
        · simp only [hk₁, hk₂, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq] at h
          have h1 : (stripWindowEquiv.symm w₁.1).1 = 1 := by
            generalize (stripWindowEquiv.symm w₁.1).1 = a at hk₁ ⊢; fin_cases a <;> simp_all
          have h2 : (stripWindowEquiv.symm w₂.1).1 = 1 := by
            generalize (stripWindowEquiv.symm w₂.1).1 = a at hk₂ ⊢; fin_cases a <;> simp_all
          exact Prod.ext (h1.trans h2.symm) h
      · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
        · refine ⟨⟨stripWindowSite 0 m, by rw [hS_eq]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, hm, rfl⟩)⟩, ?_⟩
          simp [hsw0 m]
        · refine ⟨⟨stripWindowSite 1 m, by rw [hS_eq]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hm, rfl⟩)⟩, ?_⟩
          simp [hsw1 m])

/-- Configuration equivalence `Conf S ≃ Conf A₀ × Conf A₁` induced by `stripSubsetEquiv`. -/
noncomputable def stripConfEquiv {A₀ A₁ : Finset (Fin 48)} {S : Finset Window}
    (hS_eq : S = A₀.image (stripWindowSite 0) ∪ A₁.image (stripWindowSite 1)) :
    Conf (S : Set Window) ≃ Conf (A₀ : Set (Fin 48)) × Conf (A₁ : Set (Fin 48)) :=
  let eS := stripSubsetEquiv hS_eq
  { toFun := fun x => (fun m => x (eS.symm (Sum.inl m)), fun m => x (eS.symm (Sum.inr m)))
    invFun := fun p w => match eS w with | Sum.inl m => p.1 m | Sum.inr m => p.2 m
    left_inv := fun x => by
      funext w; dsimp only
      split
      · next m hm =>
        have h1 : eS.symm (Sum.inl m) = w := by simpa [hm] using eS.symm_apply_apply w
        rw [h1]
      · next m hm =>
        have h1 : eS.symm (Sum.inr m) = w := by simpa [hm] using eS.symm_apply_apply w
        rw [h1]
    right_inv := fun ⟨x₀, x₁⟩ => by apply Prod.ext <;> (funext m; simp) }

theorem stripKronOp_eq_submatrix {A₀ A₁ : Finset (Fin 48)} {S : Finset Window}
    (hS_eq : S = A₀.image (stripWindowSite 0) ∪ A₁.image (stripWindowSite 1))
    (ρ₀ : Op (A₀ : Set (Fin 48))) (ρ₁ : Op (A₁ : Set (Fin 48))) :
    stripKronOp hS_eq ρ₀ ρ₁ = (kronMat ρ₀ ρ₁).submatrix (stripConfEquiv hS_eq) (stripConfEquiv hS_eq) := by
  ext x y
  have hsw0 (m : Fin 48) : stripWindowEquiv.symm (stripWindowSite 0 m) = (0, m) :=
    stripWindowEquiv.left_inv (0, m)
  have hsw1 (m : Fin 48) : stripWindowEquiv.symm (stripWindowSite 1 m) = (1, m) :=
    stripWindowEquiv.left_inv (1, m)
  have h0 (m : (A₀ : Set (Fin 48))) :
      (stripSubsetEquiv hS_eq).symm (Sum.inl m) =
        ⟨stripWindowSite 0 m.1, hS_eq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ m.2)⟩ := by
    apply (stripSubsetEquiv hS_eq).injective
    rw [Equiv.apply_symm_apply]
    simp only [stripSubsetEquiv, Equiv.ofBijective_apply, hsw0 m.1, ↓reduceDIte]
  have h1 (m : (A₁ : Set (Fin 48))) :
      (stripSubsetEquiv hS_eq).symm (Sum.inr m) =
        ⟨stripWindowSite 1 m.1, hS_eq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ m.2)⟩ := by
    apply (stripSubsetEquiv hS_eq).injective
    rw [Equiv.apply_symm_apply]
    simp only [stripSubsetEquiv, Equiv.ofBijective_apply, hsw1 m.1, one_ne_zero, ↓reduceDIte]
  simp only [stripKronOp, Matrix.submatrix_apply, kronMat, stripConfEquiv, Equiv.coe_fn_mk]
  congr 1
  · congr 1 <;> (funext m; rw [h0 m])
  · congr 1 <;> (funext m; rw [h1 m])

/-! ### Helper lemmas for exact window expectation and gate reduction -/

private theorem embed_unitary {A V : Type*} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
    {φ : A → V} (hφ : Function.Injective φ) {U : Op A} (hU : Uᴴ * U = 1) :
    (embed φ U)ᴴ * embed φ U = 1 := by
  rw [embed_conjTranspose, embed_mul hφ, hU, embed_one]

private theorem opNormLE_embed {A V : Type*} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
    {φ : A → V} (hφ : Function.Injective φ) {M : Op A} {c : ℝ} (hM : OpNormLE M c) :
    OpNormLE (embed φ M) c := by
  classical
  refine ⟨hM.1, fun x => ?_⟩
  let Sφ : Set V := Set.range φ
  let eConf : Conf V ≃ Conf A × Conf (Sφᶜ : Set V) :=
    { toFun := fun z => (z ∘ φ, fun j => z j.1)
      invFun := fun p j => if h : ∃ a, φ a = j then p.1 (Classical.choose h) else p.2 ⟨j, h⟩
      left_inv := fun z => by
        funext j; by_cases h : ∃ a, φ a = j
        · simp only [dif_pos h, Function.comp_apply, Classical.choose_spec h]
        · simp [h]
      right_inv := fun ⟨a, b⟩ => by
        apply Prod.ext
        · funext i; simp only [Function.comp_apply, dif_pos (show ∃ k, φ k = φ i from ⟨i, rfl⟩)]
          exact congrArg a (hφ (Classical.choose_spec (show ∃ k, φ k = φ i from ⟨i, rfl⟩)))
        · funext ⟨j, hj⟩
          have hnot : ¬ ∃ a, φ a = j := hj
          simp [hnot] }
  have hmulVec (a : Conf A) (b : Conf (Sφᶜ : Set V)) :
      (embed φ M *ᵥ x) (eConf.symm (a, b)) = (M *ᵥ (fun a' => x (eConf.symm (a', b)))) a := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← eConf.symm.sum_comp, Fintype.sum_prod_type]
    have hcomp (z : Conf A) (w : Conf (Sφᶜ : Set V)) : eConf.symm (z, w) ∘ φ = z :=
      congrArg Prod.fst (eConf.apply_symm_apply (z, w))
    have hout (z : Conf A) (w : Conf (Sφᶜ : Set V)) :
        (∀ j : V, (∀ i : A, j ≠ φ i) → eConf.symm (a, b) j = eConf.symm (z, w) j) ↔ b = w := by
      constructor
      · intro h; funext ⟨j, hj⟩
        have h1 := h j fun i hi => hj ⟨i, hi.symm⟩
        have hnot : ¬ ∃ i, φ i = j := hj
        simpa [eConf, hnot] using h1
      · rintro rfl j hj
        have hnot : ¬ ∃ i, φ i = j := fun ⟨i, hi⟩ => hj i hi.symm
        simp [eConf, hnot]
    simp_rw [embed, hout, hcomp]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro w _ hwb; simp [Ne.symm hwb]
    · intro h; exact (h (Finset.mem_univ b)).elim
  have hL : (∑ z : Conf V, ‖(embed φ M *ᵥ x) z‖ ^ 2) =
      ∑ b : Conf (Sφᶜ : Set V), ∑ a : Conf A, ‖(M *ᵥ (fun a' => x (eConf.symm (a', b)))) a‖ ^ 2 := by
    rw [← eConf.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hmulVec]
  have hR : (∑ z : Conf V, ‖x z‖ ^ 2) =
      ∑ b : Conf (Sφᶜ : Set V), ∑ a : Conf A, ‖x (eConf.symm (a, b))‖ ^ 2 := by
    rw [← eConf.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [hL, hR, Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => hM.2 (fun a' => x (eConf.symm (a', b)))

private theorem opNormLE_submatrix {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {M : Matrix β β ℂ} {c : ℝ} (hM : OpNormLE M c) :
    OpNormLE (M.submatrix e e) c := by
  refine ⟨hM.1, fun x => ?_⟩
  have hL : (∑ i : α, ‖(M.submatrix e e *ᵥ x) i‖ ^ 2) = ∑ j : β, ‖(M *ᵥ (x ∘ e.symm)) j‖ ^ 2 := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    have h := e.sum_comp fun j => M (e i) j * x (e.symm j)
    simpa using h
  have hR : (∑ i : α, ‖x i‖ ^ 2) = ∑ j : β, ‖(x ∘ e.symm) j‖ ^ 2 := by
    rw [← e.sum_comp]; simp
  rw [hL, hR]
  exact hM.2 (x ∘ e.symm)

private theorem embed_commute_disjoint {A B V : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V]
    {φ : A → V} {ψ : B → V} (hdisj : ∀ a b, φ a ≠ ψ b) (X : Op A) (Y : Op B) :
    embed φ X * embed ψ Y = embed ψ Y * embed φ X := by
  classical
  -- Both act on disjoint coordinates of `Conf V`.
  ext x y
  simp only [Matrix.mul_apply, embed]
  by_cases hout : ∀ j : V, (∀ a, j ≠ φ a) → (∀ b, j ≠ ψ b) → x j = y j
  · let z₁ : Conf V := fun j => if ∃ a, φ a = j then y j else x j
    let z₂ : Conf V := fun j => if ∃ b, ψ b = j then y j else x j
    have hz1 : ∑ z : Conf V, (if ∀ j, (∀ a, j ≠ φ a) → x j = z j then X (x ∘ φ) (z ∘ φ) else 0) *
        (if ∀ j, (∀ b, j ≠ ψ b) → z j = y j then Y (z ∘ ψ) (y ∘ ψ) else 0) =
        X (x ∘ φ) (y ∘ φ) * Y (x ∘ ψ) (y ∘ ψ) := by
      rw [Finset.sum_eq_single z₁]
      · have h1 : ∀ j, (∀ a, j ≠ φ a) → x j = z₁ j := fun j hj => by
          have : ¬ ∃ a, φ a = j := fun ⟨a, ha⟩ => hj a ha.symm
          simp [z₁, this]
        have h2 : ∀ j, (∀ b, j ≠ ψ b) → z₁ j = y j := fun j hj => by
          by_cases ha : ∃ a, φ a = j
          · simp [z₁, ha]
          · simp only [z₁, if_neg ha]; exact hout j (fun a h => ha ⟨a, h.symm⟩) hj
        have hφz : z₁ ∘ φ = y ∘ φ := funext fun a => by simp [z₁, show ∃ a', φ a' = φ a from ⟨a, rfl⟩]
        have hψz : z₁ ∘ ψ = x ∘ ψ := funext fun b => by
          have : ¬ ∃ a, φ a = ψ b := fun ⟨a, ha⟩ => hdisj a b ha
          simp [z₁, this]
        rw [if_pos h1, if_pos h2, hφz, hψz]
      · intro z _ hz
        by_cases h1 : ∀ j, (∀ a, j ≠ φ a) → x j = z j
        · by_cases h2 : ∀ j, (∀ b, j ≠ ψ b) → z j = y j
          · exfalso; apply hz; funext j
            by_cases ha : ∃ a, φ a = j
            · rcases ha with ⟨a, rfl⟩
              have hb : ∀ b, φ a ≠ ψ b := fun b => hdisj a b
              simp [z₁, show ∃ a', φ a' = φ a from ⟨a, rfl⟩, h2 (φ a) hb]
            · simp [z₁, ha, (h1 j fun a h => ha ⟨a, h.symm⟩).symm]
          · simp [h2]
        · simp [h1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hz2 : ∑ z : Conf V, (if ∀ j, (∀ b, j ≠ ψ b) → x j = z j then Y (x ∘ ψ) (z ∘ ψ) else 0) *
        (if ∀ j, (∀ a, j ≠ φ a) → z j = y j then X (z ∘ φ) (y ∘ φ) else 0) =
        Y (x ∘ ψ) (y ∘ ψ) * X (x ∘ φ) (y ∘ φ) := by
      rw [Finset.sum_eq_single z₂]
      · have h1 : ∀ j, (∀ b, j ≠ ψ b) → x j = z₂ j := fun j hj => by
          have : ¬ ∃ b, ψ b = j := fun ⟨b, hb⟩ => hj b hb.symm
          simp [z₂, this]
        have h2 : ∀ j, (∀ a, j ≠ φ a) → z₂ j = y j := fun j hj => by
          by_cases hb : ∃ b, ψ b = j
          · simp [z₂, hb]
          · simp only [z₂, if_neg hb]; exact hout j hj (fun b h => hb ⟨b, h.symm⟩)
        have hψz : z₂ ∘ ψ = y ∘ ψ := funext fun b => by simp [z₂, show ∃ b', ψ b' = ψ b from ⟨b, rfl⟩]
        have hφz : z₂ ∘ φ = x ∘ φ := funext fun a => by
          have : ¬ ∃ b, ψ b = φ a := fun ⟨b, hb⟩ => hdisj a b hb.symm
          simp [z₂, this]
        rw [if_pos h1, if_pos h2, hψz, hφz]
      · intro z _ hz
        by_cases h1 : ∀ j, (∀ b, j ≠ ψ b) → x j = z j
        · by_cases h2 : ∀ j, (∀ a, j ≠ φ a) → z j = y j
          · exfalso; apply hz; funext j
            by_cases hb : ∃ b, ψ b = j
            · rcases hb with ⟨b, rfl⟩
              have ha : ∀ a, ψ b ≠ φ a := fun a => (hdisj a b).symm
              simp [z₂, show ∃ b', ψ b' = ψ b from ⟨b, rfl⟩, h2 (ψ b) ha]
            · simp [z₂, hb, (h1 j fun b h => hb ⟨b, h.symm⟩).symm]
          · simp [h2]
        · simp [h1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hz1, hz2, mul_comm]
  · push Not at hout
    rcases hout with ⟨j, hja, hjb, hxy⟩
    have hL : (∑ z : Conf V, (if ∀ i, (∀ a, i ≠ φ a) → x i = z i then X (x ∘ φ) (z ∘ φ) else 0) *
        (if ∀ i, (∀ b, i ≠ ψ b) → z i = y i then Y (z ∘ ψ) (y ∘ ψ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ i, (∀ a, i ≠ φ a) → x i = z i
      · have h2 : ¬ ∀ i, (∀ b, i ≠ ψ b) → z i = y i := fun h2 => hxy ((h1 j hja).trans (h2 j hjb))
        simp [h2]
      · simp [h1]
    have hR : (∑ z : Conf V, (if ∀ i, (∀ b, i ≠ ψ b) → x i = z i then Y (x ∘ ψ) (z ∘ ψ) else 0) *
        (if ∀ i, (∀ a, i ≠ φ a) → z i = y i then X (z ∘ φ) (y ∘ φ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ i, (∀ b, i ≠ ψ b) → x i = z i
      · have h2 : ¬ ∀ i, (∀ a, i ≠ φ a) → z i = y i := fun h2 => hxy ((h1 j hjb).trans (h2 j hja))
        simp [h2]
      · simp [h1]
    rw [hL, hR]

private theorem trace_mul_embed_eq_reduced {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (ρ : Op V) (X : Op (S : Set V)) :
    (ρ * embed (Subtype.val : ↥(S : Set V) → V) X).trace = (reduced (S : Set V) ρ * X).trace := by
  classical
  let e : Conf V ≃ Conf (S : Set V) × Conf ((S : Set V)ᶜ : Set V) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun p => join (S : Set V) p.1 p.2
      left_inv := fun x => by
        funext i
        by_cases hi : i ∈ (S : Set V)
        · simp [join, hi]
        · simp [join, hi]
      right_inv := fun ⟨a, b⟩ => by
        apply Prod.ext
        · funext ⟨i, hi⟩; simp [join, hi]
        · funext ⟨i, hi⟩
          have hni : i ∉ (S : Set V) := hi
          simp [join, hni] }
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, reduced]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  conv_lhs => arg 2; ext x; arg 2; ext f; rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_symm_mk]
  have hinner (x : Conf (S : Set V)) (f : Conf ((S : Set V)ᶜ : Set V)) :
      (∑ y : Conf (S : Set V), ∑ g : Conf ((S : Set V)ᶜ : Set V),
        ρ (join (S : Set V) x f) (join (S : Set V) y g) *
          embed (Subtype.val : ↥(S : Set V) → V) X (join (S : Set V) y g) (join (S : Set V) x f)) =
      ∑ y : Conf (S : Set V), ρ (join (S : Set V) x f) (join (S : Set V) y f) * X y x := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single f]
    · have hout : ∀ j : V, (∀ a : ↥(S : Set V), j ≠ a.1) → join (S : Set V) y f j = join (S : Set V) x f j := by
        intro j hj
        have hjS : j ∉ (S : Set V) := fun h => hj ⟨j, h⟩ rfl
        simp [join, hjS]
      have hcomp (z : Conf (S : Set V)) : join (S : Set V) z f ∘ Subtype.val = z := by
        funext ⟨j, hj⟩; simp [join, hj]
      rw [embed, if_pos hout, hcomp, hcomp]
    · intro g _ hgf
      have hout : ¬ ∀ j : V, (∀ a : ↥(S : Set V), j ≠ a.1) → join (S : Set V) y g j = join (S : Set V) x f j := by
        intro h
        apply hgf
        funext ⟨j, hj⟩
        have hnj : j ∉ (S : Set V) := hj
        have h1 := h j (fun a ha => hnj (ha ▸ a.2))
        simpa [join, hnj] using h1
      rw [embed, if_neg hout, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hinner, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_comm

private theorem stripState_eq_kron_stripOneState {D : ℕ}
    (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) (p : Fin D → ℝ) (x y : Conf Window) :
    stripState B p x y =
      stripOneState B (diagonal (fun a => (p a : ℂ))) (fun m => x (stripWindowSite 0 m)) (fun m => y (stripWindowSite 0 m)) *
      stripOneState B (diagonal (fun a => (p a : ℂ))) (fun m => x (stripWindowSite 1 m)) (fun m => y (stripWindowSite 1 m)) := by
  have hprod (k : Fin 2) (s : Conf Window) :
      cellTensor B (s ∘ windowSite k 0) * cellTensor B (s ∘ windowSite k 1) =
        (List.ofFn fun m : Fin 48 => B (Fin.ofNat 24 m.1) (s (stripWindowSite k m))).prod := by
    unfold cellTensor
    rw [← List.prod_append]
    congr 1
  simp only [stripState, Fin.prod_univ_two, stripOneState]
  congr 1
  · rw [Matrix.mul_assoc (diagonal _), hprod 0 x, Matrix.mul_assoc _ (cellTensor B _ )ᴴ,
      ← Matrix.conjTranspose_mul, hprod 0 y]
  · rw [Matrix.mul_assoc (diagonal _), hprod 1 x, Matrix.mul_assoc _ (cellTensor B _ )ᴴ,
      ← Matrix.conjTranspose_mul, hprod 1 y]

/-- Step 4 energy shift bound for one strip: replacing boundary matrix `σ₁` by `σ₂` with
`σ₁ - σ₂ = P - Q`, `P, Q ≥ 0`, `Tr P, Tr Q ≤ δ`, changes the expectation of any `exchange u v`
by at most `δ`. -/
private theorem abs_sub_energy_one_strip {D : ℕ}
    {B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ} (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1)
    {i₀ i₁ : ℕ} (h₁ : i₁ < 48) (A : Finset (Fin 48)) (hA : ∀ m ∈ A, i₀ ≤ m.1 ∧ m.1 ≤ i₁)
    {σ₁ σ₂ P Q : Matrix (Fin D) (Fin D) ℂ} {δ : ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hPQ : σ₁ - σ₂ = P - Q)
    (hPδ : P.trace.re ≤ δ) (hQδ : Q.trace.re ≤ δ) (htr : σ₁.trace = σ₂.trace)
    {X : Op (A : Set (Fin 48))} (hX0 : (X + (3 / 4 : ℂ) • 1).PosSemidef)
    (hX1 : ((1 / 4 : ℂ) • 1 - X).PosSemidef) :
    |(shiftedReduced B σ₁ i₀ i₁ h₁ A * X).trace.re -
      (shiftedReduced B σ₂ i₀ i₁ h₁ A * X).trace.re| ≤ δ := by
  let Y : Op (A : Set (Fin 48)) := X + (3 / 4 : ℂ) • 1
  have hY0 : Y.PosSemidef := hX0
  have hY1 : (1 - Y).PosSemidef := by
    have : 1 - Y = (1 / 4 : ℂ) • 1 - X := by
      ext a b; by_cases hab : a = b <;> simp [Y, hab] <;> ring
    rwa [this]
  have hshift_Y : (shiftedReduced B σ₁ i₀ i₁ h₁ A * X).trace.re -
      (shiftedReduced B σ₂ i₀ i₁ h₁ A * X).trace.re =
      (shiftedReduced B P i₀ i₁ h₁ A * Y).trace.re -
      (shiftedReduced B Q i₀ i₁ h₁ A * Y).trace.re := by
    have htr1 : (shiftedReduced B (σ₁ - σ₂) i₀ i₁ h₁ A * ((3 / 4 : ℂ) • 1)).trace = 0 := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, trace_shiftedReduced hB _ h₁ A hA,
        Matrix.trace_sub, htr, sub_self, smul_zero]
    have h1 : (shiftedReduced B σ₁ i₀ i₁ h₁ A * X - shiftedReduced B σ₂ i₀ i₁ h₁ A * X).trace =
        (shiftedReduced B (σ₁ - σ₂) i₀ i₁ h₁ A * Y).trace := by
      rw [← sub_mul, ← shiftedReduced_sub, show Y = X + (3 / 4 : ℂ) • 1 from rfl, mul_add,
        Matrix.trace_add, htr1, add_zero]
    have h2 : shiftedReduced B (σ₁ - σ₂) i₀ i₁ h₁ A =
        shiftedReduced B P i₀ i₁ h₁ A - shiftedReduced B Q i₀ i₁ h₁ A := by
      rw [hPQ, shiftedReduced_sub]
    rw [h2, sub_mul, Matrix.trace_sub] at h1
    have hre := congrArg Complex.re h1
    simpa only [Matrix.trace_sub, Complex.sub_re] using hre
  have hP_lo : 0 ≤ (shiftedReduced B P i₀ i₁ h₁ A * Y).trace.re := by
    have := trace_mul_mono (shiftedReduced_posSemidef B hP h₁ A hA) (by simpa using hY0 : (Y - 0).PosSemidef)
    simpa using this
  have hP_hi : (shiftedReduced B P i₀ i₁ h₁ A * Y).trace.re ≤ P.trace.re := by
    have := trace_mul_mono (shiftedReduced_posSemidef B hP h₁ A hA) hY1
    simpa [Matrix.mul_one, trace_shiftedReduced hB P h₁ A hA] using this
  have hQ_lo : 0 ≤ (shiftedReduced B Q i₀ i₁ h₁ A * Y).trace.re := by
    have := trace_mul_mono (shiftedReduced_posSemidef B hQ h₁ A hA) (by simpa using hY0 : (Y - 0).PosSemidef)
    simpa using this
  have hQ_hi : (shiftedReduced B Q i₀ i₁ h₁ A * Y).trace.re ≤ Q.trace.re := by
    have := trace_mul_mono (shiftedReduced_posSemidef B hQ h₁ A hA) hY1
    simpa [Matrix.mul_one, trace_shiftedReduced hB Q h₁ A hA] using this
  rw [hshift_Y, abs_le]
  constructor <;> linarith

/-- Step 4 energy shift bound for two strips (product `kronMat ρ₀ ρ₁` conjugated by unitary `G`):
replacing `σ₀` by `σ_{i₀}` on strip 0 and `σ₀` by `σ_{i₁}` on strip 1 changes the expectation
by at most `2 * δ`. -/
private theorem abs_sub_energy_two_strips {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {ρ₀ ρ₀' P₀ Q₀ : Matrix α α ℂ} {ρ₁ ρ₁' P₁ Q₁ : Matrix β β ℂ} {δ : ℝ}
    (hρ₀ : IsState ρ₀) (hρ₁' : IsState ρ₁')
    (hP₀ : P₀.PosSemidef) (hQ₀ : Q₀.PosSemidef) (hdiff₀ : ρ₀ - ρ₀' = P₀ - Q₀)
    (hP₀δ : P₀.trace.re ≤ δ) (hQ₀δ : Q₀.trace.re ≤ δ) (htr₀ : ρ₀.trace = ρ₀'.trace)
    (hP₁ : P₁.PosSemidef) (hQ₁ : Q₁.PosSemidef) (hdiff₁ : ρ₁ - ρ₁' = P₁ - Q₁)
    (hP₁δ : P₁.trace.re ≤ δ) (hQ₁δ : Q₁.trace.re ≤ δ) (htr₁ : ρ₁.trace = ρ₁'.trace)
    {X : Matrix (α × β) (α × β) ℂ}
    (hX0 : (X + (3 / 4 : ℂ) • 1).PosSemidef) (hX1 : ((1 / 4 : ℂ) • 1 - X).PosSemidef) :
    |(kronMat ρ₀ ρ₁ * X).trace.re - (kronMat ρ₀' ρ₁' * X).trace.re| ≤ 2 * δ := by
  let Y : Matrix (α × β) (α × β) ℂ := X + (3 / 4 : ℂ) • 1
  have hY0 : Y.PosSemidef := hX0
  have hY1 : (1 - Y).PosSemidef := by
    have : 1 - Y = (1 / 4 : ℂ) • 1 - X := by
      ext a b; by_cases hab : a = b <;> simp [Y, hab] <;> ring
    rwa [this]
  have hkron_psd {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
      (kronMat A B).PosSemidef := by
    obtain ⟨CA, hCA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
    obtain ⟨CB, hCB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
    rw [Matrix.star_eq_conjTranspose] at hCA hCB
    have hmul : kronMat A B = (kronMat CA CB)ᴴ * kronMat CA CB := by
      ext x y
      simp only [kronMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      rw [hCA, hCB]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by simp only [star_mul']; ring
    rw [hmul]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hkron_tr (A : Matrix α α ℂ) (B : Matrix β β ℂ) : (kronMat A B).trace = A.trace * B.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, kronMat, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  have hkron_sub_left (A₁ A₂ : Matrix α α ℂ) (B : Matrix β β ℂ) :
      kronMat (A₁ - A₂) B = kronMat A₁ B - kronMat A₂ B := by
    ext x y; simp [kronMat]; ring
  have hkron_sub_right (A : Matrix α α ℂ) (B₁ B₂ : Matrix β β ℂ) :
      kronMat A (B₁ - B₂) = kronMat A B₁ - kronMat A B₂ := by
    ext x y; simp [kronMat]; ring
  have hstep_right : |(kronMat ρ₀ ρ₁ * X).trace.re - (kronMat ρ₀ ρ₁' * X).trace.re| ≤ δ := by
    have htr_z : (kronMat ρ₀ (ρ₁ - ρ₁') * ((3 / 4 : ℂ) • 1)).trace = 0 := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hkron_tr, Matrix.trace_sub, htr₁,
        sub_self, mul_zero, smul_zero]
    have heq : (kronMat ρ₀ ρ₁ * X).trace.re - (kronMat ρ₀ ρ₁' * X).trace.re =
        (kronMat ρ₀ P₁ * Y).trace.re - (kronMat ρ₀ Q₁ * Y).trace.re := by
      have h1 : (kronMat ρ₀ ρ₁ * X - kronMat ρ₀ ρ₁' * X).trace = (kronMat ρ₀ (ρ₁ - ρ₁') * Y).trace := by
        rw [← sub_mul, ← hkron_sub_right, show Y = X + (3 / 4 : ℂ) • 1 from rfl, mul_add,
          Matrix.trace_add, htr_z, add_zero]
      rw [hdiff₁, hkron_sub_right, sub_mul, Matrix.trace_sub] at h1
      simpa only [Matrix.trace_sub, Complex.sub_re] using congrArg Complex.re h1
    have h1 := trace_mul_mono (hkron_psd hρ₀.1 hP₁) (by simpa using hY0 : (Y - 0).PosSemidef)
    have h2 := trace_mul_mono (hkron_psd hρ₀.1 hP₁) hY1
    have h3 := trace_mul_mono (hkron_psd hρ₀.1 hQ₁) (by simpa using hY0 : (Y - 0).PosSemidef)
    have h4 := trace_mul_mono (hkron_psd hρ₀.1 hQ₁) hY1
    simp only [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re] at h1 h3
    simp only [Matrix.mul_one, hkron_tr, hρ₀.2, one_mul] at h2 h4
    rw [heq, abs_le]; constructor <;> linarith
  have hstep_left : |(kronMat ρ₀ ρ₁' * X).trace.re - (kronMat ρ₀' ρ₁' * X).trace.re| ≤ δ := by
    have htr_z : (kronMat (ρ₀ - ρ₀') ρ₁' * ((3 / 4 : ℂ) • 1)).trace = 0 := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hkron_tr, Matrix.trace_sub, htr₀,
        sub_self, zero_mul, smul_zero]
    have heq : (kronMat ρ₀ ρ₁' * X).trace.re - (kronMat ρ₀' ρ₁' * X).trace.re =
        (kronMat P₀ ρ₁' * Y).trace.re - (kronMat Q₀ ρ₁' * Y).trace.re := by
      have h1 : (kronMat ρ₀ ρ₁' * X - kronMat ρ₀' ρ₁' * X).trace = (kronMat (ρ₀ - ρ₀') ρ₁' * Y).trace := by
        rw [← sub_mul, ← hkron_sub_left, show Y = X + (3 / 4 : ℂ) • 1 from rfl, mul_add,
          Matrix.trace_add, htr_z, add_zero]
      rw [hdiff₀, hkron_sub_left, sub_mul, Matrix.trace_sub] at h1
      simpa only [Matrix.trace_sub, Complex.sub_re] using congrArg Complex.re h1
    have h1 := trace_mul_mono (hkron_psd hP₀ hρ₁'.1) (by simpa using hY0 : (Y - 0).PosSemidef)
    have h2 := trace_mul_mono (hkron_psd hP₀ hρ₁'.1) hY1
    have h3 := trace_mul_mono (hkron_psd hQ₀ hρ₁'.1) (by simpa using hY0 : (Y - 0).PosSemidef)
    have h4 := trace_mul_mono (hkron_psd hQ₀ hρ₁'.1) hY1
    simp only [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re] at h1 h3
    simp only [Matrix.mul_one, hkron_tr, hρ₁'.2, mul_one] at h2 h4
    rw [heq, abs_le]; constructor <;> linarith
  have htri : |(kronMat ρ₀ ρ₁ * X).trace.re - (kronMat ρ₀' ρ₁' * X).trace.re| ≤
      |(kronMat ρ₀ ρ₁ * X).trace.re - (kronMat ρ₀ ρ₁' * X).trace.re| +
      |(kronMat ρ₀ ρ₁' * X).trace.re - (kronMat ρ₀' ρ₁' * X).trace.re| := by
    have : (kronMat ρ₀ ρ₁ * X).trace.re - (kronMat ρ₀' ρ₁' * X).trace.re =
        ((kronMat ρ₀ ρ₁ * X).trace.re - (kronMat ρ₀ ρ₁' * X).trace.re) +
        ((kronMat ρ₀ ρ₁' * X).trace.re - (kronMat ρ₀' ρ₁' * X).trace.re) := by ring
    rw [this]; exact abs_add_le _ _
  linarith

private theorem bondEnergy_abs_sub_le_noGate {D : ℕ}
    {B Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}
    {Tinv : Fin 24 → Matrix (Fin D) (Fin D) ℂ}
    {p : Fin 24 → Fin D → ℝ} {ε_drift : Fin 24 → ℝ}
    {G Gtilde : Op (Fin 2 × Fin 4)} {β d u_res δ : ℝ}
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1)
    (hTinv_herm : ∀ i, (Tinv i).IsHermitian)
    (hBtilde : ∀ i s, Btilde i s = Tinv i * B i s)
    (hTinv_op : ∀ i, OpNormLE (Tinv i - 1) (0.51 * β))
    (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (hε0 : ∀ i, 0 ≤ ε_drift i)
    (hdrift : ∀ i, TraceNormLE (∑ s, (B i s)ᴴ * diagonal (fun a => (p i a : ℂ)) * B i s -
      diagonal (fun a => (p (i + 1) a : ℂ))) (ε_drift i))
    (hsum : ∑ i, ε_drift i ≤ δ)
    (hG : Gᴴ * G = 1)
    (hβ0 : 0 ≤ β) (hβ50 : β ≤ 1 / 50) (hu0 : 0 ≤ u_res)
    (hsmall_step : 60 * stepBudget D β u_res ≤ 1)
    {u v : Window} {ref : ℝ}
    (heval : RoundedBondEval Btilde p Gtilde u_res u v ref)
    (hcls : classifyBond u v = .noGate) :
    let cls := classifyBond u v
    let ε := entryBudget D β u_res
    let ρ := seamGates G * stripState B (p 0) * (seamGates G)ᴴ
    |(ρ * exchange u v).trace.re - ref| ≤
      (3 / 4 : ℝ) * ((bondFactor cls : ℝ) * ε + if bondMeetsGate cls then 12 * d else 0) +
        (bondStrips cls : ℝ) * δ := by
  classical
  dsimp only
  set ε := entryBudget D β u_res
  set ρ := seamGates G * stripState B (p 0) * (seamGates G)ᴴ
  have hε_nn : 0 ≤ ε := by unfold ε entryBudget stepBudget; positivity
  have hdiag_state (i : Fin 24) : IsState (diagonal (fun a => (p i a : ℂ))) :=
    ⟨Matrix.PosSemidef.diagonal fun a => by rw [Complex.le_def]; simp [hp0 i a],
      by simp [Matrix.trace_diagonal, ← Complex.ofReal_sum, hp1 i]⟩
  have huv : u ≠ v := heval.ne
  have hev := heval.eval_case
  rw [hcls] at hev ⊢
  rcases hev with ⟨k, i₀, i₁, h₀₁, h₁, A, hA_range, hA_card, hu, hv, ρtilde, hround, href⟩
  -- Neither gate meets `u` or `v`, so `seamGates G` commutes with `exchange u v` and cancels!
  have hnot0 : inGate0 u = false ∧ inGate0 v = false := by
    unfold classifyBond at hcls
    cases h1 : inGate0 u <;> cases h2 : inGate0 v <;> cases h3 : inGate1 u <;> cases h4 : inGate1 v <;>
      simp [h1, h2, h3, h4] at hcls ⊢
  have hnot1 : inGate1 u = false ∧ inGate1 v = false := by
    unfold classifyBond at hcls
    cases h1 : inGate0 u <;> cases h2 : inGate0 v <;> cases h3 : inGate1 u <;> cases h4 : inGate1 v <;>
      simp [h1, h2, h3, h4] at hcls ⊢
  have hcommG : seamGates G * exchange u v = exchange u v * seamGates G := by
    have hcomm_one {φ : Fin 2 × Fin 4 → Window} (hnu : ∀ q, φ q ≠ u) (hnv : ∀ q, φ q ≠ v) :
        embed φ G * exchange u v = exchange u v * embed φ G := by
      let ι : Fin 2 → Window := ![u, v]
      have hex : exchange u v = embed ι (exchange 0 1) := by
        have hinj : Function.Injective ι := by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp only [ι, Matrix.cons_val_zero, Matrix.cons_val_one] at hab <;> first | rfl | exact (huv hab).elim | exact (huv hab.symm).elim
        simpa [ι] using (embed_exchange hinj (0 : Fin 2) 1).symm
      rw [hex]
      exact embed_commute_disjoint (fun q a => by fin_cases a; exact hnu q; exact hnv q) G _
    have h0 : embed gateMap0 G * exchange u v = exchange u v * embed gateMap0 G :=
      hcomm_one (fun q h => by have := (gateMap0_range_iff u).mp ⟨q, h⟩; simp [hnot0.1] at this)
        (fun q h => by have := (gateMap0_range_iff v).mp ⟨q, h⟩; simp [hnot0.2] at this)
    have h1 : embed gateMap1 G * exchange u v = exchange u v * embed gateMap1 G :=
      hcomm_one (fun q h => by have := (gateMap1_range_iff u).mp ⟨q, h⟩; simp [hnot1.1] at this)
        (fun q h => by have := (gateMap1_range_iff v).mp ⟨q, h⟩; simp [hnot1.2] at this)
    unfold seamGates
    calc embed gateMap0 G * embed gateMap1 G * exchange u v
        = embed gateMap0 G * (exchange u v * embed gateMap1 G) := by rw [Matrix.mul_assoc, h1]
      _ = exchange u v * (embed gateMap0 G * embed gateMap1 G) := by rw [← Matrix.mul_assoc, h0, Matrix.mul_assoc]
  have hseamU : (seamGates G)ᴴ * seamGates G = 1 := by
    have hseam_eq : seamGates G = embed gateMap0 G * embed gateMap1 G := rfl
    rw [hseam_eq]
    have h0 := embed_unitary gateMap0_injective hG
    have h1 := embed_unitary gateMap1_injective hG
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (embed gateMap0 G)ᴴ, h0, Matrix.one_mul, h1]
  have htr_nogate : (ρ * exchange u v).trace = (stripState B (p 0) * exchange u v).trace := by
    simp only [ρ]
    calc (seamGates G * stripState B (p 0) * (seamGates G)ᴴ * exchange u v).trace
        = (stripState B (p 0) * ((seamGates G)ᴴ * exchange u v * seamGates G)).trace := by
          rw [Matrix.mul_assoc (seamGates G), Matrix.mul_assoc (seamGates G), Matrix.trace_mul_comm (seamGates G)]
          simp only [Matrix.mul_assoc]
      _ = (stripState B (p 0) * exchange u v).trace := by
          rw [Matrix.mul_assoc (seamGates G)ᴴ, ← hcommG, ← Matrix.mul_assoc (seamGates G)ᴴ, hseamU, Matrix.one_mul]
  -- Reduce `stripState B (p 0)` onto the subset `A` of strip `k`.
  let mu : ↥(A : Set (Fin 48)) := ⟨Classical.choose hu, (Classical.choose_spec hu).1⟩
  let mv : ↥(A : Set (Fin 48)) := ⟨Classical.choose hv, (Classical.choose_spec hv).1⟩
  have hmu : stripWindowSite k mu.1 = u := (Classical.choose_spec hu).2
  have hmv : stripWindowSite k mv.1 = v := (Classical.choose_spec hv).2
  have hmuv : mu ≠ mv := fun h => huv (by rw [← hmu, ← hmv, h])
  have htr_red : (stripState B (p 0) * exchange u v).trace =
      (reduced (A : Set (Fin 48)) (stripOneState B (diagonal (fun a => (p 0 a : ℂ)))) *
        exchange mu mv).trace := by
    let φ : ↥(A : Set (Fin 48)) → Window := fun m => stripWindowSite k m.1
    have hφ : Function.Injective φ := fun a b hab => by
      apply Subtype.ext
      have h := stripWindowEquiv.injective (show stripWindowEquiv (k, a.1) = stripWindowEquiv (k, b.1) from hab)
      exact congrArg Prod.snd h
    have hex_emb : exchange u v = embed φ (exchange mu mv) := by
      simpa [φ, hmu, hmv] using (embed_exchange hφ mu mv).symm
    rw [hex_emb]
    -- Trace out the other strip (trace = 1) and sites outside `A` on strip `k`!
    have hsw0 (m : Fin 48) : stripWindowEquiv.symm (stripWindowSite 0 m) = (0, m) :=
      stripWindowEquiv.left_inv (0, m)
    have hsw1 (m : Fin 48) : stripWindowEquiv.symm (stripWindowSite 1 m) = (1, m) :=
      stripWindowEquiv.left_inv (1, m)
    let eWin : Conf Window ≃ Conf (Fin 48) × Conf (Fin 48) :=
      { toFun := fun x => (fun m => x (stripWindowSite 0 m), fun m => x (stripWindowSite 1 m))
        invFun := fun q w => let s := stripWindowEquiv.symm w; if s.1 = 0 then q.1 s.2 else q.2 s.2
        left_inv := fun x => by
          funext w
          have hw : stripWindowSite (stripWindowEquiv.symm w).1 (stripWindowEquiv.symm w).2 = w :=
            stripWindowEquiv.apply_symm_apply w
          generalize hs : (stripWindowEquiv.symm w).1 = a
          fin_cases a
          · simpa [hs] using congrArg x hw
          · simpa [hs] using congrArg x hw
        right_inv := fun ⟨x₀, x₁⟩ => by
          apply Prod.ext
          · funext m; simp [hsw0 m]
          · funext m; simp [hsw1 m] }
    have htr_one : (stripOneState B (diagonal (fun a => (p 0 a : ℂ)))).trace = 1 := by
      have h0 := mps_partial_trace (fun m : Fin 48 => Fin.ofNat 24 m.1) B ∅
        (diagonal (fun a => (p 0 a : ℂ))) (fun m => (Finset.notMem_empty _ m.2).elim)
        (fun m => (Finset.notMem_empty _ m.2).elim)
      have hdiag1 : (diagonal (fun a => (p 0 a : ℂ))).trace = 1 := (hdiag_state 0).2
      let e0 : Conf ((∅ : Finset (Fin 48))ᶜ : Set (Fin 48)) ≃ Conf (Fin 48) :=
        { toFun := fun e m => e ⟨m, Finset.notMem_empty _⟩
          invFun := fun x m => x m.1
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      change (∑ x : Conf (Fin 48), stripOneState B (diagonal (fun a => (p 0 a : ℂ))) x x) = 1
      rw [← e0.sum_comp]
      have hjoin (e : Conf ((∅ : Finset (Fin 48))ᶜ : Set (Fin 48))) (m : Fin 48) :
          join ((∅ : Finset (Fin 48)) : Set (Fin 48)) (fun i => (Finset.notMem_empty _ i.2).elim) e m = e0 e m := by
        simp [join, e0]
      simp_rw [stripOneState, ← hjoin]
      rw [h0, trace_leftChain_none hB, hdiag1]
      intro q hq; simp only [List.mem_ofFn] at hq; rcases hq with ⟨r, rfl⟩; simp
    have hfactor : (stripState B (p 0) * embed φ (exchange mu mv)).trace =
        (stripOneState B (diagonal (fun a => (p 0 a : ℂ))) *
          embed (Subtype.val : ↥(A : Set (Fin 48)) → Fin 48) (exchange mu mv)).trace := by
      let ρ₁ := stripOneState B (diagonal (fun a => (p 0 a : ℂ)))
      let E₁ := embed (Subtype.val : ↥(A : Set (Fin 48)) → Fin 48) (exchange mu mv)
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [← eWin.symm.sum_comp, Fintype.sum_prod_type]
      conv_lhs => arg 2; ext x₀; arg 2; ext x₁; rw [← eWin.symm.sum_comp, Fintype.sum_prod_type]
      have hcomp0 (x₀ x₁ : Conf (Fin 48)) : (fun m => eWin.symm (x₀, x₁) (stripWindowSite 0 m)) = x₀ := by
        funext m; simp [eWin, hsw0 m]
      have hcomp1 (x₀ x₁ : Conf (Fin 48)) : (fun m => eWin.symm (x₀, x₁) (stripWindowSite 1 m)) = x₁ := by
        funext m; simp [eWin, hsw1 m]
      fin_cases k
      · -- Strip 0
        have hemb (x₀ x₁ y₀ y₁ : Conf (Fin 48)) :
            embed φ (exchange mu mv) (eWin.symm (y₀, y₁)) (eWin.symm (x₀, x₁)) =
              if y₁ = x₁ then E₁ y₀ x₀ else 0 := by
          unfold E₁
          unfold embed
          have hcond : (∀ j : Window, (∀ a : ↥(A : Set (Fin 48)), j ≠ φ a) →
              eWin.symm (y₀, y₁) j = eWin.symm (x₀, x₁) j) ↔
              (y₁ = x₁ ∧ ∀ m : Fin 48, (∀ a : ↥(A : Set (Fin 48)), m ≠ a.1) → y₀ m = x₀ m) := by
            constructor
            · intro h
              refine ⟨funext fun m => ?_, fun m hm => ?_⟩
              · have hne : ∀ a : ↥(A : Set (Fin 48)), stripWindowSite 1 m ≠ φ a := fun a ha => by
                  have h1 := congrArg Prod.fst (stripWindowEquiv.injective (show stripWindowEquiv (1, m) = stripWindowEquiv (0, a.1) from ha))
                  simp at h1
                simpa [eWin, hsw1 m] using h (stripWindowSite 1 m) hne
              · have hne : ∀ a : ↥(A : Set (Fin 48)), stripWindowSite 0 m ≠ φ a := fun a ha =>
                  hm a (congrArg Prod.snd (stripWindowEquiv.injective (show stripWindowEquiv (0, m) = stripWindowEquiv (0, a.1) from ha)))
                simpa [eWin, hsw0 m] using h (stripWindowSite 0 m) hne
            · rintro ⟨hy1, hy0⟩ j hj
              have hjs := stripWindowEquiv.apply_symm_apply j
              rw [← hjs]
              generalize hsp : stripWindowEquiv.symm j = sp at hjs ⊢
              rcases sp with ⟨s, m⟩
              fin_cases s
              · have hm : ∀ a : ↥(A : Set (Fin 48)), m ≠ a.1 := fun a h => hj a (by rw [← hjs, h]; rfl)
                simpa [eWin, hsw0 m] using hy0 m hm
              · simpa [eWin, hsw1 m] using congrFun hy1 m
          have hcompA (z₀ z₁ : Conf (Fin 48)) : eWin.symm (z₀, z₁) ∘ φ = z₀ ∘ Subtype.val := by
            funext a; simp [φ, eWin, hsw0 a.1]
          by_cases hy1 : y₁ = x₁
          · rw [if_pos hy1]
            by_cases hy0 : ∀ m : Fin 48, (∀ a : ↥(A : Set (Fin 48)), m ≠ a.1) → y₀ m = x₀ m
            · rw [if_pos (hcond.mpr ⟨hy1, hy0⟩), if_pos hy0, hcompA, hcompA]
            · rw [if_neg (fun h => hy0 (hcond.mp h).2), if_neg hy0]
          · rw [if_neg hy1, if_neg (fun h => hy1 (hcond.mp h).1)]
        simp_rw [stripState_eq_kron_stripOneState, hcomp0, hcomp1, hemb]
        have hsum : (∑ x₀ : Conf (Fin 48), ∑ x₁ : Conf (Fin 48), ∑ y₀ : Conf (Fin 48), ∑ y₁ : Conf (Fin 48),
            ρ₁ x₀ y₀ * ρ₁ x₁ y₁ * if y₁ = x₁ then E₁ y₀ x₀ else 0) =
            (∑ x₀ : Conf (Fin 48), ∑ y₀ : Conf (Fin 48), ρ₁ x₀ y₀ * E₁ y₀ x₀) *
              (∑ x₁ : Conf (Fin 48), ρ₁ x₁ x₁) := by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₀ _ => ?_
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₀ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₁ _ => by ring
        rw [hsum]
        have htr1 : (∑ x₁ : Conf (Fin 48), ρ₁ x₁ x₁) = 1 := htr_one
        rw [htr1, mul_one]
      · -- Strip 1
        have hemb (x₀ x₁ y₀ y₁ : Conf (Fin 48)) :
            embed φ (exchange mu mv) (eWin.symm (y₀, y₁)) (eWin.symm (x₀, x₁)) =
              if y₀ = x₀ then E₁ y₁ x₁ else 0 := by
          unfold E₁
          unfold embed
          have hcond : (∀ j : Window, (∀ a : ↥(A : Set (Fin 48)), j ≠ φ a) →
              eWin.symm (y₀, y₁) j = eWin.symm (x₀, x₁) j) ↔
              (y₀ = x₀ ∧ ∀ m : Fin 48, (∀ a : ↥(A : Set (Fin 48)), m ≠ a.1) → y₁ m = x₁ m) := by
            constructor
            · intro h
              refine ⟨funext fun m => ?_, fun m hm => ?_⟩
              · have hne : ∀ a : ↥(A : Set (Fin 48)), stripWindowSite 0 m ≠ φ a := fun a ha => by
                  have h1 := congrArg Prod.fst (stripWindowEquiv.injective (show stripWindowEquiv (0, m) = stripWindowEquiv (1, a.1) from ha))
                  simp at h1
                simpa [eWin, hsw0 m] using h (stripWindowSite 0 m) hne
              · have hne : ∀ a : ↥(A : Set (Fin 48)), stripWindowSite 1 m ≠ φ a := fun a ha =>
                  hm a (congrArg Prod.snd (stripWindowEquiv.injective (show stripWindowEquiv (1, m) = stripWindowEquiv (1, a.1) from ha)))
                simpa [eWin, hsw1 m] using h (stripWindowSite 1 m) hne
            · rintro ⟨hy0, hy1⟩ j hj
              have hjs := stripWindowEquiv.apply_symm_apply j
              rw [← hjs]
              generalize hsp : stripWindowEquiv.symm j = sp at hjs ⊢
              rcases sp with ⟨s, m⟩
              fin_cases s
              · simpa [eWin, hsw0 m] using congrFun hy0 m
              · have hm : ∀ a : ↥(A : Set (Fin 48)), m ≠ a.1 := fun a h => hj a (by rw [← hjs, h]; rfl)
                simpa [eWin, hsw1 m] using hy1 m hm
          have hcompA (z₀ z₁ : Conf (Fin 48)) : eWin.symm (z₀, z₁) ∘ φ = z₁ ∘ Subtype.val := by
            funext a; simp [φ, eWin, hsw1 a.1]
          by_cases hy0 : y₀ = x₀
          · rw [if_pos hy0]
            by_cases hy1 : ∀ m : Fin 48, (∀ a : ↥(A : Set (Fin 48)), m ≠ a.1) → y₁ m = x₁ m
            · rw [if_pos (hcond.mpr ⟨hy0, hy1⟩), if_pos hy1, hcompA, hcompA]
            · rw [if_neg (fun h => hy1 (hcond.mp h).2), if_neg hy1]
          · rw [if_neg hy0, if_neg (fun h => hy0 (hcond.mp h).1)]
        simp_rw [stripState_eq_kron_stripOneState, hcomp0, hcomp1, hemb]
        have hsum : (∑ x₀ : Conf (Fin 48), ∑ x₁ : Conf (Fin 48), ∑ y₀ : Conf (Fin 48), ∑ y₁ : Conf (Fin 48),
            ρ₁ x₀ y₀ * ρ₁ x₁ y₁ * if y₀ = x₀ then E₁ y₁ x₁ else 0) =
            (∑ x₁ : Conf (Fin 48), ∑ y₁ : Conf (Fin 48), ρ₁ x₁ y₁ * E₁ y₁ x₁) *
              (∑ x₀ : Conf (Fin 48), ρ₁ x₀ x₀) := by
          conv_lhs =>
            arg 2; ext x₀; arg 2; ext x₁
            rw [Finset.sum_comm]
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₀ _ => by ring
        rw [hsum]
        have htr1 : (∑ x₀ : Conf (Fin 48), ρ₁ x₀ x₀) = 1 := htr_one
        rw [htr1, mul_one]
    rw [hfactor, trace_mul_embed_eq_reduced]
  rw [htr_nogate, htr_red, reduced_stripOneState_eq_shiftedReduced hB _ h₀₁ h₁ A hA_range, href]
  -- Step 2: entrywise error `≤ ε` between `ρtilde` and `shiftedReduced B (diag (p i₀))`.
  let ρshift := shiftedReduced B (diagonal (fun a => (p (Fin.ofNat 24 i₀) a : ℂ))) i₀ i₁ h₁ A
  have hentry (x y : Conf (A : Set (Fin 48))) : ‖ρtilde x y - ρshift x y‖ ≤ ε := by
    rcases hround x y with ⟨L, R, Xtilde, Ztilde, hLR, hlen, hL, hR, hpair⟩
    have h1 := norm_roundedContraction_sub_exact hB hTinv_herm hBtilde hTinv_op hβ0 hβ50 hu0
      hsmall_step L R hlen (dualTraceNormLE_of_isState (hdiag_state (Fin.ofNat 24 i₀)))
      opNormLE_one hL hR hpair
    simpa only [ρshift, shiftedReduced, hLR, Matrix.mul_one] using h1
  -- Step 3: trace norm error `≤ 8 ε`, times `‖exchange‖ ≤ 3/4`.
  have hstep3 : |(ρshift * exchange mu mv).trace.re - (ρtilde * exchange mu mv).trace.re| ≤
      (3 / 4 : ℝ) * (8 * ε) := by
    have hdt := dualTraceNormLE_of_entry_le hε_nn hentry
    have hAc : Fintype.card ↥(A : Set (Fin 48)) = A.card := by convert Fintype.card_coe A
    have hcard : (Fintype.card (Conf (A : Set (Fin 48))) : ℝ) = (2 : ℝ) ^ 2 := by
      simp only [Conf, Fintype.card_fun, Fintype.card_bool, hAc, hA_card]
      norm_num
    have h8 : Real.sqrt (Fintype.card (Conf (A : Set (Fin 48)))) *
        (Fintype.card (Conf (A : Set (Fin 48))) : ℝ) ≤ 8 := by
      rw [hcard]; exact (site_traceNorm_factor 2).1 rfl
    have hdt8 : DualTraceNormLE (ρtilde - ρshift) (8 * ε) :=
      dualTraceNormLE_mono hdt (mul_le_mul_of_nonneg_right h8 hε_nn)
    have htr_le := norm_trace_mul_le_of_dual hdt8 (opNormLE_exchange hmuv)
    have hre : |(ρshift * exchange mu mv).trace.re - (ρtilde * exchange mu mv).trace.re| ≤
        ‖((ρtilde - ρshift) * exchange mu mv).trace‖ := by
      rw [abs_sub_comm, sub_mul, Matrix.trace_sub, ← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    linarith
  -- Step 4: shifting `transferPrefix` to `diag (p i₀)` costs at most `δ`.
  rcases transferPrefix_drift hB hp1 hε0 hdrift hsum i₀ (by omega) with ⟨P, Q, hP, hQ, hPQ, hPδ, hQδ⟩
  have htr_pre : (transferPrefix B i₀ (diagonal (fun a => (p 0 a : ℂ)))).trace =
      (diagonal (fun a => (p (Fin.ofNat 24 i₀) a : ℂ))).trace := by
    rw [transferPrefix, trace_leftChain_none hB, (hdiag_state 0).2, (hdiag_state (Fin.ofNat 24 i₀)).2]
    intro q hq; simp only [List.mem_ofFn] at hq; rcases hq with ⟨r, rfl⟩; rfl
  have hstep4 : |(shiftedReduced B (transferPrefix B i₀ (diagonal (fun a => (p 0 a : ℂ)))) i₀ i₁ h₁ A *
        exchange mu mv).trace.re - (ρshift * exchange mu mv).trace.re| ≤ δ :=
    abs_sub_energy_one_strip hB h₁ A hA_range hP hQ hPQ hPδ hQδ htr_pre
      (exchange_add_posSemidef hmuv) (quarter_sub_exchange_posSemidef hmuv)
  simp only [bondFactor, bondMeetsGate, Bool.false_eq_true, ↓reduceIte, add_zero, bondStrips,
    Nat.cast_ofNat, Nat.cast_one, one_mul]
  have htri : |(shiftedReduced B (transferPrefix B i₀ (diagonal (fun a => (p 0 a : ℂ)))) i₀ i₁ h₁ A *
        exchange mu mv).trace.re - (ρtilde * exchange mu mv).trace.re| ≤
      |(shiftedReduced B (transferPrefix B i₀ (diagonal (fun a => (p 0 a : ℂ)))) i₀ i₁ h₁ A *
        exchange mu mv).trace.re - (ρshift * exchange mu mv).trace.re| +
      |(ρshift * exchange mu mv).trace.re - (ρtilde * exchange mu mv).trace.re| := by
    have : ∀ a b c : ℝ, |a - c| ≤ |a - b| + |b - c| := fun a b c => by
      rw [show a - c = (a - b) + (b - c) by ring]; exact abs_add_le _ _
    exact this _ _ _
  linarith

private theorem bondEnergy_abs_sub_le_gate {D : ℕ}
    {B Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}
    {Tinv : Fin 24 → Matrix (Fin D) (Fin D) ℂ}
    {p : Fin 24 → Fin D → ℝ} {ε_drift : Fin 24 → ℝ}
    {G Gtilde : Op (Fin 2 × Fin 4)} {β d u_res δ : ℝ}
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1)
    (hTinv_herm : ∀ i, (Tinv i).IsHermitian)
    (hBtilde : ∀ i s, Btilde i s = Tinv i * B i s)
    (hTinv_op : ∀ i, OpNormLE (Tinv i - 1) (0.51 * β))
    (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (hε0 : ∀ i, 0 ≤ ε_drift i)
    (hdrift : ∀ i, TraceNormLE (∑ s, (B i s)ᴴ * diagonal (fun a => (p i a : ℂ)) * B i s -
      diagonal (fun a => (p (i + 1) a : ℂ))) (ε_drift i))
    (hsum : ∑ i, ε_drift i ≤ δ)
    (hG : Gᴴ * G = 1) (hGdiff : OpNormLE (Gtilde - G) (0.51 * d))
    (hβ0 : 0 ≤ β) (hβ50 : β ≤ 1 / 50) (hd0 : 0 ≤ d) (hd50 : d ≤ 1 / 50) (hu0 : 0 ≤ u_res)
    (hsmall_step : 60 * stepBudget D β u_res ≤ 1)
    (hsmall_entry : 12288 * entryBudget D β u_res ≤ 1)
    {u v : Window} {ref : ℝ}
    (heval : RoundedBondEval Btilde p Gtilde u_res u v ref)
    (hng : classifyBond u v ≠ .noGate) :
    let cls := classifyBond u v
    let ε := entryBudget D β u_res
    let ρ := seamGates G * stripState B (p 0) * (seamGates G)ᴴ
    |(ρ * exchange u v).trace.re - ref| ≤
      (3 / 4 : ℝ) * ((bondFactor cls : ℝ) * ε + if bondMeetsGate cls then 12 * d else 0) +
        (bondStrips cls : ℝ) * δ := by
  classical
  dsimp only
  set ε := entryBudget D β u_res
  set ρ := seamGates G * stripState B (p 0) * (seamGates G)ᴴ
  have hε_nn : 0 ≤ ε := by unfold ε entryBudget stepBudget; positivity
  have hdiag_state (i : Fin 24) : IsState (diagonal (fun a => (p i a : ℂ))) :=
    ⟨Matrix.PosSemidef.diagonal fun a => by rw [Complex.le_def]; simp [hp0 i a],
      by simp [Matrix.trace_diagonal, ← Complex.ofReal_sum, hp1 i]⟩
  have huv : u ≠ v := heval.ne
  have hev := heval.eval_case
  have hmg_true : bondMeetsGate (classifyBond u v) = true := by
    cases hc : classifyBond u v with
    | noGate => exact (hng hc).elim
    | oneGateBoth | oneGateOne | twoGates => rfl
  have hbs_two : bondStrips (classifyBond u v) = 2 := by
    cases hc : classifyBond u v with
    | noGate => exact (hng hc).elim
    | oneGateBoth | oneGateOne | twoGates => rfl
  have hbf_le12288 : (bondFactor (classifyBond u v) : ℝ) ≤ 12288 := by
    cases hc : classifyBond u v <;> norm_num [bondFactor]
  have hgate_ev :
    ∃ (i₀ j₀ i₁ j₁ : ℕ) (h₀ : i₀ ≤ j₀) (hj₀ : j₀ < 48) (h₁ : i₁ ≤ j₁) (hj₁ : j₁ < 48)
      (A₀ A₁ : Finset (Fin 48))
      (_ : ∀ m ∈ A₀, i₀ ≤ m.1 ∧ m.1 ≤ j₀)
      (_ : ∀ m ∈ A₁, i₁ ≤ m.1 ∧ m.1 ≤ j₁)
      (_ :
        (classifyBond u v = .oneGateBoth ∧ A₀.card = 4 ∧ A₁.card = 4) ∨
        (classifyBond u v = .oneGateOne ∧ A₀.card ≤ 5 ∧ A₁.card ≤ 5) ∨
        (classifyBond u v = .twoGates ∧ A₀.card = 8 ∧ A₁.card = 8))
      (S : Finset Window)
      (hS_eq : S = A₀.image (stripWindowSite 0) ∪ A₁.image (stripWindowSite 1))
      (huS : u ∈ S) (hvS : v ∈ S)
      (hg0 : (inGate0 u || inGate0 v) = true → ∀ q, gateMap0 q ∈ S)
      (hg1 : (inGate1 u || inGate1 v) = true → ∀ q, gateMap1 q ∈ S)
      (ρtilde₀ : Op (A₀ : Set (Fin 48))) (ρtilde₁ : Op (A₁ : Set (Fin 48))),
      (∀ x y : Conf (A₀ : Set (Fin 48)),
        ∃ (L R : List (Fin 24 × SiteAction)) (Xtilde Ztilde : Matrix (Fin D) (Fin D) ℂ),
          L ++ R = stripMidActions i₀ j₀ hj₀ A₀ x y ∧
          L.length + R.length ≤ 60 ∧
          IsRoundedLeftChain Btilde u_res L (diagonal (fun a => (p (Fin.ofNat 24 i₀) a : ℂ))) Xtilde ∧
          IsRoundedRightChain Btilde u_res R 1 Ztilde ∧
          ‖ρtilde₀ x y - (Xtilde * Ztilde).trace‖ ≤ (D : ℝ) ^ 2 * u_res) ∧
      (∀ x y : Conf (A₁ : Set (Fin 48)),
        ∃ (L R : List (Fin 24 × SiteAction)) (Xtilde Ztilde : Matrix (Fin D) (Fin D) ℂ),
          L ++ R = stripMidActions i₁ j₁ hj₁ A₁ x y ∧
          L.length + R.length ≤ 60 ∧
          IsRoundedLeftChain Btilde u_res L (diagonal (fun a => (p (Fin.ofNat 24 i₁) a : ℂ))) Xtilde ∧
          IsRoundedRightChain Btilde u_res R 1 Ztilde ∧
          ‖ρtilde₁ x y - (Xtilde * Ztilde).trace‖ ≤ (D : ℝ) ^ 2 * u_res) ∧
      let ρtildeS : Op (S : Set Window) := stripKronOp hS_eq ρtilde₀ ρtilde₁
      let Gtilde0 : Op (S : Set Window) :=
        if h : (inGate0 u || inGate0 v) = true then embed (fun q => ⟨gateMap0 q, hg0 h q⟩) Gtilde else 1
      let Gtilde1 : Op (S : Set Window) :=
        if h : (inGate1 u || inGate1 v) = true then embed (fun q => ⟨gateMap1 q, hg1 h q⟩) Gtilde else 1
      let GtildeS : Op (S : Set Window) := Gtilde0 * Gtilde1
      ref = (GtildeS * ρtildeS * GtildeSᴴ *
        exchange (⟨u, huS⟩ : (S : Set Window)) (⟨v, hvS⟩ : (S : Set Window))).trace.re := by
    cases hc : classifyBond u v with
    | noGate => exact (hng hc).elim
    | oneGateBoth | oneGateOne | twoGates => rw [hc] at hev; exact hev
  rcases hgate_ev with ⟨i₀, j₀, i₁, j₁, h₀, hj₀, h₁, hj₁, A₀, A₁, hA₀_range, hA₁_range, hA_sizes,
    S, hS_eq, huS, hvS, hg0, hg1, ρtilde₀, ρtilde₁, hround₀, hround₁, href⟩
  -- Unpack the bijection `eS : S ≃ A₀ ⊕ A₁` and `confEquiv : Conf S ≃ Conf A₀ × Conf A₁`.
  let eS := stripSubsetEquiv hS_eq
  let confEquiv := stripConfEquiv hS_eq
  let ES : Op (S : Set Window) := exchange ⟨u, huS⟩ ⟨v, hvS⟩
  have huvS : (⟨u, huS⟩ : (S : Set Window)) ≠ ⟨v, hvS⟩ := fun h => huv (congrArg Subtype.val h)
  let G0 : Op (S : Set Window) :=
    if h : (inGate0 u || inGate0 v) = true then embed (fun q => ⟨gateMap0 q, hg0 h q⟩) G else 1
  let G1 : Op (S : Set Window) :=
    if h : (inGate1 u || inGate1 v) = true then embed (fun q => ⟨gateMap1 q, hg1 h q⟩) G else 1
  let GS : Op (S : Set Window) := G0 * G1
  let Gtilde0 : Op (S : Set Window) :=
    if h : (inGate0 u || inGate0 v) = true then embed (fun q => ⟨gateMap0 q, hg0 h q⟩) Gtilde else 1
  let Gtilde1 : Op (S : Set Window) :=
    if h : (inGate1 u || inGate1 v) = true then embed (fun q => ⟨gateMap1 q, hg1 h q⟩) Gtilde else 1
  let GtildeS : Op (S : Set Window) := Gtilde0 * Gtilde1
  have hG0_unit : G0ᴴ * G0 = 1 := by
    dsimp only [G0]; split_ifs with h
    · exact embed_unitary (fun a b hab => gateMap0_injective (congrArg Subtype.val hab)) hG
    · simp
  have hG1_unit : G1ᴴ * G1 = 1 := by
    dsimp only [G1]; split_ifs with h
    · exact embed_unitary (fun a b hab => gateMap1_injective (congrArg Subtype.val hab)) hG
    · simp
  have hGS_unit : GSᴴ * GS = 1 := by
    dsimp only [GS]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G0ᴴ, hG0_unit, Matrix.one_mul, hG1_unit]
  have hG0_diff : OpNormLE (Gtilde0 - G0) (0.51 * d) := by
    dsimp only [Gtilde0, G0]; split_ifs with h
    · rw [← embed_sub]
      exact opNormLE_embed (fun a b hab => gateMap0_injective (congrArg Subtype.val hab)) hGdiff
    · simpa using opNormLE_mono opNormLE_zero (by positivity : (0 : ℝ) ≤ 0.51 * d)
  have hG1_diff : OpNormLE (Gtilde1 - G1) (0.51 * d) := by
    dsimp only [Gtilde1, G1]; split_ifs with h
    · rw [← embed_sub]
      exact opNormLE_embed (fun a b hab => gateMap1_injective (congrArg Subtype.val hab)) hGdiff
    · simpa using opNormLE_mono opNormLE_zero (by positivity : (0 : ℝ) ≤ 0.51 * d)
  -- Step A: exact `(ρ * exchange u v).trace = (reduced S (stripState B (p 0)) * (GSᴴ * ES * GS)).trace`
  have htr_S : (ρ * exchange u v).trace =
      (reduced (S : Set Window) (stripState B (p 0)) * (GSᴴ * ES * GS)).trace := by
    have hemb_GS : embed (Subtype.val : ↥(S : Set Window) → Window) (GSᴴ * ES * GS) =
        (seamGates G)ᴴ * exchange u v * seamGates G := by
      have hval_inj : Function.Injective (Subtype.val : ↥(S : Set Window) → Window) := Subtype.val_injective
      rw [← embed_mul hval_inj, ← embed_mul hval_inj, ← embed_conjTranspose, embed_exchange hval_inj]
      have hembG0 : embed (Subtype.val : ↥(S : Set Window) → Window) G0 =
          if (inGate0 u || inGate0 v) = true then embed gateMap0 G else 1 := by
        dsimp only [G0]; split_ifs with h
        · exact embed_embed hval_inj (fun a b hab => gateMap0_injective (congrArg Subtype.val hab)) G
        · exact embed_one _
      have hembG1 : embed (Subtype.val : ↥(S : Set Window) → Window) G1 =
          if (inGate1 u || inGate1 v) = true then embed gateMap1 G else 1 := by
        dsimp only [G1]; split_ifs with h
        · exact embed_embed hval_inj (fun a b hab => gateMap1_injective (congrArg Subtype.val hab)) G
        · exact embed_one _
      have hembGS : embed (Subtype.val : ↥(S : Set Window) → Window) GS =
          (if (inGate0 u || inGate0 v) = true then embed gateMap0 G else 1) *
          (if (inGate1 u || inGate1 v) = true then embed gateMap1 G else 1) := by
        dsimp only [GS]; rw [← embed_mul hval_inj, hembG0, hembG1]
      rw [hembGS]
      have hcomm01 : embed gateMap0 G * embed gateMap1 G = embed gateMap1 G * embed gateMap0 G :=
        embed_commute_disjoint gateMap_disjoint G G
      have hcommE (φ : Fin 2 × Fin 4 → Window) (hnu : ∀ q, φ q ≠ u) (hnv : ∀ q, φ q ≠ v) :
          embed φ G * exchange u v = exchange u v * embed φ G := by
        let ι : Fin 2 → Window := ![u, v]
        have hinj : Function.Injective ι := by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp only [ι, Matrix.cons_val_zero, Matrix.cons_val_one] at hab <;> first | rfl | exact (huv hab).elim | exact (huv hab.symm).elim
        rw [show exchange u v = embed ι (exchange 0 1) from by simpa [ι] using (embed_exchange hinj (0 : Fin 2) 1).symm]
        exact embed_commute_disjoint (fun q a => by fin_cases a; exact hnu q; exact hnv q) G _
      have hU0 := embed_unitary gateMap0_injective hG
      have hU1 := embed_unitary gateMap1_injective hG
      have hseam_eq : seamGates G = embed gateMap0 G * embed gateMap1 G := rfl
      rw [hseam_eq]
      by_cases h0 : (inGate0 u || inGate0 v) = true <;> by_cases h1 : (inGate1 u || inGate1 v) = true
      · simp [h0, h1]
      · simp only [h0, h1, ↓reduceIte, Bool.false_eq_true, Matrix.mul_one]
        have hnot1 : inGate1 u = false ∧ inGate1 v = false := by
          cases a : inGate1 u <;> cases b : inGate1 v <;> simp [a, b] at h1 ⊢
        have hc1 : embed gateMap1 G * exchange u v = exchange u v * embed gateMap1 G :=
          hcommE gateMap1 (fun q h => by have := (gateMap1_range_iff u).mp ⟨q, h⟩; simp [hnot1.1] at this)
            (fun q h => by have := (gateMap1_range_iff v).mp ⟨q, h⟩; simp [hnot1.2] at this)
        rw [Matrix.conjTranspose_mul]
        calc (embed gateMap0 G)ᴴ * exchange u v * embed gateMap0 G
            = (embed gateMap1 G)ᴴ * (embed gateMap1 G * ((embed gateMap0 G)ᴴ * exchange u v * embed gateMap0 G)) := by
              rw [← Matrix.mul_assoc, hU1, Matrix.one_mul]
          _ = (embed gateMap1 G)ᴴ * (embed gateMap0 G)ᴴ * exchange u v * (embed gateMap0 G * embed gateMap1 G) := by
              have hc1' : embed gateMap1 G * (embed gateMap0 G)ᴴ = (embed gateMap0 G)ᴴ * embed gateMap1 G := by
                simpa only [embed_conjTranspose] using
                  embed_commute_disjoint (fun a b => (gateMap_disjoint b a).symm) G Gᴴ
              calc (embed gateMap1 G)ᴴ * (embed gateMap1 G * ((embed gateMap0 G)ᴴ * exchange u v * embed gateMap0 G))
                  = (embed gateMap1 G)ᴴ * ((embed gateMap1 G * (embed gateMap0 G)ᴴ) * exchange u v * embed gateMap0 G) := by
                    simp only [Matrix.mul_assoc]
                _ = (embed gateMap1 G)ᴴ * ((embed gateMap0 G)ᴴ * (embed gateMap1 G * exchange u v) * embed gateMap0 G) := by
                    rw [hc1']; simp only [Matrix.mul_assoc]
                _ = (embed gateMap1 G)ᴴ * ((embed gateMap0 G)ᴴ * exchange u v * (embed gateMap1 G * embed gateMap0 G)) := by
                    rw [hc1]; simp only [Matrix.mul_assoc]
                _ = _ := by rw [← hcomm01]; simp only [Matrix.mul_assoc]
      · simp only [h0, h1, ↓reduceIte, Bool.false_eq_true, Matrix.one_mul]
        have hnot0 : inGate0 u = false ∧ inGate0 v = false := by
          cases a : inGate0 u <;> cases b : inGate0 v <;> simp [a, b] at h0 ⊢
        have hc0 : embed gateMap0 G * exchange u v = exchange u v * embed gateMap0 G :=
          hcommE gateMap0 (fun q h => by have := (gateMap0_range_iff u).mp ⟨q, h⟩; simp [hnot0.1] at this)
            (fun q h => by have := (gateMap0_range_iff v).mp ⟨q, h⟩; simp [hnot0.2] at this)
        rw [hcomm01, Matrix.conjTranspose_mul]
        have hc0' : embed gateMap0 G * (embed gateMap1 G)ᴴ = (embed gateMap1 G)ᴴ * embed gateMap0 G := by
          simpa only [embed_conjTranspose] using
            embed_commute_disjoint gateMap_disjoint G Gᴴ
        calc (embed gateMap1 G)ᴴ * exchange u v * embed gateMap1 G
            = (embed gateMap0 G)ᴴ * (embed gateMap0 G * ((embed gateMap1 G)ᴴ * exchange u v * embed gateMap1 G)) := by
              rw [← Matrix.mul_assoc, hU0, Matrix.one_mul]
          _ = (embed gateMap0 G)ᴴ * ((embed gateMap0 G * (embed gateMap1 G)ᴴ) * exchange u v * embed gateMap1 G) := by
              simp only [Matrix.mul_assoc]
          _ = (embed gateMap0 G)ᴴ * ((embed gateMap1 G)ᴴ * (embed gateMap0 G * exchange u v) * embed gateMap1 G) := by
              rw [hc0']; simp only [Matrix.mul_assoc]
          _ = (embed gateMap0 G)ᴴ * ((embed gateMap1 G)ᴴ * exchange u v * (embed gateMap0 G * embed gateMap1 G)) := by
              rw [hc0]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [hcomm01]; simp only [Matrix.mul_assoc]
      · exfalso
        apply hng
        unfold classifyBond
        simp [h0, h1]
    calc (ρ * exchange u v).trace
        = (stripState B (p 0) * ((seamGates G)ᴴ * exchange u v * seamGates G)).trace := by
          simp only [ρ]
          rw [Matrix.mul_assoc (seamGates G), Matrix.mul_assoc (seamGates G), Matrix.trace_mul_comm (seamGates G)]
          simp only [Matrix.mul_assoc]
      _ = (stripState B (p 0) * embed (Subtype.val : ↥(S : Set Window) → Window) (GSᴴ * ES * GS)).trace := by
          rw [hemb_GS]
      _ = (reduced (S : Set Window) (stripState B (p 0)) * (GSᴴ * ES * GS)).trace :=
          trace_mul_embed_eq_reduced S _ _
  -- Step B: `reduced S (stripState B (p 0))` factors as `kronMat ρpre₀ ρpre₁` under `confEquiv`.
  let ρpre₀ := reduced (A₀ : Set (Fin 48)) (stripOneState B (diagonal (fun a => (p 0 a : ℂ))))
  let ρpre₁ := reduced (A₁ : Set (Fin 48)) (stripOneState B (diagonal (fun a => (p 0 a : ℂ))))
  have hred_kron : reduced (S : Set Window) (stripState B (p 0)) =
      (kronMat ρpre₀ ρpre₁).submatrix confEquiv confEquiv := by
    ext x y
    simp only [reduced, Matrix.submatrix_apply, kronMat, ρpre₀, ρpre₁]
    have hsw0 (m : Fin 48) : stripWindowEquiv.symm (stripWindowSite 0 m) = (0, m) :=
      stripWindowEquiv.left_inv (0, m)
    have hsw1 (m : Fin 48) : stripWindowEquiv.symm (stripWindowSite 1 m) = (1, m) :=
      stripWindowEquiv.left_inv (1, m)
    let eCompl : Conf ((S : Set Window)ᶜ : Set Window) ≃
        Conf ((A₀ : Set (Fin 48))ᶜ : Set (Fin 48)) × Conf ((A₁ : Set (Fin 48))ᶜ : Set (Fin 48)) :=
      { toFun := fun e =>
          (fun m => e ⟨stripWindowSite 0 m.1, fun hS => m.2 (by
            have hS' : stripWindowSite 0 m.1 ∈ A₀.image (stripWindowSite 0) ∪ A₁.image (stripWindowSite 1) := hS_eq ▸ hS
            rcases Finset.mem_union.mp hS' with h0 | h1
            · rcases Finset.mem_image.mp h0 with ⟨m', hm', hm'eq⟩
              have heq := congrArg Prod.snd (stripWindowEquiv.injective (show stripWindowEquiv (0, m') = stripWindowEquiv (0, m.1) from hm'eq))
              dsimp only at heq; exact heq ▸ hm'
            · rcases Finset.mem_image.mp h1 with ⟨m', _, hm'eq⟩
              have h1 := congrArg Prod.fst (stripWindowEquiv.injective (show stripWindowEquiv (1, m') = stripWindowEquiv (0, m.1) from hm'eq))
              simp at h1)⟩,
           fun m => e ⟨stripWindowSite 1 m.1, fun hS => m.2 (by
            have hS' : stripWindowSite 1 m.1 ∈ A₀.image (stripWindowSite 0) ∪ A₁.image (stripWindowSite 1) := hS_eq ▸ hS
            rcases Finset.mem_union.mp hS' with h0 | h1
            · rcases Finset.mem_image.mp h0 with ⟨m', _, hm'eq⟩
              have h1 := congrArg Prod.fst (stripWindowEquiv.injective (show stripWindowEquiv (0, m') = stripWindowEquiv (1, m.1) from hm'eq))
              simp at h1
            · rcases Finset.mem_image.mp h1 with ⟨m', hm', hm'eq⟩
              have heq := congrArg Prod.snd (stripWindowEquiv.injective (show stripWindowEquiv (1, m') = stripWindowEquiv (1, m.1) from hm'eq))
              dsimp only at heq; exact heq ▸ hm')⟩)
        invFun := fun p w =>
          let s := stripWindowEquiv.symm w.1
          if hs : s.1 = 0 then p.1 ⟨s.2, fun hm => w.2 (by
            have hw_eq : stripWindowSite 0 s.2 = w.1 := by
              have h := stripWindowEquiv.apply_symm_apply w.1
              change stripWindowSite s.1 s.2 = w.1 at h
              rwa [hs] at h
            change w.1 ∈ S
            rw [← hw_eq]
            exact hS_eq.symm ▸ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s.2, hm, rfl⟩))⟩
          else p.2 ⟨s.2, fun hm => w.2 (by
            have hs1 : s.1 = 1 := by
              apply Fin.ext; have hlt := s.1.isLt
              have hne : s.1.1 ≠ 0 := fun h => hs (Fin.ext h); omega
            have hw_eq : stripWindowSite 1 s.2 = w.1 := by
              have h := stripWindowEquiv.apply_symm_apply w.1
              change stripWindowSite s.1 s.2 = w.1 at h
              rwa [hs1] at h
            change w.1 ∈ S
            rw [← hw_eq]
            exact hS_eq.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s.2, hm, rfl⟩))⟩
        left_inv := fun e => by
          funext ⟨w, hw⟩
          have hsw : stripWindowSite (stripWindowEquiv.symm w).1 (stripWindowEquiv.symm w).2 = w :=
            stripWindowEquiv.apply_symm_apply w
          by_cases hs : (stripWindowEquiv.symm w).1 = 0
          · simp only [dif_pos hs]; apply congrArg e; apply Subtype.ext
            rwa [hs] at hsw
          · have hs1 : (stripWindowEquiv.symm w).1 = 1 := by
              apply Fin.ext; have hlt := (stripWindowEquiv.symm w).1.isLt
              have hne : (stripWindowEquiv.symm w).1.1 ≠ 0 := fun h => hs (Fin.ext h); omega
            simp only [dif_neg hs]; apply congrArg e; apply Subtype.ext
            rwa [hs1] at hsw
        right_inv := fun ⟨e₀, e₁⟩ => by
          apply Prod.ext
          · funext ⟨m, hm⟩; simp [hsw0 m]
          · funext ⟨m, hm⟩; simp [hsw1 m] }
    rw [← eCompl.symm.sum_comp, Fintype.sum_prod_type]
    have hjoin0 (z : Conf (S : Set Window)) (e₀ : Conf ((A₀ : Set (Fin 48))ᶜ : Set (Fin 48)))
        (e₁ : Conf ((A₁ : Set (Fin 48))ᶜ : Set (Fin 48))) :
        (fun m : Fin 48 => join (S : Set Window) z (eCompl.symm (e₀, e₁)) (stripWindowSite 0 m)) =
          join (A₀ : Set (Fin 48)) (confEquiv z).1 e₀ := by
      funext m
      by_cases hm : m ∈ A₀
      · have hmS : stripWindowSite 0 m ∈ S := by
          rw [hS_eq]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
        simp only [join, Finset.mem_coe, dif_pos hmS, dif_pos hm, confEquiv, stripConfEquiv, Equiv.coe_fn_mk]
        apply congrArg z; apply eS.injective
        change eS ⟨stripWindowSite 0 m, hmS⟩ = eS (eS.symm (Sum.inl ⟨m, hm⟩))
        rw [eS.apply_symm_apply]
        simp [eS, stripSubsetEquiv, hsw0 m]
      · have hmS : stripWindowSite 0 m ∉ S := fun hS => hm (by
          have hS' : stripWindowSite 0 m ∈ A₀.image (stripWindowSite 0) ∪ A₁.image (stripWindowSite 1) := hS_eq ▸ hS
          rcases Finset.mem_union.mp hS' with h0 | h1
          · rcases Finset.mem_image.mp h0 with ⟨m', hm', heq⟩
            have heq' := congrArg Prod.snd (stripWindowEquiv.injective (show stripWindowEquiv (0, m') = stripWindowEquiv (0, m) from heq))
            dsimp only at heq'; exact heq' ▸ hm'
          · rcases Finset.mem_image.mp h1 with ⟨m', _, heq⟩
            have h1 := congrArg Prod.fst (stripWindowEquiv.injective (show stripWindowEquiv (1, m') = stripWindowEquiv (0, m) from heq))
            simp at h1)
        simp [join, hmS, hm, eCompl, hsw0 m]
    have hjoin1 (z : Conf (S : Set Window)) (e₀ : Conf ((A₀ : Set (Fin 48))ᶜ : Set (Fin 48)))
        (e₁ : Conf ((A₁ : Set (Fin 48))ᶜ : Set (Fin 48))) :
        (fun m : Fin 48 => join (S : Set Window) z (eCompl.symm (e₀, e₁)) (stripWindowSite 1 m)) =
          join (A₁ : Set (Fin 48)) (confEquiv z).2 e₁ := by
      funext m
      by_cases hm : m ∈ A₁
      · have hmS : stripWindowSite 1 m ∈ S := by
          rw [hS_eq]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
        simp only [join, Finset.mem_coe, dif_pos hmS, dif_pos hm, confEquiv, stripConfEquiv, Equiv.coe_fn_mk]
        apply congrArg z; apply eS.injective
        change eS ⟨stripWindowSite 1 m, hmS⟩ = eS (eS.symm (Sum.inr ⟨m, hm⟩))
        rw [eS.apply_symm_apply]
        simp [eS, stripSubsetEquiv, hsw1 m]
      · have hmS : stripWindowSite 1 m ∉ S := fun hS => hm (by
          have hS' : stripWindowSite 1 m ∈ A₀.image (stripWindowSite 0) ∪ A₁.image (stripWindowSite 1) := hS_eq ▸ hS
          rcases Finset.mem_union.mp hS' with h0 | h1
          · rcases Finset.mem_image.mp h0 with ⟨m', _, heq⟩
            have h1 := congrArg Prod.fst (stripWindowEquiv.injective (show stripWindowEquiv (0, m') = stripWindowEquiv (1, m) from heq))
            simp at h1
          · rcases Finset.mem_image.mp h1 with ⟨m', hm', heq⟩
            have heq' := congrArg Prod.snd (stripWindowEquiv.injective (show stripWindowEquiv (1, m') = stripWindowEquiv (1, m) from heq))
            dsimp only at heq'; exact heq' ▸ hm')
        simp [join, hmS, hm, eCompl, hsw1 m]
    simp_rw [stripState_eq_kron_stripOneState, hjoin0, hjoin1, Finset.sum_mul, Finset.mul_sum]
  -- Reindex trace to `Conf A₀ × Conf A₁`.
  have htr_submatrix (M : Matrix (Conf (A₀ : Set (Fin 48)) × Conf (A₁ : Set (Fin 48)))
      (Conf (A₀ : Set (Fin 48)) × Conf (A₁ : Set (Fin 48))) ℂ) (Y : Op (S : Set Window)) :
      (M.submatrix confEquiv confEquiv * Y).trace =
        (M * Y.submatrix confEquiv.symm confEquiv.symm).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply]
    rw [← confEquiv.symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← confEquiv.symm.sum_comp]
    refine Finset.sum_congr rfl fun b _ => by simp
  let X : Matrix (Conf (A₀ : Set (Fin 48)) × Conf (A₁ : Set (Fin 48)))
      (Conf (A₀ : Set (Fin 48)) × Conf (A₁ : Set (Fin 48))) ℂ :=
    (GSᴴ * ES * GS).submatrix confEquiv.symm confEquiv.symm
  let Xtilde : Matrix (Conf (A₀ : Set (Fin 48)) × Conf (A₁ : Set (Fin 48)))
      (Conf (A₀ : Set (Fin 48)) × Conf (A₁ : Set (Fin 48))) ℂ :=
    (GtildeSᴴ * ES * GtildeS).submatrix confEquiv.symm confEquiv.symm
  have hexact_eq : (ρ * exchange u v).trace.re = (kronMat ρpre₀ ρpre₁ * X).trace.re := by
    rw [htr_S, hred_kron, htr_submatrix]
  have href_eq : ref = (kronMat ρtilde₀ ρtilde₁ * Xtilde).trace.re := by
    rw [href, stripKronOp_eq_submatrix hS_eq ρtilde₀ ρtilde₁]
    have hcy : (GtildeS * (kronMat ρtilde₀ ρtilde₁).submatrix confEquiv confEquiv * GtildeSᴴ * ES).trace =
        ((kronMat ρtilde₀ ρtilde₁).submatrix confEquiv confEquiv * (GtildeSᴴ * ES * GtildeS)).trace := by
      rw [Matrix.mul_assoc GtildeS, Matrix.mul_assoc GtildeS, Matrix.trace_mul_comm GtildeS]
      simp only [Matrix.mul_assoc]
    rw [hcy, htr_submatrix]
  -- Shifted exact states on `A₀` and `A₁`
  let ρsh₀ := shiftedReduced B (diagonal (fun a => (p (Fin.ofNat 24 i₀) a : ℂ))) i₀ j₀ hj₀ A₀
  let ρsh₁ := shiftedReduced B (diagonal (fun a => (p (Fin.ofNat 24 i₁) a : ℂ))) i₁ j₁ hj₁ A₁
  have hρsh₀_state : IsState ρsh₀ := shiftedReduced_isState hB (hdiag_state _) hj₀ A₀ hA₀_range
  have hρsh₁_state : IsState ρsh₁ := shiftedReduced_isState hB (hdiag_state _) hj₁ A₁ hA₁_range
  -- Step 4: `|(kronMat ρpre₀ ρpre₁ * X).trace.re - (kronMat ρsh₀ ρsh₁ * X).trace.re| ≤ 2 * δ`
  have hstep4 : |(kronMat ρpre₀ ρpre₁ * X).trace.re - (kronMat ρsh₀ ρsh₁ * X).trace.re| ≤ 2 * δ := by
    have hpre₀_eq : ρpre₀ = shiftedReduced B (transferPrefix B i₀ (diagonal (fun a => (p 0 a : ℂ)))) i₀ j₀ hj₀ A₀ :=
      reduced_stripOneState_eq_shiftedReduced hB _ h₀ hj₀ A₀ hA₀_range
    have hpre₁_eq : ρpre₁ = shiftedReduced B (transferPrefix B i₁ (diagonal (fun a => (p 0 a : ℂ)))) i₁ j₁ hj₁ A₁ :=
      reduced_stripOneState_eq_shiftedReduced hB _ h₁ hj₁ A₁ hA₁_range
    have hρpre₀_state : IsState ρpre₀ := by
      rw [hpre₀_eq]
      refine shiftedReduced_isState hB ⟨?_, ?_⟩ hj₀ A₀ hA₀_range
      · -- `transferPrefix` preserves `PosSemidef`
        have htr_psd : ∀ L : List (Fin 24 × SiteAction), (∀ q ∈ L, q.2 = none) →
            ∀ τ : Matrix (Fin D) (Fin D) ℂ, τ.PosSemidef → (leftChain B L τ).PosSemidef := by
          intro L; induction L with
          | nil => intro _ _ hτ; exact hτ
          | cons q rest ih =>
            intro hn τ hτ
            have hq : q.2 = none := hn q (List.mem_cons_self ..)
            rw [leftChain]
            exact ih (fun r hr => hn r (List.mem_cons_of_mem _ hr)) _ (by rw [hq]; exact leftStep_none_posSemidef B q.1 hτ)
        exact htr_psd _ (fun q hq => by simp only [List.mem_ofFn] at hq; rcases hq with ⟨r, rfl⟩; rfl) _
          (hdiag_state 0).1
      · rw [transferPrefix, trace_leftChain_none hB, (hdiag_state 0).2]
        intro q hq; simp only [List.mem_ofFn] at hq; rcases hq with ⟨r, rfl⟩; rfl
    rcases transferPrefix_drift hB hp1 hε0 hdrift hsum i₀ (by omega) with ⟨P₀, Q₀, hP₀, hQ₀, hPQ₀, hP₀δ, hQ₀δ⟩
    rcases transferPrefix_drift hB hp1 hε0 hdrift hsum i₁ (by omega) with ⟨P₁, Q₁, hP₁, hQ₁, hPQ₁, hP₁δ, hQ₁δ⟩
    have hX0 : (X + (3 / 4 : ℂ) • 1).PosSemidef := by
      have h1 : (GSᴴ * ES * GS + (3 / 4 : ℂ) • 1).PosSemidef := by
        have heq : GSᴴ * ES * GS + (3 / 4 : ℂ) • 1 = GSᴴ * (ES + (3 / 4 : ℂ) • 1) * GS := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hGS_unit]
        rw [heq]
        exact (exchange_add_posSemidef huvS).conjTranspose_mul_mul_same GS
      have heq : X + (3 / 4 : ℂ) • 1 = (GSᴴ * ES * GS + (3 / 4 : ℂ) • 1).submatrix confEquiv.symm confEquiv.symm := by
        ext a b; by_cases hab : a = b <;> simp [X, hab, confEquiv.symm.injective.eq_iff]
      rw [heq]; exact h1.submatrix confEquiv.symm
    have hX1 : ((1 / 4 : ℂ) • 1 - X).PosSemidef := by
      have h1 : ((1 / 4 : ℂ) • 1 - GSᴴ * ES * GS).PosSemidef := by
        have heq : (1 / 4 : ℂ) • 1 - GSᴴ * ES * GS = GSᴴ * ((1 / 4 : ℂ) • 1 - ES) * GS := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hGS_unit]
        rw [heq]
        exact (quarter_sub_exchange_posSemidef huvS).conjTranspose_mul_mul_same GS
      have heq : (1 / 4 : ℂ) • 1 - X = ((1 / 4 : ℂ) • 1 - GSᴴ * ES * GS).submatrix confEquiv.symm confEquiv.symm := by
        ext a b; by_cases hab : a = b <;> simp [X, hab, confEquiv.symm.injective.eq_iff]
      rw [heq]; exact h1.submatrix confEquiv.symm
    have htr_pre₀ : ρpre₀.trace = ρsh₀.trace := by rw [hρpre₀_state.2, hρsh₀_state.2]
    have htr_pre₁ : ρpre₁.trace = ρsh₁.trace := by
      rw [hpre₁_eq, trace_shiftedReduced hB _ hj₁ A₁ hA₁_range, transferPrefix, trace_leftChain_none hB,
        (hdiag_state 0).2, hρsh₁_state.2]
      intro q hq; simp only [List.mem_ofFn] at hq; rcases hq with ⟨r, rfl⟩; rfl
    refine abs_sub_energy_two_strips hρpre₀_state hρsh₁_state
      (shiftedReduced_posSemidef B hP₀ hj₀ A₀ hA₀_range)
      (shiftedReduced_posSemidef B hQ₀ hj₀ A₀ hA₀_range)
      (by rw [hpre₀_eq, ← shiftedReduced_sub, hPQ₀, shiftedReduced_sub])
      (by rw [trace_shiftedReduced hB P₀ hj₀ A₀ hA₀_range]; exact hP₀δ)
      (by rw [trace_shiftedReduced hB Q₀ hj₀ A₀ hA₀_range]; exact hQ₀δ)
      htr_pre₀
      (shiftedReduced_posSemidef B hP₁ hj₁ A₁ hA₁_range)
      (shiftedReduced_posSemidef B hQ₁ hj₁ A₁ hA₁_range)
      (by rw [hpre₁_eq, ← shiftedReduced_sub, hPQ₁, shiftedReduced_sub])
      (by rw [trace_shiftedReduced hB P₁ hj₁ A₁ hA₁_range]; exact hP₁δ)
      (by rw [trace_shiftedReduced hB Q₁ hj₁ A₁ hA₁_range]; exact hQ₁δ)
      htr_pre₁ hX0 hX1
  -- Step 2 + Step 3 (RDM Kronecker error): `DualTraceNormLE (kronMat ρtilde₀ ρtilde₁ - kronMat ρsh₀ ρsh₁) (bondFactor * ε)`
  have hentry₀ (x y : Conf (A₀ : Set (Fin 48))) : ‖ρtilde₀ x y - ρsh₀ x y‖ ≤ ε := by
    rcases hround₀ x y with ⟨L, R, Xtilde, Ztilde, hLR, hlen, hL, hR, hpair⟩
    have h := norm_roundedContraction_sub_exact hB hTinv_herm hBtilde hTinv_op hβ0 hβ50 hu0
      hsmall_step L R hlen (dualTraceNormLE_of_isState (hdiag_state _)) opNormLE_one hL hR hpair
    simpa only [ρsh₀, shiftedReduced, hLR, Matrix.mul_one] using h
  have hentry₁ (x y : Conf (A₁ : Set (Fin 48))) : ‖ρtilde₁ x y - ρsh₁ x y‖ ≤ ε := by
    rcases hround₁ x y with ⟨L, R, Xtilde, Ztilde, hLR, hlen, hL, hR, hpair⟩
    have h := norm_roundedContraction_sub_exact hB hTinv_herm hBtilde hTinv_op hβ0 hβ50 hu0
      hsmall_step L R hlen (dualTraceNormLE_of_isState (hdiag_state _)) opNormLE_one hL hR hpair
    simpa only [ρsh₁, shiftedReduced, hLR, Matrix.mul_one] using h
  have hkron_diff : DualTraceNormLE (kronMat ρtilde₀ ρtilde₁ - kronMat ρsh₀ ρsh₁)
      ((bondFactor (classifyBond u v) : ℝ) * ε) := by
    have hA0c : Fintype.card ↥(A₀ : Set (Fin 48)) = A₀.card := by convert Fintype.card_coe A₀
    have hA1c : Fintype.card ↥(A₁ : Set (Fin 48)) = A₁.card := by convert Fintype.card_coe A₁
    have hpow_le (k m : ℕ) (hkm : k ≤ m) :
        Real.sqrt ((2 ^ k : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤
          Real.sqrt ((2 ^ m : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ) := by
      have hle : ((2 ^ k : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hkm
      exact mul_le_mul (Real.sqrt_le_sqrt hle) hle (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    rcases hA_sizes with ⟨h1, hc0, hc1⟩ | ⟨h1, hc0, hc1⟩ | ⟨h1, hc0, hc1⟩
    · have hm0 : Real.sqrt (Fintype.card (Conf (A₀ : Set (Fin 48)))) * (Fintype.card (Conf (A₀ : Set (Fin 48))) : ℝ) ≤ 64 := by
        rw [show (Fintype.card (Conf (A₀ : Set (Fin 48))) : ℝ) = (2 : ℝ) ^ 4 by
          simp only [Conf, Fintype.card_fun, Fintype.card_bool, hA0c, hc0]; norm_num]
        exact (site_traceNorm_factor 4).2.1 rfl
      have hm1 : Real.sqrt (Fintype.card (Conf (A₁ : Set (Fin 48)))) * (Fintype.card (Conf (A₁ : Set (Fin 48))) : ℝ) ≤ 64 := by
        rw [show (Fintype.card (Conf (A₁ : Set (Fin 48))) : ℝ) = (2 : ℝ) ^ 4 by
          simp only [Conf, Fintype.card_fun, Fintype.card_bool, hA1c, hc1]; norm_num]
        exact (site_traceNorm_factor 4).2.1 rfl
      have h := dualTraceNormLE_kronMat_entry_err hρsh₀_state hρsh₁_state hε_nn hm0 hm1 hentry₀ hentry₁
        (by rw [max_self]; linarith)
      rw [h1]; exact dualTraceNormLE_mono h (by rw [max_self]; norm_num [bondFactor])
    · have hm0 : Real.sqrt (Fintype.card (Conf (A₀ : Set (Fin 48)))) * (Fintype.card (Conf (A₀ : Set (Fin 48))) : ℝ) ≤ 182 := by
        rw [show (Fintype.card (Conf (A₀ : Set (Fin 48))) : ℝ) = ((2 ^ A₀.card : ℕ) : ℝ) by
          simp only [Conf, Fintype.card_fun, Fintype.card_bool, hA0c]]
        exact (hpow_le A₀.card 5 hc0).trans (by
          have h25 : ((2 ^ 5 : ℕ) : ℝ) = (2 : ℝ) ^ 5 := by norm_num
          rw [h25]; exact (site_traceNorm_factor 5).2.2.1 rfl)
      have hm1 : Real.sqrt (Fintype.card (Conf (A₁ : Set (Fin 48)))) * (Fintype.card (Conf (A₁ : Set (Fin 48))) : ℝ) ≤ 182 := by
        rw [show (Fintype.card (Conf (A₁ : Set (Fin 48))) : ℝ) = ((2 ^ A₁.card : ℕ) : ℝ) by
          simp only [Conf, Fintype.card_fun, Fintype.card_bool, hA1c]]
        exact (hpow_le A₁.card 5 hc1).trans (by
          have h25 : ((2 ^ 5 : ℕ) : ℝ) = (2 : ℝ) ^ 5 := by norm_num
          rw [h25]; exact (site_traceNorm_factor 5).2.2.1 rfl)
      have h := dualTraceNormLE_kronMat_entry_err hρsh₀_state hρsh₁_state hε_nn hm0 hm1 hentry₀ hentry₁
        (by rw [max_self]; linarith)
      rw [h1]; exact dualTraceNormLE_mono h (by rw [max_self]; norm_num [bondFactor])
    · have hm0 : Real.sqrt (Fintype.card (Conf (A₀ : Set (Fin 48)))) * (Fintype.card (Conf (A₀ : Set (Fin 48))) : ℝ) ≤ 4096 := by
        rw [show (Fintype.card (Conf (A₀ : Set (Fin 48))) : ℝ) = (2 : ℝ) ^ 8 by
          simp only [Conf, Fintype.card_fun, Fintype.card_bool, hA0c, hc0]; norm_num]
        exact (site_traceNorm_factor 8).2.2.2 rfl
      have hm1 : Real.sqrt (Fintype.card (Conf (A₁ : Set (Fin 48)))) * (Fintype.card (Conf (A₁ : Set (Fin 48))) : ℝ) ≤ 4096 := by
        rw [show (Fintype.card (Conf (A₁ : Set (Fin 48))) : ℝ) = (2 : ℝ) ^ 8 by
          simp only [Conf, Fintype.card_fun, Fintype.card_bool, hA1c, hc1]; norm_num]
        exact (site_traceNorm_factor 8).2.2.2 rfl
      have h := dualTraceNormLE_kronMat_entry_err hρsh₀_state hρsh₁_state hε_nn hm0 hm1 hentry₀ hentry₁
        (by rw [max_self]; linarith)
      rw [h1]; exact dualTraceNormLE_mono h (by rw [max_self]; norm_num [bondFactor])
  -- Operator norm of `X` and `Xtilde - X` (via submatrix equivalence preserving `OpNormLE`).
  have hX_op : OpNormLE X (3 / 4) := by
    apply opNormLE_submatrix confEquiv.symm
    have hGU := opNormLE_of_unitary hGS_unit
    simpa using opNormLE_mul (opNormLE_mul (opNormLE_conjTranspose hGU) (opNormLE_exchange huvS)) hGU
  have hgate_diff_op : OpNormLE (Xtilde - X) (6 * d * (3 / 4)) := by
    have heq : Xtilde - X = (GtildeSᴴ * ES * GtildeS - GSᴴ * ES * GS).submatrix confEquiv.symm confEquiv.symm := rfl
    rw [heq]
    apply opNormLE_submatrix confEquiv.symm
    exact opNormLE_gate_conj_sub_two hG0_unit hG1_unit hd0 hd50 hG0_diff hG1_diff (opNormLE_exchange huvS)
  -- Step 3 (RDM): `|(kronMat ρsh₀ ρsh₁ * X).trace.re - (kronMat ρtilde₀ ρtilde₁ * X).trace.re| ≤ (3/4) * bondFactor * ε`
  have hstep3_rdm : |(kronMat ρsh₀ ρsh₁ * X).trace.re - (kronMat ρtilde₀ ρtilde₁ * X).trace.re| ≤
      (3 / 4 : ℝ) * ((bondFactor (classifyBond u v) : ℝ) * ε) := by
    have h := norm_trace_mul_le_of_dual hkron_diff hX_op
    have hre : |(kronMat ρsh₀ ρsh₁ * X).trace.re - (kronMat ρtilde₀ ρtilde₁ * X).trace.re| ≤
        ‖((kronMat ρtilde₀ ρtilde₁ - kronMat ρsh₀ ρsh₁) * X).trace‖ := by
      rw [abs_sub_comm, sub_mul, Matrix.trace_sub, ← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    linarith
  -- Step 3 (Gate): `|(kronMat ρtilde₀ ρtilde₁ * X).trace.re - (kronMat ρtilde₀ ρtilde₁ * Xtilde).trace.re| ≤ (3/4) * 12 * d`
  have hstep3_gate : |(kronMat ρtilde₀ ρtilde₁ * X).trace.re - (kronMat ρtilde₀ ρtilde₁ * Xtilde).trace.re| ≤
      (3 / 4 : ℝ) * (12 * d) := by
    have hρsh_dt : DualTraceNormLE (kronMat ρsh₀ ρsh₁) 1 :=
      dualTraceNormLE_kronMat_right_state (dualTraceNormLE_of_isState hρsh₀_state) hρsh₁_state
    have hbf_le : (bondFactor (classifyBond u v) : ℝ) * ε ≤ 1 := by
      nlinarith
    have hρtilde_dt : DualTraceNormLE (kronMat ρtilde₀ ρtilde₁) 2 := by
      have heq : kronMat ρtilde₀ ρtilde₁ = kronMat ρsh₀ ρsh₁ + (kronMat ρtilde₀ ρtilde₁ - kronMat ρsh₀ ρsh₁) := by abel
      rw [heq]
      exact dualTraceNormLE_mono (dualTraceNormLE_add hρsh_dt hkron_diff) (by linarith)
    have h := norm_trace_mul_le_of_dual hρtilde_dt hgate_diff_op
    have hre : |(kronMat ρtilde₀ ρtilde₁ * X).trace.re - (kronMat ρtilde₀ ρtilde₁ * Xtilde).trace.re| ≤
        ‖(kronMat ρtilde₀ ρtilde₁ * (Xtilde - X)).trace‖ := by
      rw [abs_sub_comm, mul_sub, Matrix.trace_sub, ← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    linarith
  -- Combine Step 4 + Step 3 (RDM) + Step 3 (Gate)!
  rw [hexact_eq, href_eq, hmg_true, hbs_two]
  simp only [↓reduceIte, Nat.cast_ofNat]
  have htri : ∀ a b c e : ℝ, |a - e| ≤ |a - b| + |b - c| + |c - e| := fun a b c e => by
    have h1 : |a - e| ≤ |a - c| + |c - e| := by
      rw [show a - e = (a - c) + (c - e) by ring]; exact abs_add_le _ _
    have h2 : |a - c| ≤ |a - b| + |b - c| := by
      rw [show a - c = (a - b) + (b - c) by ring]; exact abs_add_le _ _
    linarith
  have := htri (kronMat ρpre₀ ρpre₁ * X).trace.re (kronMat ρsh₀ ρsh₁ * X).trace.re
    (kronMat ρtilde₀ ρtilde₁ * X).trace.re (kronMat ρtilde₀ ρtilde₁ * Xtilde).trace.re
  linarith

/-- **Single-bond error theorem (Part 2, Steps 2–4 combined)**:
for the polar-corrected tensors `B` and unitary gate `G`, the exact bond energy differs from
the rounded evaluation `ref` by at most `(3/4) * (n_b * ε + 12 * d * [bondMeetsGate]) + t_b * δ`. -/
theorem bondEnergy_abs_sub_le {D : ℕ}
    {B Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}
    {Tinv : Fin 24 → Matrix (Fin D) (Fin D) ℂ}
    {p : Fin 24 → Fin D → ℝ} {ε_drift : Fin 24 → ℝ}
    {G Gtilde : Op (Fin 2 × Fin 4)} {β d u_res δ : ℝ}
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1)
    (hTinv_herm : ∀ i, (Tinv i).IsHermitian)
    (hBtilde : ∀ i s, Btilde i s = Tinv i * B i s)
    (hTinv_op : ∀ i, OpNormLE (Tinv i - 1) (0.51 * β))
    (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (hε0 : ∀ i, 0 ≤ ε_drift i)
    (hdrift : ∀ i, TraceNormLE (∑ s, (B i s)ᴴ * diagonal (fun a => (p i a : ℂ)) * B i s -
      diagonal (fun a => (p (i + 1) a : ℂ))) (ε_drift i))
    (hsum : ∑ i, ε_drift i ≤ δ)
    (hG : Gᴴ * G = 1) (hGdiff : OpNormLE (Gtilde - G) (0.51 * d))
    (hβ0 : 0 ≤ β) (hβ50 : β ≤ 1 / 50) (hd0 : 0 ≤ d) (hd50 : d ≤ 1 / 50) (hu0 : 0 ≤ u_res)
    (hsmall_step : 60 * stepBudget D β u_res ≤ 1)
    (hsmall_entry : 12288 * entryBudget D β u_res ≤ 1)
    {u v : Window} {ref : ℝ}
    (heval : RoundedBondEval Btilde p Gtilde u_res u v ref) :
    let cls := classifyBond u v
    let ε := entryBudget D β u_res
    let ρ := seamGates G * stripState B (p 0) * (seamGates G)ᴴ
    |(ρ * exchange u v).trace.re - ref| ≤
      (3 / 4 : ℝ) * ((bondFactor cls : ℝ) * ε + if bondMeetsGate cls then 12 * d else 0) +
        (bondStrips cls : ℝ) * δ := by
  by_cases hcls : classifyBond u v = .noGate
  · exact bondEnergy_abs_sub_le_noGate hB hTinv_herm hBtilde hTinv_op hp0 hp1 hε0 hdrift hsum
      hG hβ0 hβ50 hu0 hsmall_step heval hcls
  · exact bondEnergy_abs_sub_le_gate hB hTinv_herm hBtilde hTinv_op hp0 hp1 hε0 hdrift hsum
      hG hGdiff hβ0 hβ50 hd0 hd50 hu0 hsmall_step hsmall_entry heval hcls

/-! ### Exact window state positivity and universal crossing lower bounds -/

private theorem isState_kronMat {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : IsState A) (hB : IsState B) :
    IsState (kronMat A B) := by
  constructor
  · obtain ⟨U, hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.1.nonneg
    obtain ⟨V, hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.1.nonneg
    rw [Matrix.star_eq_conjTranspose] at hU hV
    let W : Matrix (α × β) (α × β) ℂ := Matrix.of fun p q => U p.1 q.1 * V p.2 q.2
    have heq : kronMat A B = Wᴴ * W := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [kronMat, hU, hV, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [W, Matrix.of_apply, star_mul']
      ring
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self W
  · simp only [Matrix.trace, Matrix.diag_apply, kronMat, Fintype.sum_prod_type, ← Finset.mul_sum,
      ← Finset.sum_mul]
    exact by rw [show (∑ a : α, A a a) = A.trace from rfl,
      show (∑ b : β, B b b) = B.trace from rfl, hA.2, hB.2, mul_one]

private theorem isState_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {M : Matrix β β ℂ} (hM : IsState M) :
    IsState (M.submatrix e e) := by
  refine ⟨hM.1.submatrix e, ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  rw [e.sum_comp fun b => M b b]
  exact hM.2

private theorem isState_unitary_conj {α : Type*} [Fintype α] [DecidableEq α]
    {U ρ : Matrix α α ℂ} (hU : Uᴴ * U = 1) (hρ : IsState ρ) :
    IsState (U * ρ * Uᴴ) := by
  refine ⟨hρ.1.mul_mul_conjTranspose_same U, ?_⟩
  rw [Matrix.mul_assoc U, Matrix.trace_mul_comm U, Matrix.mul_assoc ρ, hU, Matrix.mul_one, hρ.2]

theorem stripOneState_isState {D : ℕ} {B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1) {p : Fin D → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    IsState (stripOneState B (diagonal (fun a => (p a : ℂ)))) := by
  classical
  have hσ : IsState (diagonal (fun a => (p a : ℂ))) := by
    refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun a => ?_, ?_⟩
    · rw [Complex.le_def]; exact ⟨hp0 a, rfl⟩
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, ← Complex.ofReal_sum,
        hp1, Complex.ofReal_one]
  constructor
  · obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hσ.1.nonneg
    rw [Matrix.star_eq_conjTranspose] at hC
    let W : Matrix (Conf (Fin 48)) (Fin D × Fin D) ℂ :=
      Matrix.of fun s q => (C * (List.ofFn fun m : Fin 48 => B (Fin.ofNat 24 m.1) (s m)).prod) q.1 q.2
    have hMeq : stripOneState B (diagonal (fun a => (p a : ℂ))) = W * Wᴴ := by
      ext s t
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [W, Matrix.of_apply, Matrix.conjTranspose_apply, stripOneState]
      have h1 : (diagonal (fun a => (p a : ℂ)) *
            (List.ofFn fun m : Fin 48 => B (Fin.ofNat 24 m.1) (s m)).prod *
            ((List.ofFn fun m : Fin 48 => B (Fin.ofNat 24 m.1) (t m)).prod)ᴴ).trace =
          ((C * (List.ofFn fun m : Fin 48 => B (Fin.ofNat 24 m.1) (s m)).prod) *
            (C * (List.ofFn fun m : Fin 48 => B (Fin.ofNat 24 m.1) (t m)).prod)ᴴ).trace := by
        rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ Cᴴ]
        simp only [hC, Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hMeq]
    exact Matrix.posSemidef_self_mul_conjTranspose W
  · have htr_cell (q : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ)
        (hq : ∀ i, ∑ s, q i s * (q i s)ᴴ = 1) (n : ℕ) (site : Fin n → Fin 24) :
        ∑ x : Conf (Fin n),
          (List.ofFn fun m : Fin n => q (site m) (x m)).prod *
          ((List.ofFn fun m : Fin n => q (site m) (x m)).prod)ᴴ = 1 := by
      induction n with
      | zero =>
        simp
      | succ n ih =>
        let e : Conf (Fin (n + 1)) ≃ Bool × Conf (Fin n) :=
          { toFun := fun x => (x 0, fun r => x r.succ)
            invFun := fun p m => Fin.cases p.1 p.2 m
            left_inv := fun x => by funext m; refine Fin.cases rfl (fun _ => rfl) m
            right_inv := fun ⟨s, y⟩ => by apply Prod.ext <;> [rfl; (funext r; rfl)] }
        rw [← e.symm.sum_comp, Fintype.sum_prod_type]
        have hstep (s : Bool) :
            (∑ y : Conf (Fin n),
              (List.ofFn fun m : Fin (n + 1) => q (site m) (e.symm (s, y) m)).prod *
              ((List.ofFn fun m : Fin (n + 1) => q (site m) (e.symm (s, y) m)).prod)ᴴ) =
            q (site 0) s * (q (site 0) s)ᴴ := by
          have hrew (y : Conf (Fin n)) :
              (List.ofFn fun m : Fin (n + 1) => q (site m) (e.symm (s, y) m)).prod *
                ((List.ofFn fun m : Fin (n + 1) => q (site m) (e.symm (s, y) m)).prod)ᴴ =
              q (site 0) s *
                ((List.ofFn fun r : Fin n => q (site r.succ) (y r)).prod *
                  ((List.ofFn fun r : Fin n => q (site r.succ) (y r)).prod)ᴴ) *
                (q (site 0) s)ᴴ := by
            rw [List.ofFn_succ, List.prod_cons, Matrix.conjTranspose_mul]
            simp only [e, Equiv.coe_fn_symm_mk, Fin.cases_zero, Fin.cases_succ, Matrix.mul_assoc]
          simp_rw [hrew, ← Matrix.sum_mul, ← Matrix.mul_sum, ih (fun r => site r.succ),
            Matrix.mul_one]
        simp_rw [hstep]
        exact hq (site 0)
    change (∑ x : Conf (Fin 48), stripOneState B (diagonal (fun a => (p a : ℂ))) x x) = 1
    simp_rw [stripOneState, Matrix.mul_assoc (diagonal _)]
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, htr_cell B hB 48 (fun m => Fin.ofNat 24 m.1),
      Matrix.mul_one, hσ.2]

theorem isState_stripState_seamGates {D : ℕ}
    {B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ}
    {p : Fin D → ℝ} {G : Op (Fin 2 × Fin 4)}
    (hB : ∀ i, ∑ s, B i s * (B i s)ᴴ = 1)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (hG : Gᴴ * G = 1) :
    IsState (seamGates G * stripState B p * (seamGates G)ᴴ) := by
  let ρ₁ := stripOneState B (diagonal (fun a => (p a : ℂ)))
  have hρ₁ : IsState ρ₁ := stripOneState_isState hB hp0 hp1
  let eWin : Conf Window ≃ Conf (Fin 48) × Conf (Fin 48) :=
    { toFun := fun x => (fun m => x (stripWindowSite 0 m), fun m => x (stripWindowSite 1 m))
      invFun := fun q w =>
        match stripWindowEquiv.symm w with
        | (0, m) => q.1 m
        | (1, m) => q.2 m
      left_inv := fun x => by
        funext w
        dsimp only
        have hw : stripWindowSite (stripWindowEquiv.symm w).1 (stripWindowEquiv.symm w).2 = w :=
          stripWindowEquiv.apply_symm_apply w
        generalize hq : stripWindowEquiv.symm w = p at hw ⊢
        rcases p with ⟨k, m⟩
        fin_cases k <;> exact congrArg x hw
      right_inv := fun ⟨x₀, x₁⟩ => by
        have h0 (m : Fin 48) : stripWindowEquiv.symm (stripWindowSite 0 m) = (0, m) :=
          stripWindowEquiv.symm_apply_apply (0, m)
        have h1 (m : Fin 48) : stripWindowEquiv.symm (stripWindowSite 1 m) = (1, m) :=
          stripWindowEquiv.symm_apply_apply (1, m)
        apply Prod.ext
        · funext m; dsimp only; rw [h0 m]
        · funext m; dsimp only; rw [h1 m] }
  have hstrip_eq : stripState B p = (kronMat ρ₁ ρ₁).submatrix eWin eWin := by
    ext x y
    exact stripState_eq_kron_stripOneState B p x y
  have hstrip_state : IsState (stripState B p) := by
    rw [hstrip_eq]
    exact isState_submatrix_equiv eWin (isState_kronMat hρ₁ hρ₁)
  have hseamU : (seamGates G)ᴴ * seamGates G = 1 := by
    have hseam_eq : seamGates G = embed gateMap0 G * embed gateMap1 G := rfl
    rw [hseam_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (embed gateMap0 G)ᴴ,
      embed_unitary gateMap0_injective hG, Matrix.one_mul, embed_unitary gateMap1_injective hG]
  exact isState_unitary_conj hseamU hstrip_state

theorem bondEnergy_ge_neg_three_quarters_of_isState {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : Op V} (hρ : IsState ρ) {u v : V} (huv : u ≠ v) :
    -(3 / 4 : ℝ) ≤ (ρ * exchange u v).trace.re := by
  have h1 := trace_mul_mono hρ.1
    (by simpa using exchange_add_posSemidef huv : (exchange u v + (3 / 4 : ℂ) • 1 - 0).PosSemidef)
  simp only [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, Matrix.mul_add, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, hρ.2, smul_eq_mul, mul_one, Complex.add_re] at h1
  have h34 : ((3 / 4 : ℂ)).re = 3 / 4 := by norm_num
  linarith

/-- Universal crossing nearest lower bound `-3/8`: holds in *every* state on `Window` without any
rounded crossing margin input (`COMPUTER_CHECKS.md`, Part 2 table for `D = 512`). -/
theorem crossingNearest_ge_of_isState {ρ : Op Window} (hρ : IsState ρ) :
    (-3 / 8 : ℝ) ≤ (1 / 24 : ℝ) * ∑ h ∈ Ico 6 18, bondEnergy ρ 1 h 2 h := by
  have hterm : ∀ h ∈ Ico 6 18, -(3 / 4 : ℝ) ≤ bondEnergy ρ 1 h 2 h := by
    intro h _
    rw [bondEnergy]
    apply bondEnergy_ge_neg_three_quarters_of_isState hρ
    intro heq
    have h1 := congrArg (fun p : Window => p.1.1) heq
    norm_num at h1
  have hsum : ∑ h ∈ Ico 6 18, (-(3 / 4 : ℝ)) ≤ ∑ h ∈ Ico 6 18, bondEnergy ρ 1 h 2 h :=
    Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  norm_num at hsum ⊢
  linarith

/-- Universal crossing diagonal lower bound `-3/4`: holds in *every* state on `Window` without any
rounded crossing margin input (`COMPUTER_CHECKS.md`, Part 2 table for `D = 512`). -/
theorem crossingDiagonal_ge_of_isState {ρ : Op Window} (hρ : IsState ρ) :
    (-3 / 4 : ℝ) ≤ (1 / 24 : ℝ) * ∑ h ∈ Ico 6 18, (bondEnergy ρ 1 h 2 (h + 1) + bondEnergy ρ 1 h 2 (h - 1)) := by
  have hterm : ∀ h ∈ Ico 6 18, -(3 / 2 : ℝ) ≤ bondEnergy ρ 1 h 2 (h + 1) + bondEnergy ρ 1 h 2 (h - 1) := by
    intro h _
    have h1 : -(3 / 4 : ℝ) ≤ bondEnergy ρ 1 h 2 (h + 1) := by
      rw [bondEnergy]
      apply bondEnergy_ge_neg_three_quarters_of_isState hρ
      intro heq
      have hf := congrArg (fun p : Window => p.1.1) heq
      norm_num at hf
    have h2 : -(3 / 4 : ℝ) ≤ bondEnergy ρ 1 h 2 (h - 1) := by
      rw [bondEnergy]
      apply bondEnergy_ge_neg_three_quarters_of_isState hρ
      intro heq
      have hf := congrArg (fun p : Window => p.1.1) heq
      norm_num at hf
    linarith
  have hsum : ∑ h ∈ Ico 6 18, (-(3 / 2 : ℝ)) ≤
      ∑ h ∈ Ico 6 18, (bondEnergy ρ 1 h 2 (h + 1) + bondEnergy ρ 1 h 2 (h - 1)) :=
    Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  norm_num at hsum ⊢
  linarith

/-! ### Full rounded strip check assembly (`RoundedStripCheckUpper`, `RoundedStripCheck`, `RoundedRotatedStrip`, `RoundedNarrowStrip` are in `Defs.lean`) -/

theorem RoundedStripCheck.toUpper {D : ℕ} {δ r₀ r₁ c₀ c₁ : ℝ}
    (h : RoundedStripCheck D δ r₀ r₁ c₀ c₁) : RoundedStripCheckUpper D δ r₀ r₁ := by
  rcases h with ⟨Btilde, p, Gtilde, β, d, u_res, w, t, refN, refD,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hr0, hr1, _, _⟩
  exact ⟨Btilde, p, Gtilde, β, d, u_res, w, t, refN, refD,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hr0, hr1⟩

/-- **Upper-only Bridge Theorem (Part 2)**: `RoundedStripCheckUpper` produces a single exact
`StripCertificate` witness `(B, p, ε_drift, G)` with universal crossing lower bounds `-3/8` and
`-3/4` proved from `IsState ρ` (no rounded crossing margins required). -/
theorem stripCertificate_of_roundedUpper {D : ℕ} {δ r₀ r₁ : ℝ}
    (h : RoundedStripCheckUpper D δ r₀ r₁) : StripCertificate D δ r₀ r₁ (-3 / 8) (-3 / 4) := by
  classical
  rcases h with ⟨Btilde, p, Gtilde, β, d, u_res, w, t, refN, refD,
    hβ0, hβ50, hd0, hd50, hu0, hsmall_step, hsmall_entry, hBβ, hGd,
    hp0, hp1, hw, ht, hδ, hrefN, hrefD, hr₀, hr₁⟩
  have hpol (i : Fin 24) :=
    polar_tensor_step1 (Btilde i) (p i) (p (i + 1)) (hp0 i) (hp1 i) (hBβ i) hβ50
      (hw i).2.2 (hw i).2.1 (ht i).2
  choose B Tinv hTinv_herm hBnorm hBtilde_eq hTinv_op hBdrift using hpol
  rcases polar_gate_unitary Gtilde hGd hd50 with ⟨G, hGunit, hGdiff⟩
  let ε_drift : Fin 24 → ℝ := fun i => (1 + β) * (1 + 2 * β) * w i + t i
  have hε0 : ∀ i, 0 ≤ ε_drift i := fun i => by
    dsimp only [ε_drift]
    have h1 := (hw i).1; have h2 := (ht i).1
    positivity
  have hIco (f : ℕ → ℝ) : (∑ h ∈ Ico 6 18, f h) = ((List.range 12).map fun d => f (6 + d)).sum := by
    have hlr : ∀ n (g : ℕ → ℝ), ((List.range n).map g).sum = ∑ d ∈ Finset.range n, g d := by
      intro n g
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
    rw [hlr]
    refine Finset.sum_bij (fun h _ => h - 6) ?_ ?_ ?_ ?_
    · intro h hh; simp only [Finset.mem_Ico] at hh; simp only [Finset.mem_range]; omega
    · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
    · intro d hd; simp only [Finset.mem_range] at hd
      exact ⟨6 + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro h hh; simp only [Finset.mem_Ico] at hh; congr 1; omega
  have hρ_state : IsState (seamGates G * stripState B (p 0) * (seamGates G)ᴴ) :=
    isState_stripState_seamGates hBnorm (hp0 0) (hp1 0) hGunit
  refine ⟨B, p, ε_drift, G, hBnorm, hp0, hp1, hBdrift, hδ, hGunit, ?_, ?_,
    crossingNearest_ge_of_isState hρ_state, crossingDiagonal_ge_of_isState hρ_state⟩
  · set ρ := seamGates G * stripState B (p 0) * (seamGates G)ᴴ
    set ε := entryBudget D β u_res
    have hsum_eq : (∑ X ∈ range 2, ∑ h ∈ Ico 6 18, (bondEnergy ρ X h (X + 1) h + bondEnergy ρ X h X (h + 1))) =
        (nearestBondList.map fun b => (ρ * exchange b.1 b.2).trace.re).sum := by
      have hrange2 : List.range 2 = [0, 1] := rfl
      simp_rw [Finset.sum_add_distrib]
      simp only [bondEnergy, nearestBondList, hrange2, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.map_append, List.sum_append, List.map_map,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hIco, Function.comp_def]
    have hlist_err : ∀ L : List (Window × Window), (∀ b ∈ L, RoundedBondEval Btilde p Gtilde u_res b.1 b.2 (refN b)) →
        (L.map fun b => (ρ * exchange b.1 b.2).trace.re).sum - (L.map refN).sum ≤
          (3 / 4 : ℝ) * (((L.map fun b => bondFactor (classifyBond b.1 b.2)).sum : ℝ) * ε +
            12 * d * ((L.filter fun b => bondMeetsGate (classifyBond b.1 b.2)).length : ℝ)) +
          ((L.map fun b => bondStrips (classifyBond b.1 b.2)).sum : ℝ) * δ := by
      intro L hL
      induction L with
      | nil => simp
      | cons b rest ih =>
        have hb := bondEnergy_abs_sub_le hBnorm hTinv_herm hBtilde_eq hTinv_op hp0 hp1 hε0 hBdrift hδ
          hGunit hGdiff hβ0 hβ50 hd0 hd50 hu0 hsmall_step hsmall_entry (hL b (List.mem_cons_self ..))
        have hih := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
        have h1 : (ρ * exchange b.1 b.2).trace.re - refN b ≤
            (3 / 4 : ℝ) * ((bondFactor (classifyBond b.1 b.2) : ℝ) * ε +
              if bondMeetsGate (classifyBond b.1 b.2) then 12 * d else 0) +
              (bondStrips (classifyBond b.1 b.2) : ℝ) * δ := (abs_le.mp hb).2
        simp only [List.map_cons, List.sum_cons, List.filter_cons, Nat.cast_add]
        cases hmg : bondMeetsGate (classifyBond b.1 b.2) <;>
          simp only [hmg, ↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one] at h1 ⊢ <;>
          linarith
    have hbound := hlist_err nearestBondList hrefN
    rw [bondList_counts.1, bondList_counts.2.1, bondList_counts.2.2.1] at hbound
    rw [hsum_eq]
    unfold nearestAllowance at hr₀
    push_cast at hbound
    linarith
  · set ρ := seamGates G * stripState B (p 0) * (seamGates G)ᴴ
    set ε := entryBudget D β u_res
    have hsum_eq : (∑ X ∈ range 2, ∑ h ∈ Ico 6 18, (bondEnergy ρ X h (X + 1) (h + 1) + bondEnergy ρ X h (X + 1) (h - 1))) =
        (diagonalBondList.map fun b => (ρ * exchange b.1 b.2).trace.re).sum := by
      have hrange2 : List.range 2 = [0, 1] := rfl
      simp_rw [Finset.sum_add_distrib]
      simp only [bondEnergy, diagonalBondList, hrange2, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.map_append, List.sum_append, List.map_map,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hIco, Function.comp_def]
    have hlist_err : ∀ L : List (Window × Window), (∀ b ∈ L, RoundedBondEval Btilde p Gtilde u_res b.1 b.2 (refD b)) →
        (L.map fun b => (ρ * exchange b.1 b.2).trace.re).sum - (L.map refD).sum ≤
          (3 / 4 : ℝ) * (((L.map fun b => bondFactor (classifyBond b.1 b.2)).sum : ℝ) * ε +
            12 * d * ((L.filter fun b => bondMeetsGate (classifyBond b.1 b.2)).length : ℝ)) +
          ((L.map fun b => bondStrips (classifyBond b.1 b.2)).sum : ℝ) * δ := by
      intro L hL
      induction L with
      | nil => simp
      | cons b rest ih =>
        have hb := bondEnergy_abs_sub_le hBnorm hTinv_herm hBtilde_eq hTinv_op hp0 hp1 hε0 hBdrift hδ
          hGunit hGdiff hβ0 hβ50 hd0 hd50 hu0 hsmall_step hsmall_entry (hL b (List.mem_cons_self ..))
        have hih := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
        have h1 : (ρ * exchange b.1 b.2).trace.re - refD b ≤
            (3 / 4 : ℝ) * ((bondFactor (classifyBond b.1 b.2) : ℝ) * ε +
              if bondMeetsGate (classifyBond b.1 b.2) then 12 * d else 0) +
              (bondStrips (classifyBond b.1 b.2) : ℝ) * δ := (abs_le.mp hb).2
        simp only [List.map_cons, List.sum_cons, List.filter_cons, Nat.cast_add]
        cases hmg : bondMeetsGate (classifyBond b.1 b.2) <;>
          simp only [hmg, ↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one] at h1 ⊢ <;>
          linarith
    have hbound := hlist_err diagonalBondList hrefD
    rw [bondList_counts.2.2.2.1, bondList_counts.2.2.2.2.1, bondList_counts.2.2.2.2.2.1] at hbound
    rw [hsum_eq]
    unfold diagonalAllowance at hr₁
    push_cast at hbound
    linarith

/-- **Main Bridge Theorem (Part 2)**: `RoundedStripCheck` produces a single simultaneously valid
exact `StripCertificate` witness `(B, p, ε_drift, G)`. -/
theorem stripCertificate_of_rounded {D : ℕ} {δ r₀ r₁ c₀ c₁ : ℝ}
    (h : RoundedStripCheck D δ r₀ r₁ c₀ c₁) : StripCertificate D δ r₀ r₁ c₀ c₁ := by
  classical
  rcases h with ⟨Btilde, p, Gtilde, β, d, u_res, w, t, refN, refD,
    hβ0, hβ50, hd0, hd50, hu0, hsmall_step, hsmall_entry, hBβ, hGd,
    hp0, hp1, hw, ht, hδ, hrefN, hrefD, hr₀, hr₁, hc₀, hc₁⟩
  -- Step 1: Polar-normalize all 24 site tensors and unitarize the seam gate.
  have hpol (i : Fin 24) :=
    polar_tensor_step1 (Btilde i) (p i) (p (i + 1)) (hp0 i) (hp1 i) (hBβ i) hβ50
      (hw i).2.2 (hw i).2.1 (ht i).2
  choose B Tinv hTinv_herm hBnorm hBtilde_eq hTinv_op hBdrift using hpol
  rcases polar_gate_unitary Gtilde hGd hd50 with ⟨G, hGunit, hGdiff⟩
  let ε_drift : Fin 24 → ℝ := fun i => (1 + β) * (1 + 2 * β) * w i + t i
  have hε0 : ∀ i, 0 ≤ ε_drift i := fun i => by
    dsimp only [ε_drift]
    have h1 := (hw i).1; have h2 := (ht i).1
    positivity
  have hIco (f : ℕ → ℝ) : (∑ h ∈ Ico 6 18, f h) = ((List.range 12).map fun d => f (6 + d)).sum := by
    have hlr : ∀ n (g : ℕ → ℝ), ((List.range n).map g).sum = ∑ d ∈ Finset.range n, g d := by
      intro n g
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
    rw [hlr]
    refine Finset.sum_bij (fun h _ => h - 6) ?_ ?_ ?_ ?_
    · intro h hh; simp only [Finset.mem_Ico] at hh; simp only [Finset.mem_range]; omega
    · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
    · intro d hd; simp only [Finset.mem_range] at hd
      exact ⟨6 + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro h hh; simp only [Finset.mem_Ico] at hh; congr 1; omega
  -- Assemble the single exact witness `(B, p, ε_drift, G)`!
  refine ⟨B, p, ε_drift, G, hBnorm, hp0, hp1, hBdrift, hδ, hGunit, ?_, ?_, ?_, ?_⟩
  · -- Nearest upper bound
    set ρ := seamGates G * stripState B (p 0) * (seamGates G)ᴴ
    set ε := entryBudget D β u_res
    have hε_nn : 0 ≤ ε := by unfold ε entryBudget stepBudget; positivity
    have hδ_nn : 0 ≤ δ := le_trans (Finset.sum_nonneg fun i _ => hε0 i) hδ
    have hsum_eq : (∑ X ∈ range 2, ∑ h ∈ Ico 6 18, (bondEnergy ρ X h (X + 1) h + bondEnergy ρ X h X (h + 1))) =
        (nearestBondList.map fun b => (ρ * exchange b.1 b.2).trace.re).sum := by
      have hrange2 : List.range 2 = [0, 1] := rfl
      simp_rw [Finset.sum_add_distrib]
      simp only [bondEnergy, nearestBondList, hrange2, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.map_append, List.sum_append, List.map_map,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hIco, Function.comp_def]
    have hlist_err : ∀ L : List (Window × Window), (∀ b ∈ L, RoundedBondEval Btilde p Gtilde u_res b.1 b.2 (refN b)) →
        (L.map fun b => (ρ * exchange b.1 b.2).trace.re).sum - (L.map refN).sum ≤
          (3 / 4 : ℝ) * (((L.map fun b => bondFactor (classifyBond b.1 b.2)).sum : ℝ) * ε +
            12 * d * ((L.filter fun b => bondMeetsGate (classifyBond b.1 b.2)).length : ℝ)) +
          ((L.map fun b => bondStrips (classifyBond b.1 b.2)).sum : ℝ) * δ := by
      intro L hL
      induction L with
      | nil => simp
      | cons b rest ih =>
        have hb := bondEnergy_abs_sub_le hBnorm hTinv_herm hBtilde_eq hTinv_op hp0 hp1 hε0 hBdrift hδ
          hGunit hGdiff hβ0 hβ50 hd0 hd50 hu0 hsmall_step hsmall_entry (hL b (List.mem_cons_self ..))
        have hih := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
        have h1 : (ρ * exchange b.1 b.2).trace.re - refN b ≤
            (3 / 4 : ℝ) * ((bondFactor (classifyBond b.1 b.2) : ℝ) * ε +
              if bondMeetsGate (classifyBond b.1 b.2) then 12 * d else 0) +
              (bondStrips (classifyBond b.1 b.2) : ℝ) * δ := (abs_le.mp hb).2
        simp only [List.map_cons, List.sum_cons, List.filter_cons, Nat.cast_add]
        cases hmg : bondMeetsGate (classifyBond b.1 b.2) <;>
          simp only [hmg, ↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one] at h1 ⊢ <;>
          linarith
    have hbound := hlist_err nearestBondList hrefN
    rw [bondList_counts.1, bondList_counts.2.1, bondList_counts.2.2.1] at hbound
    rw [hsum_eq]
    unfold nearestAllowance at hr₀
    push_cast at hbound
    linarith
  · -- Diagonal upper bound
    set ρ := seamGates G * stripState B (p 0) * (seamGates G)ᴴ
    set ε := entryBudget D β u_res
    have hsum_eq : (∑ X ∈ range 2, ∑ h ∈ Ico 6 18, (bondEnergy ρ X h (X + 1) (h + 1) + bondEnergy ρ X h (X + 1) (h - 1))) =
        (diagonalBondList.map fun b => (ρ * exchange b.1 b.2).trace.re).sum := by
      have hrange2 : List.range 2 = [0, 1] := rfl
      simp_rw [Finset.sum_add_distrib]
      simp only [bondEnergy, diagonalBondList, hrange2, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.map_append, List.sum_append, List.map_map,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hIco, Function.comp_def]
    have hlist_err : ∀ L : List (Window × Window), (∀ b ∈ L, RoundedBondEval Btilde p Gtilde u_res b.1 b.2 (refD b)) →
        (L.map fun b => (ρ * exchange b.1 b.2).trace.re).sum - (L.map refD).sum ≤
          (3 / 4 : ℝ) * (((L.map fun b => bondFactor (classifyBond b.1 b.2)).sum : ℝ) * ε +
            12 * d * ((L.filter fun b => bondMeetsGate (classifyBond b.1 b.2)).length : ℝ)) +
          ((L.map fun b => bondStrips (classifyBond b.1 b.2)).sum : ℝ) * δ := by
      intro L hL
      induction L with
      | nil => simp
      | cons b rest ih =>
        have hb := bondEnergy_abs_sub_le hBnorm hTinv_herm hBtilde_eq hTinv_op hp0 hp1 hε0 hBdrift hδ
          hGunit hGdiff hβ0 hβ50 hd0 hd50 hu0 hsmall_step hsmall_entry (hL b (List.mem_cons_self ..))
        have hih := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
        have h1 : (ρ * exchange b.1 b.2).trace.re - refD b ≤
            (3 / 4 : ℝ) * ((bondFactor (classifyBond b.1 b.2) : ℝ) * ε +
              if bondMeetsGate (classifyBond b.1 b.2) then 12 * d else 0) +
              (bondStrips (classifyBond b.1 b.2) : ℝ) * δ := (abs_le.mp hb).2
        simp only [List.map_cons, List.sum_cons, List.filter_cons, Nat.cast_add]
        cases hmg : bondMeetsGate (classifyBond b.1 b.2) <;>
          simp only [hmg, ↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one] at h1 ⊢ <;>
          linarith
    have hbound := hlist_err diagonalBondList hrefD
    rw [bondList_counts.2.2.2.1, bondList_counts.2.2.2.2.1, bondList_counts.2.2.2.2.2.1] at hbound
    rw [hsum_eq]
    unfold diagonalAllowance at hr₁
    push_cast at hbound
    linarith
  · -- Crossing nearest lower bound
    set ρ := seamGates G * stripState B (p 0) * (seamGates G)ᴴ
    set ε := entryBudget D β u_res
    have hε_nn : 0 ≤ ε := by unfold ε entryBudget stepBudget; positivity
    have hδ_nn : 0 ≤ δ := le_trans (Finset.sum_nonneg fun i _ => hε0 i) hδ
    have hsum_eq : (∑ h ∈ Ico 6 18, bondEnergy ρ 1 h 2 h) =
        (crossingNearestList.map fun b => (ρ * exchange b.1 b.2).trace.re).sum := by
      simp only [bondEnergy, crossingNearestList, List.map_map, hIco, Function.comp_def]
    have hsub : ∀ b ∈ crossingNearestList, b ∈ nearestBondList := by
      intro b hb
      simp only [crossingNearestList, nearestBondList, List.mem_append, List.mem_flatMap,
        List.mem_map, List.mem_range] at hb ⊢
      rcases hb with ⟨d, hd, rfl⟩
      exact Or.inl ⟨1, by omega, d, hd, rfl⟩
    have hlist_err : ∀ L : List (Window × Window), (∀ b ∈ L, RoundedBondEval Btilde p Gtilde u_res b.1 b.2 (refN b)) →
        (L.map refN).sum - (L.map fun b => (ρ * exchange b.1 b.2).trace.re).sum ≤
          (3 / 4 : ℝ) * (((L.map fun b => bondFactor (classifyBond b.1 b.2)).sum : ℝ) * ε +
            12 * d * ((L.filter fun b => bondMeetsGate (classifyBond b.1 b.2)).length : ℝ)) +
          ((L.map fun b => bondStrips (classifyBond b.1 b.2)).sum : ℝ) * δ := by
      intro L hL
      induction L with
      | nil => simp
      | cons b rest ih =>
        have hb := bondEnergy_abs_sub_le hBnorm hTinv_herm hBtilde_eq hTinv_op hp0 hp1 hε0 hBdrift hδ
          hGunit hGdiff hβ0 hβ50 hd0 hd50 hu0 hsmall_step hsmall_entry (hL b (List.mem_cons_self ..))
        have hih := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
        have h1 : refN b - (ρ * exchange b.1 b.2).trace.re ≤
            (3 / 4 : ℝ) * ((bondFactor (classifyBond b.1 b.2) : ℝ) * ε +
              if bondMeetsGate (classifyBond b.1 b.2) then 12 * d else 0) +
              (bondStrips (classifyBond b.1 b.2) : ℝ) * δ := by linarith [(abs_le.mp hb).1]
        simp only [List.map_cons, List.sum_cons, List.filter_cons, Nat.cast_add]
        cases hmg : bondMeetsGate (classifyBond b.1 b.2) <;>
          simp only [hmg, ↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one] at h1 ⊢ <;>
          linarith
    have hbound := hlist_err crossingNearestList (fun b hb => hrefN b (hsub b hb))
    have hc1 : ((crossingNearestList.map fun b => bondFactor (classifyBond b.1 b.2)).sum : ℝ) ≤
        (30 * 8 + 10 * 192 + 4 * 546 + 4 * 12288 : ℝ) := by
      exact_mod_cast bondList_counts.2.2.2.2.2.2.1
    have hc2 : ((crossingNearestList.filter fun b => bondMeetsGate (classifyBond b.1 b.2)).length : ℝ) ≤ 18 := by
      exact_mod_cast bondList_counts.2.2.2.2.2.2.2.1
    have hc3 : ((crossingNearestList.map fun b => bondStrips (classifyBond b.1 b.2)).sum : ℝ) ≤ 66 := by
      exact_mod_cast bondList_counts.2.2.2.2.2.2.2.2.1
    rw [hsum_eq]
    unfold nearestAllowance at hc₀
    nlinarith
  · -- Crossing diagonal lower bound
    set ρ := seamGates G * stripState B (p 0) * (seamGates G)ᴴ
    set ε := entryBudget D β u_res
    have hε_nn : 0 ≤ ε := by unfold ε entryBudget stepBudget; positivity
    have hδ_nn : 0 ≤ δ := le_trans (Finset.sum_nonneg fun i _ => hε0 i) hδ
    have hsum_eq : (∑ h ∈ Ico 6 18, (bondEnergy ρ 1 h 2 (h + 1) + bondEnergy ρ 1 h 2 (h - 1))) =
        (crossingDiagonalList.map fun b => (ρ * exchange b.1 b.2).trace.re).sum := by
      rw [Finset.sum_add_distrib, hIco, hIco]
      simp only [bondEnergy, crossingDiagonalList, List.map_append, List.sum_append, List.map_map,
        Function.comp_def]
    have hsub : ∀ b ∈ crossingDiagonalList, b ∈ diagonalBondList := by
      intro b hb
      simp only [crossingDiagonalList, diagonalBondList, List.mem_append, List.mem_flatMap,
        List.mem_map, List.mem_range] at hb ⊢
      rcases hb with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · exact Or.inl ⟨1, by omega, d, hd, rfl⟩
      · exact Or.inr ⟨1, by omega, d, hd, rfl⟩
    have hlist_err : ∀ L : List (Window × Window), (∀ b ∈ L, RoundedBondEval Btilde p Gtilde u_res b.1 b.2 (refD b)) →
        (L.map refD).sum - (L.map fun b => (ρ * exchange b.1 b.2).trace.re).sum ≤
          (3 / 4 : ℝ) * (((L.map fun b => bondFactor (classifyBond b.1 b.2)).sum : ℝ) * ε +
            12 * d * ((L.filter fun b => bondMeetsGate (classifyBond b.1 b.2)).length : ℝ)) +
          ((L.map fun b => bondStrips (classifyBond b.1 b.2)).sum : ℝ) * δ := by
      intro L hL
      induction L with
      | nil => simp
      | cons b rest ih =>
        have hb := bondEnergy_abs_sub_le hBnorm hTinv_herm hBtilde_eq hTinv_op hp0 hp1 hε0 hBdrift hδ
          hGunit hGdiff hβ0 hβ50 hd0 hd50 hu0 hsmall_step hsmall_entry (hL b (List.mem_cons_self ..))
        have hih := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
        have h1 : refD b - (ρ * exchange b.1 b.2).trace.re ≤
            (3 / 4 : ℝ) * ((bondFactor (classifyBond b.1 b.2) : ℝ) * ε +
              if bondMeetsGate (classifyBond b.1 b.2) then 12 * d else 0) +
              (bondStrips (classifyBond b.1 b.2) : ℝ) * δ := by linarith [(abs_le.mp hb).1]
        simp only [List.map_cons, List.sum_cons, List.filter_cons, Nat.cast_add]
        cases hmg : bondMeetsGate (classifyBond b.1 b.2) <;>
          simp only [hmg, ↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one] at h1 ⊢ <;>
          linarith
    have hbound := hlist_err crossingDiagonalList (fun b hb => hrefD b (hsub b hb))
    have hc1 : ((crossingDiagonalList.map fun b => bondFactor (classifyBond b.1 b.2)).sum : ℝ) ≤
        (28 * 8 + 6 * 192 + 8 * 546 + 6 * 12288 : ℝ) := by
      exact_mod_cast bondList_counts.2.2.2.2.2.2.2.2.2.1
    have hc2 : ((crossingDiagonalList.filter fun b => bondMeetsGate (classifyBond b.1 b.2)).length : ℝ) ≤ 20 := by
      exact_mod_cast bondList_counts.2.2.2.2.2.2.2.2.2.2.1
    have hc3 : ((crossingDiagonalList.map fun b => bondStrips (classifyBond b.1 b.2)).sum : ℝ) ≤ 68 := by
      exact_mod_cast bondList_counts.2.2.2.2.2.2.2.2.2.2.2
    rw [hsum_eq]
    unfold diagonalAllowance at hc₁
    nlinarith

theorem rotatedStrip_of_rounded (h : RoundedRotatedStrip) : RotatedStrip :=
  stripCertificate_of_rounded h

theorem averagedStrip_of_rounded (h : RoundedRotatedStrip) : AveragedStrip :=
  rotatedStrip_implies_averagedStrip (rotatedStrip_of_rounded h)

theorem narrowStrip_of_rounded (h : RoundedNarrowStrip) : NarrowStrip :=
  stripCertificate_of_roundedUpper h

/-! ### Bond-dimension padding and spin-flip invariance (Part 2 remarks) -/

/-- **Bond-dimension padding (Part 2, Notation paragraph)**: if a bond has `d ≤ D` orthonormal rows
in `(B₀^0 | B₀^1)` (`∑ s, B₀ s * (B₀ s)ᴴ = 1`), they can be padded with `D - d` additional
orthonormal rows inside the `2D`-dimensional row space so that `∑ s, B s * (B s)ᴴ = 1`. -/
theorem exists_orthonormal_padding {d D : ℕ} (hd : d ≤ D)
    (B₀ : Bool → Matrix (Fin d) (Fin D) ℂ)
    (hB₀ : ∑ s : Bool, B₀ s * (B₀ s)ᴴ = 1) :
    ∃ B : Bool → Matrix (Fin D) (Fin D) ℂ,
      (∀ s (a : Fin d) (b : Fin D), B s ⟨a.1, lt_of_lt_of_le a.2 hd⟩ b = B₀ s a b) ∧
      ∑ s : Bool, B s * (B s)ᴴ = 1 := by
  classical
  let Q : Matrix (Fin d) (Bool × Fin D) ℂ := fun a q => B₀ q.1 a q.2
  have hQQ : Q * Qᴴ = 1 := by
    ext a a'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h1 := congrFun (congrFun hB₀ a) a'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at h1 ⊢
    exact h1
  let R : Matrix (Bool × Fin D) (Bool × Fin D) ℂ := 1 - Qᴴ * Q
  have hR_herm : R.IsHermitian := by
    simp only [R, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hR_idem : R * R = R := by
    have hqq : Qᴴ * Q * (Qᴴ * Q) = Qᴴ * Q := by
      calc Qᴴ * Q * (Qᴴ * Q) = Qᴴ * (Q * Qᴴ) * Q := by simp only [Matrix.mul_assoc]
        _ = Qᴴ * (1 : Matrix (Fin d) (Fin d) ℂ) * Q := by rw [hQQ]
        _ = Qᴴ * Q := by rw [Matrix.mul_one]
    calc R * R = (1 - Qᴴ * Q) * (1 - Qᴴ * Q) := rfl
      _ = 1 - Qᴴ * Q - Qᴴ * Q + Qᴴ * Q * (Qᴴ * Q) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
          abel
      _ = R := by rw [hqq]; simp only [R]; abel
  have hQR : Q * R = 0 := by
    calc Q * R = Q * (1 - Qᴴ * Q) := rfl
      _ = Q - (Q * Qᴴ) * Q := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
      _ = Q - (1 : Matrix (Fin d) (Fin d) ℂ) * Q := by rw [hQQ]
      _ = 0 := by rw [Matrix.one_mul, sub_self]
  let U : Matrix (Bool × Fin D) (Bool × Fin D) ℂ := hR_herm.eigenvectorUnitary
  let ev : Bool × Fin D → ℝ := hR_herm.eigenvalues
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hR_herm.eigenvectorUnitary
  have hUUt : U * Uᴴ = 1 := Unitary.coe_mul_star_self hR_herm.eigenvectorUnitary
  have hR_spec : R = U * diagonal (fun k => (ev k : ℂ)) * Uᴴ := hermitian_spectral_eq hR_herm
  have hdiag_eq : Uᴴ * R * U = diagonal (fun k => (ev k : ℂ)) := by
    rw [hR_spec]
    calc Uᴴ * (U * diagonal (fun k => (ev k : ℂ)) * Uᴴ) * U
        = (Uᴴ * U) * diagonal (fun k => (ev k : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = diagonal (fun k => (ev k : ℂ)) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have hev01 : ∀ k, ev k = 0 ∨ ev k = 1 := by
    intro k
    have hsq : diagonal (fun j => ((ev j : ℂ) * (ev j : ℂ))) = diagonal (fun j => (ev j : ℂ)) := by
      calc diagonal (fun j => ((ev j : ℂ) * (ev j : ℂ)))
          = diagonal (fun j => (ev j : ℂ)) * diagonal (fun j => (ev j : ℂ)) := by
            rw [Matrix.diagonal_mul_diagonal]
        _ = (Uᴴ * R * U) * (Uᴴ * R * U) := by rw [hdiag_eq]
        _ = Uᴴ * R * (U * Uᴴ) * R * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (R * R) * U := by rw [hUUt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = diagonal (fun j => (ev j : ℂ)) := by rw [hR_idem, hdiag_eq]
    have hk := congrArg Complex.re (congrFun (congrFun hsq k) k)
    simp only [Matrix.diagonal_apply_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hk
    have hfac : ev k * (ev k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  let S : Finset (Bool × Fin D) := Finset.univ.filter fun k => ev k = 1
  have hS_card : S.card = 2 * D - d := by
    have htr1 : R.trace = ((2 * D : ℕ) : ℂ) - (d : ℂ) := by
      simp only [R, Matrix.trace_sub, Matrix.trace_one, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin]
      rw [Matrix.trace_mul_comm Qᴴ Q, hQQ, Matrix.trace_one, Fintype.card_fin]
    have htr2 : R.trace = ∑ k, (ev k : ℂ) := by
      calc R.trace = (R * (U * Uᴴ)).trace := by rw [hUUt, Matrix.mul_one]
        _ = (Uᴴ * R * U).trace := by
            rw [← Matrix.mul_assoc R U, Matrix.trace_mul_comm _ Uᴴ, Matrix.mul_assoc]
        _ = (diagonal (fun k => (ev k : ℂ))).trace := by rw [hdiag_eq]
        _ = ∑ k, (ev k : ℂ) := by simp [Matrix.trace_diagonal]
    have hsum : (S.card : ℝ) = ∑ k : Bool × Fin D, ev k := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => ev k = 1) ev]
      have h0 : ∑ k ∈ Finset.univ.filter (fun k => ¬ ev k = 1), ev k = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rcases hev01 k with h | h
          · exact h
          · exact ((Finset.mem_filter.mp hk).2 h).elim
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2.symm
    have hre := congrArg Complex.re (htr2.symm.trans htr1)
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.sub_re, Complex.natCast_re] at hre
    rw [← hsum] at hre
    have hnat : (S.card : ℝ) + (d : ℝ) = ((2 * D : ℕ) : ℝ) := by linarith
    have hnat' : S.card + d = 2 * D := by exact_mod_cast hnat
    omega
  have hle : D - d ≤ S.card := by omega
  rcases Finset.exists_subset_card_eq hle with ⟨T, hTS, hTcard⟩
  let eT : Fin (D - d) ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
  let f : Fin (D - d) → Bool × Fin D := fun j => (eT j).1
  have hf_inj : Function.Injective f := Subtype.val_injective.comp eT.injective
  have hf_ev : ∀ j, ev (f j) = 1 := fun j => (Finset.mem_filter.mp (hTS (eT j).2)).2
  have hQU : ∀ (a : Fin d) (j : Fin (D - d)), (Q * U) a (f j) = 0 := by
    intro a j
    have h1 : Q * R * U = 0 := by rw [hQR, Matrix.zero_mul]
    have h2 : Q * R * U = (Q * U) * diagonal (fun k => (ev k : ℂ)) := by
      rw [hR_spec]
      calc Q * (U * diagonal (fun k => (ev k : ℂ)) * Uᴴ) * U
          = Q * U * diagonal (fun k => (ev k : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = Q * U * diagonal (fun k => (ev k : ℂ)) := by rw [hUU, Matrix.mul_one]
    rw [h2] at h1
    have h3 := congrFun (congrFun h1 a) (f j)
    simpa [Matrix.mul_diagonal, hf_ev j] using h3
  let B : Bool → Matrix (Fin D) (Fin D) ℂ := fun s a b =>
    if h : a.1 < d then B₀ s ⟨a.1, h⟩ b else star (U (s, b) (f ⟨a.1 - d, by omega⟩))
  refine ⟨B, fun s a b => by simp [B, a.2], ?_⟩
  ext a a'
  have hsum : (∑ s : Bool, B s * (B s)ᴴ) a a' =
      ∑ q : Bool × Fin D, B q.1 a q.2 * star (B q.1 a' q.2) := by
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [hsum]
  by_cases ha : a.1 < d <;> by_cases ha' : a'.1 < d
  · have h1 := congrFun (congrFun hQQ ⟨a.1, ha⟩) ⟨a'.1, ha'⟩
    change (∑ q : Bool × Fin D, B₀ q.1 ⟨a.1, ha⟩ q.2 * star (B₀ q.1 ⟨a'.1, ha'⟩ q.2)) =
      (1 : Matrix (Fin d) (Fin d) ℂ) ⟨a.1, ha⟩ ⟨a'.1, ha'⟩ at h1
    by_cases heq : a = a'
    · subst heq
      rw [Matrix.one_apply_eq] at h1 ⊢
      simpa [B, ha] using h1
    · have hne_d : (⟨a.1, ha⟩ : Fin d) ≠ ⟨a'.1, ha'⟩ := fun h => heq (Fin.ext (Fin.mk.inj h))
      rw [Matrix.one_apply_ne hne_d] at h1
      rw [Matrix.one_apply_ne heq]
      simpa [B, ha, ha'] using h1
  · have hne : a ≠ a' := fun h => ha' (h ▸ ha)
    have h1 := hQU ⟨a.1, ha⟩ ⟨a'.1 - d, by omega⟩
    rw [Matrix.mul_apply] at h1
    rw [Matrix.one_apply_ne hne]
    simpa [B, ha, ha', Q] using h1
  · have hne : a ≠ a' := fun h => ha (h ▸ ha')
    have h1 := congrArg star (hQU ⟨a'.1, ha'⟩ ⟨a.1 - d, by omega⟩)
    rw [Matrix.mul_apply] at h1
    simp only [Q, star_sum, star_mul', star_zero] at h1
    rw [Matrix.one_apply_ne hne]
    simpa [B, ha, ha', mul_comm] using h1
  · have h1 := congrFun (congrFun hUU (f ⟨a.1 - d, by omega⟩)) (f ⟨a'.1 - d, by omega⟩)
    rw [Matrix.mul_apply] at h1
    simp only [Matrix.conjTranspose_apply] at h1
    by_cases heq : a = a'
    · subst heq
      rw [Matrix.one_apply_eq] at h1 ⊢
      simpa [B, ha] using h1
    · have hne_f : f ⟨a.1 - d, by omega⟩ ≠ f ⟨a'.1 - d, by omega⟩ := fun h => by
        have h2 := congrArg Fin.val (hf_inj h)
        dsimp only at h2
        exact heq (Fin.ext (by omega))
      rw [Matrix.one_apply_ne hne_f] at h1
      rw [Matrix.one_apply_ne heq]
      simpa [B, ha, ha'] using h1

/-- **Invariance under bond-dimension padding**: if `p` is supported on the active bond indices
`< d 0` and two tensor families `B, B'` agree on active rows `< d i` and map active indices into
`< d (i + 1)`, then they define the exact same `stripState`. -/
theorem stripState_padding_invariant {D : ℕ} (d : Fin 24 → ℕ)
    {B B' : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ} {p : Fin D → ℝ}
    (hp : ∀ a : Fin D, d 0 ≤ a.1 → p a = 0)
    (hagree : ∀ i s (a b : Fin D), a.1 < d i → B i s a b = B' i s a b)
    (hclosed : ∀ i s (a b : Fin D), a.1 < d i → d (i + 1) ≤ b.1 → B i s a b = 0) :
    stripState B p = stripState B' p := by
  have hprod : ∀ (k : ℕ) (M : Matrix (Fin D) (Fin D) ℂ) (f : Fin k → Fin 24 × Bool),
      (∀ r : Fin k, (f r).1 = Fin.ofNat 24 r.1) →
      (∀ a b : Fin D, d 0 ≤ a.1 → M a b = 0) →
      (∀ a b : Fin D, d 0 ≤ b.1 → M a b = 0) →
      M * (List.ofFn fun r : Fin k => B (f r).1 (f r).2).prod =
        M * (List.ofFn fun r : Fin k => B' (f r).1 (f r).2).prod ∧
      ∀ a b : Fin D, d (Fin.ofNat 24 k) ≤ b.1 →
        (M * (List.ofFn fun r : Fin k => B (f r).1 (f r).2).prod) a b = 0 := by
    intro k
    induction k with
    | zero =>
      intro M _ _ _ hMb
      refine ⟨rfl, fun a b hb => by simpa using hMb a b hb⟩
    | succ k ih =>
      intro M f hf hMa hMb
      let f' : Fin k → Fin 24 × Bool := fun r => f r.castSucc
      have hf' : ∀ r : Fin k, (f' r).1 = Fin.ofNat 24 r.1 := fun r => hf r.castSucc
      rcases ih M f' hf' hMa hMb with ⟨heq_pre, hsupp_pre⟩
      have hlist (C : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) :
          (List.ofFn fun r : Fin (k + 1) => C (f r).1 (f r).2).prod =
            (List.ofFn fun r : Fin k => C (f' r).1 (f' r).2).prod * C (f (Fin.last k)).1 (f (Fin.last k)).2 := by
        rw [List.ofFn_succ', List.prod_concat]
      rw [hlist B, hlist B', ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      have hsite : (f (Fin.last k)).1 = Fin.ofNat 24 k := hf (Fin.last k)
      have hsucc : Fin.ofNat 24 (k + 1) = Fin.ofNat 24 k + 1 := by ext; simp [Fin.val_add]
      set P := M * (List.ofFn fun r : Fin k => B (f' r).1 (f' r).2).prod
      constructor
      · rw [← heq_pre]
        ext a b
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : c.1 < d (Fin.ofNat 24 k)
        · rw [hsite, hagree _ _ c b hc]
        · rw [hsupp_pre a c (by omega), zero_mul, zero_mul]
      · intro a b hb
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hc : c.1 < d (Fin.ofNat 24 k)
        · rw [hsite, hclosed _ _ c b hc (hsucc ▸ hb), mul_zero]
        · rw [hsupp_pre a c (by omega), zero_mul]
  have hcell (s : Conf (Fin 48)) :
      diagonal (fun a => (p a : ℂ)) *
        (List.ofFn fun m : Fin 48 => B (Fin.ofNat 24 m.1) (s m)).prod =
      diagonal (fun a => (p a : ℂ)) *
        (List.ofFn fun m : Fin 48 => B' (Fin.ofNat 24 m.1) (s m)).prod :=
    (hprod 48 (diagonal (fun a => (p a : ℂ))) (fun m => (Fin.ofNat 24 m.1, s m)) (fun _ => rfl)
      (fun a b ha => by
        by_cases hab : a = b
        · subst hab; simp [hp a ha]
        · simp [hab])
      (fun a b hb => by
        by_cases hab : a = b
        · subst hab; simp [hp a hb]
        · simp [hab])).1
  have hcell_split (C : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) (k : Fin 2) (s : Conf Window) :
      cellTensor C (s ∘ windowSite k 0) * cellTensor C (s ∘ windowSite k 1) =
        (List.ofFn fun m : Fin 48 => C (Fin.ofNat 24 m.1) (s (stripWindowSite k m))).prod := by
    unfold cellTensor; rw [← List.prod_append]; congr 1
  let P0 : Matrix (Fin D) (Fin D) ℂ := diagonal (fun a => if a.1 < d 0 then (1 : ℂ) else 0)
  have hsqrt_diag : diagonal (fun a => (p a : ℂ)) = P0 * diagonal (fun a => (p a : ℂ)) := by
    ext a b; by_cases hab : a = b
    · subst hab
      by_cases ha : a.1 < d 0
      · simp [P0, ha]
      · simp [P0, ha, hp a (by omega)]
    · simp [P0, hab]
  have hP0_herm : P0ᴴ = P0 := by
    ext a b; by_cases hab : a = b
    · subst hab; by_cases ha : a.1 < d 0 <;> simp [P0, ha]
    · simp [P0, hab, Ne.symm hab]
  ext s t
  simp only [stripState]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hL : diagonal (fun a => (p a : ℂ)) * cellTensor B (s ∘ windowSite k 0) * cellTensor B (s ∘ windowSite k 1) *
      (cellTensor B (t ∘ windowSite k 1))ᴴ * (cellTensor B (t ∘ windowSite k 0))ᴴ =
      diagonal (fun a => (p a : ℂ)) *
        (List.ofFn fun m : Fin 48 => B (Fin.ofNat 24 m.1) (s (stripWindowSite k m))).prod *
        ((List.ofFn fun m : Fin 48 => B (Fin.ofNat 24 m.1) (t (stripWindowSite k m))).prod)ᴴ := by
    rw [Matrix.mul_assoc (diagonal _), hcell_split B k s, Matrix.mul_assoc _ (cellTensor B _)ᴴ,
      ← Matrix.conjTranspose_mul, hcell_split B k t, Matrix.mul_assoc]
  have hR : diagonal (fun a => (p a : ℂ)) * cellTensor B' (s ∘ windowSite k 0) * cellTensor B' (s ∘ windowSite k 1) *
      (cellTensor B' (t ∘ windowSite k 1))ᴴ * (cellTensor B' (t ∘ windowSite k 0))ᴴ =
      diagonal (fun a => (p a : ℂ)) *
        (List.ofFn fun m : Fin 48 => B' (Fin.ofNat 24 m.1) (s (stripWindowSite k m))).prod *
        ((List.ofFn fun m : Fin 48 => B' (Fin.ofNat 24 m.1) (t (stripWindowSite k m))).prod)ᴴ := by
    rw [Matrix.mul_assoc (diagonal _), hcell_split B' k s, Matrix.mul_assoc _ (cellTensor B' _)ᴴ,
      ← Matrix.conjTranspose_mul, hcell_split B' k t, Matrix.mul_assoc]
  rw [hL, hR]
  have hP0_t : P0 * (List.ofFn fun m : Fin 48 => B (Fin.ofNat 24 m.1) (t (stripWindowSite k m))).prod =
      P0 * (List.ofFn fun m : Fin 48 => B' (Fin.ofNat 24 m.1) (t (stripWindowSite k m))).prod :=
    (hprod 48 P0 (fun m => (Fin.ofNat 24 m.1, t (stripWindowSite k m))) (fun _ => rfl)
      (fun a b ha => by
        by_cases hab : a = b
        · subst hab; simp [P0, show ¬ a.1 < d 0 by omega]
        · simp [P0, hab])
      (fun a b hb => by
        by_cases hab : a = b
        · subst hab; simp [P0, show ¬ a.1 < d 0 by omega]
        · simp [P0, hab])).1
  calc (diagonal (fun a => (p a : ℂ)) *
          (List.ofFn fun m : Fin 48 => B (Fin.ofNat 24 m.1) (s (stripWindowSite k m))).prod *
          ((List.ofFn fun m : Fin 48 => B (Fin.ofNat 24 m.1) (t (stripWindowSite k m))).prod)ᴴ).trace
      = (P0 * diagonal (fun a => (p a : ℂ)) *
          (List.ofFn fun m : Fin 48 => B (Fin.ofNat 24 m.1) (s (stripWindowSite k m))).prod *
          ((List.ofFn fun m : Fin 48 => B (Fin.ofNat 24 m.1) (t (stripWindowSite k m))).prod)ᴴ).trace := by
        rw [← hsqrt_diag]
    _ = (diagonal (fun a => (p a : ℂ)) *
          (List.ofFn fun m : Fin 48 => B (Fin.ofNat 24 m.1) (s (stripWindowSite k m))).prod *
          (P0 * (List.ofFn fun m : Fin 48 => B (Fin.ofNat 24 m.1) (t (stripWindowSite k m))).prod)ᴴ).trace := by
        rw [Matrix.conjTranspose_mul, hP0_herm, Matrix.mul_assoc P0, Matrix.mul_assoc P0,
          Matrix.trace_mul_comm P0]
        simp only [Matrix.mul_assoc]
    _ = (diagonal (fun a => (p a : ℂ)) *
          (List.ofFn fun m : Fin 48 => B' (Fin.ofNat 24 m.1) (s (stripWindowSite k m))).prod *
          (P0 * (List.ofFn fun m : Fin 48 => B' (Fin.ofNat 24 m.1) (t (stripWindowSite k m))).prod)ᴴ).trace := by
        rw [hcell, hP0_t]
    _ = (diagonal (fun a => (p a : ℂ)) *
          (List.ofFn fun m : Fin 48 => B' (Fin.ofNat 24 m.1) (s (stripWindowSite k m))).prod *
          ((List.ofFn fun m : Fin 48 => B' (Fin.ofNat 24 m.1) (t (stripWindowSite k m))).prod)ᴴ).trace := by
        rw [Matrix.conjTranspose_mul, hP0_herm, ← Matrix.mul_assoc _ _ P0, Matrix.trace_mul_comm _ P0,
          ← Matrix.mul_assoc P0, ← Matrix.mul_assoc P0, ← hsqrt_diag]

/-- Global bit-flip `true ↔ false` on spin configurations. -/
def spinFlipConf {V : Type*} (x : Conf V) : Conf V := fun i => !(x i)

/-- **Spin-flip invariance (Part 2, final paragraph)**: exchanging spin up (`true`) and spin down
(`false`) leaves every two-site Heisenberg exchange operator `S_u · S_v` unchanged. -/
theorem exchange_spinFlip_invariant {V : Type*} [Fintype V] [DecidableEq V] (u v : V) :
    (exchange u v).submatrix spinFlipConf spinFlipConf = exchange u v := by
  have hpauli_flip (a : Fin 3) (b₁ b₂ : Bool) :
      pauli a (!b₁) (!b₂) = (if a = 0 then (1 : ℂ) else -1) * pauli a b₁ b₂ := by
    fin_cases a <;> cases b₁ <;> cases b₂ <;> simp [pauli]
  have hspin_flip (a : Fin 3) (w : V) :
      (spin a w).submatrix spinFlipConf spinFlipConf = (if a = 0 then (1 : ℂ) else -1) • spin a w := by
    ext x y
    simp only [Matrix.submatrix_apply, spin, Matrix.smul_apply, siteOp, smul_eq_mul]
    have hrest : (∀ j : V, j ≠ w → spinFlipConf x j = spinFlipConf y j) ↔ (∀ j : V, j ≠ w → x j = y j) :=
      ⟨fun h j hj => by have := h j hj; revert this; simp only [spinFlipConf]; cases x j <;> cases y j <;> simp,
       fun h j hj => congrArg Bool.not (h j hj)⟩
    by_cases h1 : ∀ j : V, j ≠ w → spinFlipConf x j = spinFlipConf y j
    · rw [if_pos h1, if_pos (hrest.mp h1)]
      change (1 / 2 : ℂ) * pauli a (!(x w)) (!(y w)) = _
      rw [hpauli_flip]; ring
    · rw [if_neg h1, if_neg (mt hrest.mpr h1)]; ring
  have hsub_mul (A C : Op V) :
      (A * C).submatrix spinFlipConf spinFlipConf =
        A.submatrix spinFlipConf spinFlipConf * C.submatrix spinFlipConf spinFlipConf := by
    let eFlip : Conf V ≃ Conf V :=
      { toFun := spinFlipConf, invFun := spinFlipConf,
        left_inv := fun x => by funext i; simp [spinFlipConf],
        right_inv := fun x => by funext i; simp [spinFlipConf] }
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact (eFlip.sum_comp fun z => A (spinFlipConf x) z * C z (spinFlipConf y)).symm
  have hsub_sum (f : Fin 3 → Op V) :
      (∑ a : Fin 3, f a).submatrix spinFlipConf spinFlipConf =
        ∑ a : Fin 3, (f a).submatrix spinFlipConf spinFlipConf := by
    ext x y; simp [Matrix.submatrix_apply, Matrix.sum_apply]
  unfold exchange
  rw [hsub_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hsub_mul, hspin_flip a u, hspin_flip a v, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  fin_cases a <;> simp

private theorem submatrix_mul_equiv {α : Type*} [Fintype α] (e : α ≃ α) (A C : Matrix α α ℂ) :
    (A * C).submatrix e e = A.submatrix e e * C.submatrix e e := by
  ext x y; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (e.sum_comp fun z => A (e x) z * C z (e y)).symm

private theorem trace_submatrix_equiv {α : Type*} [Fintype α] (e : α ≃ α) (M : Matrix α α ℂ) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact e.sum_comp fun x => M x x

private theorem rankOne_isState {α : Type*} [Fintype α] [DecidableEq α] (xall : α) :
    IsState (Matrix.of fun x y : α => if x = xall ∧ y = xall then (1 : ℂ) else 0) := by
  refine ⟨?_, ?_⟩
  · let C : Matrix α α ℂ := Matrix.of fun x y => if x = xall ∧ y = xall then (1 : ℂ) else 0
    have hCC : Matrix.of (fun x y : α => if x = xall ∧ y = xall then (1 : ℂ) else 0) = Cᴴ * C := by
      ext x y
      rw [Matrix.mul_apply, Finset.sum_eq_single xall]
      · by_cases hx : x = xall <;> by_cases hy : y = xall <;>
          simp only [C, Matrix.conjTranspose_apply, Matrix.of_apply, hx, hy, and_self,
            and_true, and_false, ↓reduceIte, star_one, star_zero, mul_one, mul_zero]
      · intro z _ hz
        simp only [C, Matrix.conjTranspose_apply, Matrix.of_apply, hz, false_and,
          ↓reduceIte, star_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ xall)).elim
    rw [hCC]; exact Matrix.posSemidef_conjTranspose_mul_self C
  · rw [Matrix.trace, Finset.sum_eq_single xall]
    · simp [Matrix.diag_apply]
    · intro z _ hz; simp [Matrix.diag_apply, hz]
    · intro h; exact (h (Finset.mem_univ xall)).elim

/-- Swapping `0`/`1` (`false`/`true`) in the MPS tensors and seam gate preserves every `bondEnergy`. -/
theorem bondEnergy_spinFlip {D : ℕ}
    (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) (p : Fin D → ℝ)
    (G : Op (Fin 2 × Fin 4)) (X h X' h' : ℕ) :
    let B' := fun i s => B i (!s)
    let G' := G.submatrix spinFlipConf spinFlipConf
    bondEnergy (seamGates G' * stripState B' p * (seamGates G')ᴴ) X h X' h' =
      bondEnergy (seamGates G * stripState B p * (seamGates G)ᴴ) X h X' h' := by
  dsimp only
  let eFlip : Conf Window ≃ Conf Window :=
    { toFun := spinFlipConf, invFun := spinFlipConf,
      left_inv := fun x => by funext i; simp [spinFlipConf],
      right_inv := fun x => by funext i; simp [spinFlipConf] }
  have hsub_ct (A : Op Window) :
      (Aᴴ).submatrix eFlip eFlip = (A.submatrix eFlip eFlip)ᴴ := by
    ext x y; simp [Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  have hstrip : stripState (fun i s => B i (!s)) p = (stripState B p).submatrix eFlip eFlip := by
    ext x y; rfl
  have hemb_flip (φ : Fin 2 × Fin 4 → Window) :
      embed φ (G.submatrix spinFlipConf spinFlipConf) = (embed φ G).submatrix eFlip eFlip := by
    ext x y
    simp only [embed, Matrix.submatrix_apply]
    have hrest : (∀ j : Window, (∀ a, j ≠ φ a) → x j = y j) ↔
        (∀ j : Window, (∀ a, j ≠ φ a) → eFlip x j = eFlip y j) :=
      ⟨fun h j hj => congrArg Bool.not (h j hj),
       fun h j hj => by have := h j hj; revert this; simp only [eFlip, Equiv.coe_fn_mk, spinFlipConf]; cases x j <;> cases y j <;> simp⟩
    by_cases hr : ∀ j : Window, (∀ a, j ≠ φ a) → x j = y j
    · rw [if_pos hr, if_pos (hrest.mp hr)]; rfl
    · rw [if_neg hr, if_neg (fun h => hr (hrest.mpr h))]
  have hseam : seamGates (G.submatrix spinFlipConf spinFlipConf) =
      (seamGates G).submatrix eFlip eFlip := by
    unfold seamGates
    rw [hemb_flip, hemb_flip, ← submatrix_mul_equiv eFlip]
  have hρ : seamGates (G.submatrix spinFlipConf spinFlipConf) * stripState (fun i s => B i (!s)) p *
      (seamGates (G.submatrix spinFlipConf spinFlipConf))ᴴ =
      (seamGates G * stripState B p * (seamGates G)ᴴ).submatrix eFlip eFlip := by
    rw [hseam, hstrip, ← hsub_ct, ← submatrix_mul_equiv eFlip, ← submatrix_mul_equiv eFlip]
  have hex : (exchange (Fin.ofNat 4 X, Fin.ofNat 24 h) (Fin.ofNat 4 X', Fin.ofNat 24 h')).submatrix eFlip eFlip =
      exchange (Fin.ofNat 4 X, Fin.ofNat 24 h) (Fin.ofNat 4 X', Fin.ofNat 24 h') :=
    exchange_spinFlip_invariant (Fin.ofNat 4 X, Fin.ofNat 24 h) (Fin.ofNat 4 X', Fin.ofNat 24 h')
  rw [bondEnergy, bondEnergy, hρ]
  conv_lhs => rw [← hex]
  rw [← submatrix_mul_equiv eFlip, trace_submatrix_equiv eFlip]

/-! ### Concrete non-vacuous witness for Part 2 -/

private theorem roundedLeftChain_exact {D : ℕ}
    (Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) {u_res : ℝ} (hu : 0 ≤ u_res)
    (L : List (Fin 24 × SiteAction)) (X₀ : Matrix (Fin D) (Fin D) ℂ) :
    IsRoundedLeftChain Btilde u_res L X₀ (leftChain Btilde L X₀) := by
  have hprod (A C : Matrix (Fin D) (Fin D) ℂ) : IsRoundedProd u_res A C (A * C) :=
    fun a b => by simp; linarith
  induction L generalizing X₀ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨i, act⟩
    refine ⟨leftStep Btilde i act X₀, ?_, ih _⟩
    cases act with
    | none =>
      exact ⟨fun s => (Btilde i s)ᴴ * X₀ * Btilde i s,
        fun s => Or.inl ⟨(Btilde i s)ᴴ * X₀, hprod _ _, hprod _ _⟩, rfl⟩
    | some ab =>
      exact Or.inl ⟨(Btilde i ab.1)ᴴ * X₀, hprod _ _, hprod _ _⟩

private theorem bond_combinatorics_nonvacuous :
    ∀ b ∈ nearestBondList ++ diagonalBondList,
      b.1 ≠ b.2 ∧
      (classifyBond b.1 b.2 = .noGate →
        (stripWindowEquiv.symm b.1).1 = (stripWindowEquiv.symm b.2).1) ∧
      (classifyBond b.1 b.2 ≠ .noGate →
        let S : Finset Window := ({b.1, b.2} : Finset Window) ∪
          (if inGate0 b.1 || inGate0 b.2 then Finset.univ.image gateMap0 else ∅) ∪
          (if inGate1 b.1 || inGate1 b.2 then Finset.univ.image gateMap1 else ∅)
        let A₀ : Finset (Fin 48) := Finset.univ.filter fun m => stripWindowSite 0 m ∈ S
        let A₁ : Finset (Fin 48) := Finset.univ.filter fun m => stripWindowSite 1 m ∈ S
        (classifyBond b.1 b.2 = .oneGateBoth ∧ A₀.card = 4 ∧ A₁.card = 4) ∨
        (classifyBond b.1 b.2 = .oneGateOne ∧ A₀.card ≤ 5 ∧ A₁.card ≤ 5) ∨
        (classifyBond b.1 b.2 = .twoGates ∧ A₀.card = 8 ∧ A₁.card = 8)) := by
  decide

/-- **Concrete non-vacuous witness for `RoundedStripCheck` and `stripCertificate_of_rounded`**:
a perturbed `D = 1` rounded tensor and seam gate with strictly positive defects `β > 0`, `d > 0`,
`u_res > 0` satisfies `RoundedStripCheck 1 (1 / 10 ^ 5) 1 1 (-1) (-1)` and hence produces a valid
`StripCertificate 1 (1 / 10 ^ 5) 1 1 (-1) (-1)`. -/
theorem roundedStripCheck_nonvacuous_witness :
    RoundedStripCheck 1 (1 / 10 ^ 5) 1 1 (-1) (-1) ∧
    StripCertificate 1 (1 / 10 ^ 5) 1 1 (-1) (-1) := by
  classical
  let η : ℝ := 1 / 10 ^ 9
  let β : ℝ := 3 / 10 ^ 9
  let d : ℝ := 48 / 10 ^ 9
  let u_res : ℝ := 1 / 10 ^ 12
  let B0 : Fin 24 → Bool → Matrix (Fin 1) (Fin 1) ℂ := fun _ s => if s then 1 else 0
  let Btilde : Fin 24 → Bool → Matrix (Fin 1) (Fin 1) ℂ := fun i s => ((1 + η : ℝ) : ℂ) • B0 i s
  let p : Fin 24 → Fin 1 → ℝ := fun _ _ => 1
  let Gtilde : Op (Fin 2 × Fin 4) := ((1 + η : ℝ) : ℂ) • 1
  have hβ0 : 0 ≤ β := by norm_num [β]
  have hβ50 : β ≤ 1 / 50 := by norm_num [β]
  have hd0 : 0 ≤ d := by norm_num [d]
  have hd50 : d ≤ 1 / 50 := by norm_num [d]
  have hu0 : 0 ≤ u_res := by norm_num [u_res]
  have hsqrt1 : Nat.sqrt 1 = 1 := by decide
  have hsb : stepBudget 1 β u_res = 6 * β + 6 * u_res := by
    unfold stepBudget; rw [hsqrt1]; push_cast; ring
  have hsmall_step : 60 * stepBudget 1 β u_res ≤ 1 := by
    rw [hsb]; norm_num [β, u_res]
  have hsmall_entry : 12288 * entryBudget 1 β u_res ≤ 1 := by
    unfold entryBudget; rw [hsb]; norm_num [β, u_res]
  have hB0_norm : ∀ i, ∑ s : Bool, B0 i s * (B0 i s)ᴴ = 1 := fun i => by
    simp [B0]
  have hR_eq (i : Fin 24) :
      (∑ s : Bool, Btilde i s * (Btilde i s)ᴴ) - 1 = ((((1 + η) ^ 2 - 1 : ℝ) : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have h1 : (∑ s : Bool, Btilde i s * (Btilde i s)ᴴ) =
        (((1 + η) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [Fintype.sum_bool]
      simp only [Btilde, B0, ↓reduceIte, Bool.false_eq_true, smul_zero,
        Matrix.conjTranspose_zero, Matrix.mul_zero, add_zero, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, smul_smul]
      congr 1; push_cast; ring
    rw [h1]
    ext a b; fin_cases a; fin_cases b; simp
  have hBβ : ∀ i, frobNorm (∑ s : Bool, Btilde i s * (Btilde i s)ᴴ - 1) ≤ β := fun i => by
    rw [hR_eq i]
    unfold frobNorm frobNormSq
    simp only [Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.norm_real]
    rw [Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
    norm_num [η, β]
  have hGd : frobNorm (Gtildeᴴ * Gtilde - 1) ≤ d := by
    have h1 : Gtildeᴴ * Gtilde - 1 = ((((1 + η) ^ 2 - 1 : ℝ) : ℂ)) • (1 : Op (Fin 2 × Fin 4)) := by
      simp only [Gtilde, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
        Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      ext a b; by_cases hab : a = b
      · subst hab; simp; ring
      · simp [hab]
    rw [h1]
    unfold frobNorm frobNormSq
    have hsum : (∑ x : Conf (Fin 2 × Fin 4), ∑ y : Conf (Fin 2 × Fin 4),
        ‖((((1 + η) ^ 2 - 1 : ℝ) : ℂ) • (1 : Op (Fin 2 × Fin 4))) x y‖ ^ 2) =
        256 * ((1 + η) ^ 2 - 1) ^ 2 := by
      have hrow (x : Conf (Fin 2 × Fin 4)) :
          (∑ y : Conf (Fin 2 × Fin 4), ‖((((1 + η) ^ 2 - 1 : ℝ) : ℂ) • (1 : Op (Fin 2 × Fin 4))) x y‖ ^ 2) =
          ((1 + η) ^ 2 - 1) ^ 2 := by
        rw [Finset.sum_eq_single x]
        · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.norm_real,
            Real.norm_eq_abs, sq_abs]
        · intro y _ hyx; simp [Ne.symm hyx]
        · intro h; exact (h (Finset.mem_univ x)).elim
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (Conf (Fin 2 × Fin 4)) : ℝ) = 256 := by
        simp [Conf, Fintype.card_prod]
      rw [hcard]
    rw [hsum, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num [η])]
    have h256 : Real.sqrt 256 = 16 := by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h256]; norm_num [η, d]
  have hp0 : ∀ i a, 0 ≤ p i a := fun _ _ => by norm_num [p]
  have hp1 : ∀ i, ∑ a : Fin 1, p i a = 1 := fun _ => by simp [p]
  have hdiag1 (i : Fin 24) : diagonal (fun a : Fin 1 => (p i a : ℂ)) = 1 := by
    ext a b; fin_cases a; fin_cases b; simp [p]
  have hdiag_sqrt (i : Fin 24) : diagonal (fun a : Fin 1 => (Real.sqrt (p i a) : ℂ)) = 1 := by
    ext a b; fin_cases a; fin_cases b; simp [p]
  have hw : ∀ i, 0 ≤ β ∧ β ≤ β ∧
      frobNorm ((∑ s, Btilde i s * (Btilde i s)ᴴ - 1) * diagonal (fun a => (Real.sqrt (p i a) : ℂ))) ≤ β :=
    fun i => ⟨hβ0, le_rfl, by rw [hdiag_sqrt i, Matrix.mul_one]; exact hBβ i⟩
  have ht : ∀ i, 0 ≤ β ∧
      TraceNormLE (∑ s, (Btilde i s)ᴴ * diagonal (fun a => (p i a : ℂ)) * Btilde i s -
        diagonal (fun a => (p (i + 1) a : ℂ))) β := fun i => by
    refine ⟨hβ0, ?_⟩
    have heq : (∑ s, (Btilde i s)ᴴ * diagonal (fun a => (p i a : ℂ)) * Btilde i s) -
        diagonal (fun a => (p (i + 1) a : ℂ)) =
        ((((1 + η) ^ 2 - 1 : ℝ) : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hdiag1 0, Fintype.sum_bool]
      simp only [Btilde, B0, ↓reduceIte, Bool.false_eq_true, smul_zero,
        Matrix.conjTranspose_zero, Matrix.zero_mul, add_zero, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, smul_smul]
      ext a b; fin_cases a; fin_cases b; simp; ring
    rw [heq]
    refine ⟨((((1 + η) ^ 2 - 1 : ℝ) : ℂ)) • 1, 0, ?_, Matrix.PosSemidef.zero, by simp, ?_⟩
    · have hpos : (0 : ℂ) ≤ (((1 + η) ^ 2 - 1 : ℝ) : ℂ) := by
        rw [Complex.le_def]; simp; norm_num [η]
      exact Matrix.PosSemidef.one.smul hpos
    · simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul,
        mul_one, Complex.ofReal_re, Matrix.trace_zero, Complex.zero_re, add_zero]
      norm_num [η, β]
  have hδ : ∑ i : Fin 24, ((1 + β) * (1 + 2 * β) * β + β) ≤ 1 / 10 ^ 5 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [β]
  -- Construct exact rounded evaluation for any bond `b ∈ nearestBondList ++ diagonalBondList`.
  have hex_eval : ∀ b ∈ nearestBondList ++ diagonalBondList,
      ∃ r : ℝ, RoundedBondEval Btilde p Gtilde u_res b.1 b.2 r := by
    intro b hb
    rcases bond_combinatorics_nonvacuous b hb with ⟨hne, hng, hgt⟩
    by_cases hcls : classifyBond b.1 b.2 = .noGate
    · let k := (stripWindowEquiv.symm b.1).1
      have hk2 : (stripWindowEquiv.symm b.2).1 = k := (hng hcls).symm
      let m₁ := (stripWindowEquiv.symm b.1).2
      let m₂ := (stripWindowEquiv.symm b.2).2
      have hm1 : stripWindowSite k m₁ = b.1 := stripWindowEquiv.apply_symm_apply b.1
      have hm2 : stripWindowSite k m₂ = b.2 := by
        have h : stripWindowSite (stripWindowEquiv.symm b.2).1 m₂ = b.2 := stripWindowEquiv.apply_symm_apply b.2
        rwa [hk2] at h
      have hmne : m₁ ≠ m₂ := fun h => hne (by rw [← hm1, ← hm2, h])
      let A : Finset (Fin 48) := {m₁, m₂}
      have hAc : A.card = 2 := Finset.card_pair hmne
      have hu : ∃ m ∈ A, stripWindowSite k m = b.1 := ⟨m₁, by simp [A], hm1⟩
      have hv : ∃ m ∈ A, stripWindowSite k m = b.2 := ⟨m₂, by simp [A], hm2⟩
      let ρtilde : Op (A : Set (Fin 48)) := shiftedReduced Btilde (diagonal (fun a => (p 0 a : ℂ))) 0 47 (by omega) A
      refine ⟨(ρtilde * exchange (⟨Classical.choose hu, (Classical.choose_spec hu).1⟩ : (A : Set (Fin 48)))
        (⟨Classical.choose hv, (Classical.choose_spec hv).1⟩ : (A : Set (Fin 48)))).trace.re, ⟨hne, ?_⟩⟩
      rw [hcls]
      refine ⟨k, 0, 47, by omega, by omega, A, fun m _ => ⟨Nat.zero_le _, by omega⟩, hAc, hu, hv, ρtilde, ?_, rfl⟩
      intro x y
      refine ⟨stripMidActions 0 47 (by omega) A x y, [],
        leftChain Btilde (stripMidActions 0 47 (by omega) A x y) (diagonal (fun a => (p 0 a : ℂ))), 1,
        List.append_nil _, by simp only [stripMidActions, List.length_ofFn, List.length_nil, add_zero]; omega,
        roundedLeftChain_exact Btilde hu0 _ _, rfl, ?_⟩
      simp only [ρtilde, shiftedReduced, Matrix.mul_one, sub_self, norm_zero]
      positivity
    · let S : Finset Window := ({b.1, b.2} : Finset Window) ∪
        (if inGate0 b.1 || inGate0 b.2 then Finset.univ.image gateMap0 else ∅) ∪
        (if inGate1 b.1 || inGate1 b.2 then Finset.univ.image gateMap1 else ∅)
      let A₀ : Finset (Fin 48) := Finset.univ.filter fun m => stripWindowSite 0 m ∈ S
      let A₁ : Finset (Fin 48) := Finset.univ.filter fun m => stripWindowSite 1 m ∈ S
      have hS_eq : S = A₀.image (stripWindowSite 0) ∪ A₁.image (stripWindowSite 1) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_image, A₀, A₁, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hw
          have hw' : stripWindowSite (stripWindowEquiv.symm w).1 (stripWindowEquiv.symm w).2 = w :=
            stripWindowEquiv.apply_symm_apply w
          generalize hp : stripWindowEquiv.symm w = q at hw'
          rcases q with ⟨k, m⟩
          fin_cases k
          · exact Or.inl ⟨m, hw'.symm ▸ hw, hw'⟩
          · exact Or.inr ⟨m, hw'.symm ▸ hw, hw'⟩
        · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> exact hm
      have huS : b.1 ∈ S := by simp [S]
      have hvS : b.2 ∈ S := by simp [S]
      have hg0 : (inGate0 b.1 || inGate0 b.2) = true → ∀ q, gateMap0 q ∈ S := fun h q => by
        simp [S, h]
      have hg1 : (inGate1 b.1 || inGate1 b.2) = true → ∀ q, gateMap1 q ∈ S := fun h q => by
        simp [S, h]
      let ρtilde₀ : Op (A₀ : Set (Fin 48)) := shiftedReduced Btilde (diagonal (fun a => (p 0 a : ℂ))) 0 47 (by omega) A₀
      let ρtilde₁ : Op (A₁ : Set (Fin 48)) := shiftedReduced Btilde (diagonal (fun a => (p 0 a : ℂ))) 0 47 (by omega) A₁
      let ρtildeS : Op (S : Set Window) := stripKronOp hS_eq ρtilde₀ ρtilde₁
      let Gtilde0 : Op (S : Set Window) :=
        if h : (inGate0 b.1 || inGate0 b.2) = true then embed (fun q => ⟨gateMap0 q, hg0 h q⟩) Gtilde else 1
      let Gtilde1 : Op (S : Set Window) :=
        if h : (inGate1 b.1 || inGate1 b.2) = true then embed (fun q => ⟨gateMap1 q, hg1 h q⟩) Gtilde else 1
      let GtildeS : Op (S : Set Window) := Gtilde0 * Gtilde1
      let refVal : ℝ := (GtildeS * ρtildeS * GtildeSᴴ *
        exchange (⟨b.1, huS⟩ : (S : Set Window)) (⟨b.2, hvS⟩ : (S : Set Window))).trace.re
      have hsizes := hgt hcls
      refine ⟨refVal, ⟨hne, ?_⟩⟩
      cases hcc : classifyBond b.1 b.2 with
      | noGate => exact (hcls hcc).elim
      | _ =>
        refine ⟨0, 47, 0, 47, by omega, by omega, by omega, by omega, A₀, A₁,
          fun m _ => ⟨Nat.zero_le _, by omega⟩, fun m _ => ⟨Nat.zero_le _, by omega⟩,
          by rw [hcc] at hsizes; exact hsizes, S, hS_eq, huS, hvS, hg0, hg1, ρtilde₀, ρtilde₁, ?_, ?_, rfl⟩
        · intro x y
          refine ⟨stripMidActions 0 47 (by omega) A₀ x y, [],
            leftChain Btilde (stripMidActions 0 47 (by omega) A₀ x y) (diagonal (fun a => (p 0 a : ℂ))), 1,
            List.append_nil _, by simp only [stripMidActions, List.length_ofFn, List.length_nil, add_zero]; omega,
            roundedLeftChain_exact Btilde hu0 _ _, rfl, ?_⟩
          simp only [ρtilde₀, shiftedReduced, Matrix.mul_one, sub_self, norm_zero]
          positivity
        · intro x y
          refine ⟨stripMidActions 0 47 (by omega) A₁ x y, [],
            leftChain Btilde (stripMidActions 0 47 (by omega) A₁ x y) (diagonal (fun a => (p 0 a : ℂ))), 1,
            List.append_nil _, by simp only [stripMidActions, List.length_ofFn, List.length_nil, add_zero]; omega,
            roundedLeftChain_exact Btilde hu0 _ _, rfl, ?_⟩
          simp only [ρtilde₁, shiftedReduced, Matrix.mul_one, sub_self, norm_zero]
          positivity
  let ref (b : Window × Window) : ℝ :=
    if h : b ∈ nearestBondList ++ diagonalBondList then Classical.choose (hex_eval b h) else 0
  have href_eval (b : Window × Window) (hb : b ∈ nearestBondList ++ diagonalBondList) :
      RoundedBondEval Btilde p Gtilde u_res b.1 b.2 (ref b) := by
    simp only [ref, dif_pos hb]
    exact Classical.choose_spec (hex_eval b hb)
  -- Bound `ref b` via `bondEnergy_abs_sub_le` using the exact unperturbed `(B0, G = 1)`!
  have href_range (b : Window × Window) (hb : b ∈ nearestBondList ++ diagonalBondList) :
      -0.8 ≤ ref b ∧ ref b ≤ 0.3 := by
    have hTinv_herm : ∀ _ : Fin 24, ((((1 + η : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).IsHermitian :=
      fun _ => by ext a b; fin_cases a; fin_cases b; simp
    have hBtilde_eq : ∀ i s, Btilde i s = (((1 + η : ℝ) : ℂ) • 1) * B0 i s := fun i s => by
      simp [Btilde]
    have hTinv_op : ∀ _ : Fin 24, OpNormLE ((((1 + η : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) - 1) (0.51 * β) := by
      intro _
      refine ⟨by positivity, fun x => ?_⟩
      have hsub : (((1 + η : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) - 1 = (η : ℂ) • 1 := by
        ext a b; fin_cases a; fin_cases b; simp
      rw [hsub]
      simp only [Fin.sum_univ_one, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
        norm_mul, Complex.norm_real, mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num [η, β]) (sq_nonneg _)
    have hB0_drift : ∀ i, TraceNormLE (∑ s, (B0 i s)ᴴ * diagonal (fun a => (p i a : ℂ)) * B0 i s -
        diagonal (fun a => (p (i + 1) a : ℂ))) 0 := fun i => by
      have heq : (∑ s, (B0 i s)ᴴ * diagonal (fun a => (p i a : ℂ)) * B0 i s) -
          diagonal (fun a => (p (i + 1) a : ℂ)) = 0 := by
        rw [hdiag1 0]; simp [B0]
      rw [heq]; exact ⟨0, 0, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, by simp, by simp⟩
    have hGdiff : OpNormLE (Gtilde - 1) (0.51 * d) := by
      refine ⟨by positivity, fun x => ?_⟩
      have hsub : Gtilde - 1 = (η : ℂ) • (1 : Op (Fin 2 × Fin 4)) := by
        ext a b; by_cases hab : a = b <;> simp [Gtilde, hab]
      rw [hsub]
      simp_rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul,
        Complex.norm_real, mul_pow, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (by norm_num [η, d])
        (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖x i‖)
    have herr := bondEnergy_abs_sub_le (ε_drift := fun _ => 0) (δ := 0) (G := 1)
      hB0_norm hTinv_herm hBtilde_eq hTinv_op hp0 hp1 (fun _ => le_rfl) hB0_drift (by simp)
      (by simp) hGdiff hβ0 hβ50 hd0 hd50 hu0 hsmall_step hsmall_entry (href_eval b hb)
    let ρ₀ := seamGates (1 : Op (Fin 2 × Fin 4)) * stripState B0 (p 0) * (seamGates 1)ᴴ
    have hρ₀_state : IsState ρ₀ := by
      have hseam1 : seamGates (1 : Op (Fin 2 × Fin 4)) = 1 := by
        simp [seamGates, embed_one]
      have hstrip_state : IsState (stripState B0 (p 0)) := by
        let xall : Conf Window := fun _ => true
        have hval (x y : Conf Window) : stripState B0 (p 0) x y =
            if x = xall ∧ y = xall then 1 else 0 := by
          have hcell (k : Fin 2) (z : Conf Window) :
              cellTensor B0 (z ∘ windowSite k 0) * cellTensor B0 (z ∘ windowSite k 1) =
                if ∀ m : Fin 48, z (stripWindowSite k m) = true then 1 else 0 := by
            have h1 : cellTensor B0 (z ∘ windowSite k 0) * cellTensor B0 (z ∘ windowSite k 1) =
                (List.ofFn fun m : Fin 48 => B0 (Fin.ofNat 24 m.1) (z (stripWindowSite k m))).prod := by
              unfold cellTensor; rw [← List.prod_append]; congr 1
            rw [h1]
            by_cases hall : ∀ m : Fin 48, z (stripWindowSite k m) = true
            · rw [if_pos hall]
              have hlist : (List.ofFn fun m : Fin 48 => B0 (Fin.ofNat 24 m.1) (z (stripWindowSite k m))) =
                  List.replicate 48 (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
                apply List.ext_getElem
                · simp
                · intro n h1 h2
                  have hn : n < 48 := by simpa using h1
                  simp only [List.getElem_ofFn, List.getElem_replicate, B0, hall ⟨n, hn⟩, ↓reduceIte]
              rw [hlist, List.prod_replicate, one_pow]
            · rw [if_neg hall]
              push Not at hall
              rcases hall with ⟨m, hm⟩
              have h0 : (0 : Matrix (Fin 1) (Fin 1) ℂ) ∈
                  List.ofFn fun r : Fin 48 => B0 (Fin.ofNat 24 r.1) (z (stripWindowSite k r)) := by
                rw [List.mem_ofFn]
                exact ⟨m, by simp [B0, hm]⟩
              rcases List.append_of_mem h0 with ⟨l₁, l₂, hl⟩
              rw [hl, List.prod_append, List.prod_cons, Matrix.zero_mul, Matrix.mul_zero]
          have hall_iff (z : Conf Window) :
              (∀ k : Fin 2, ∀ m : Fin 48, z (stripWindowSite k m) = true) ↔ z = xall := by
            constructor
            · intro h; funext w
              have hw : stripWindowSite (stripWindowEquiv.symm w).1 (stripWindowEquiv.symm w).2 = w :=
                stripWindowEquiv.apply_symm_apply w
              rw [← hw]; exact h _ _
            · rintro rfl k m; rfl
          simp only [stripState, hdiag1, Matrix.one_mul]
          by_cases hxy : x = xall ∧ y = xall
          · rw [if_pos hxy]
            refine Finset.prod_eq_one fun k _ => ?_
            rw [Matrix.mul_assoc _ (cellTensor B0 _)ᴴ, ← Matrix.conjTranspose_mul,
              hcell k x, hcell k y, if_pos ((hall_iff x).mpr hxy.1 k),
              if_pos ((hall_iff y).mpr hxy.2 k), Matrix.conjTranspose_one, Matrix.mul_one,
              Matrix.trace_one, Fintype.card_fin, Nat.cast_one]
          · rw [if_neg hxy]
            have hnot : ∃ k : Fin 2, ¬ (∀ m : Fin 48, x (stripWindowSite k m) = true) ∨
                ¬ (∀ m : Fin 48, y (stripWindowSite k m) = true) := by
              by_contra h
              push Not at h
              exact hxy ⟨(hall_iff x).mp (fun k => (h k).1), (hall_iff y).mp (fun k => (h k).2)⟩
            rcases hnot with ⟨k, hk | hk⟩
            · refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
              rw [Matrix.mul_assoc _ (cellTensor B0 _)ᴴ, ← Matrix.conjTranspose_mul, hcell k x,
                if_neg hk, Matrix.zero_mul, Matrix.trace_zero]
            · refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
              rw [Matrix.mul_assoc _ (cellTensor B0 _)ᴴ, ← Matrix.conjTranspose_mul, hcell k y,
                if_neg hk, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.trace_zero]
        have heq : stripState B0 (p 0) = Matrix.of (fun x y : Conf Window => if x = xall ∧ y = xall then (1 : ℂ) else 0) :=
          Matrix.ext hval
        rw [heq]
        exact rankOne_isState xall
      simpa [ρ₀, hseam1] using hstrip_state
    have hne : b.1 ≠ b.2 := (bond_combinatorics_nonvacuous b hb).1
    have hlo : -(3 / 4 : ℝ) ≤ (ρ₀ * exchange b.1 b.2).trace.re := by
      have h1 := trace_mul_mono hρ₀_state.1 (by simpa using exchange_add_posSemidef hne : (exchange b.1 b.2 + (3 / 4 : ℂ) • 1 - 0).PosSemidef)
      simp only [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, Matrix.mul_add, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, hρ₀_state.2, smul_eq_mul, mul_one,
        Complex.add_re] at h1
      have h34 : ((3 / 4 : ℂ)).re = 3 / 4 := by norm_num
      linarith
    have hhi : (ρ₀ * exchange b.1 b.2).trace.re ≤ 1 / 4 := by
      have h1 := trace_mul_mono hρ₀_state.1 (by simpa using quarter_sub_exchange_posSemidef hne : ((1 / 4 : ℂ) • 1 - exchange b.1 b.2).PosSemidef)
      simp only [Matrix.mul_smul, Matrix.trace_smul, hρ₀_state.2, smul_eq_mul, mul_one] at h1
      have h14 : ((1 / 4 : ℂ)).re = 1 / 4 := by norm_num
      linarith
    have hbf : (bondFactor (classifyBond b.1 b.2) : ℝ) ≤ 12288 := by
      cases classifyBond b.1 b.2 <;> norm_num [bondFactor]
    have hε_val : entryBudget 1 β u_res = 183 * (6 * β + 6 * u_res) + u_res := by
      unfold entryBudget; rw [hsb]; ring
    have herr_num : |(ρ₀ * exchange b.1 b.2).trace.re - ref b| ≤ 0.05 := by
      have h1 : (3 / 4 : ℝ) * ((bondFactor (classifyBond b.1 b.2) : ℝ) * entryBudget 1 β u_res +
          if bondMeetsGate (classifyBond b.1 b.2) then 12 * d else 0) +
          (bondStrips (classifyBond b.1 b.2) : ℝ) * 0 ≤ 0.05 := by
        have hmg : (if bondMeetsGate (classifyBond b.1 b.2) then 12 * d else 0) ≤ 12 * d := by
          split_ifs <;> linarith
        have hε_nn : 0 ≤ entryBudget 1 β u_res := by rw [hε_val]; norm_num [β, u_res]
        have hbf_mul : (bondFactor (classifyBond b.1 b.2) : ℝ) * entryBudget 1 β u_res ≤
            12288 * entryBudget 1 β u_res := mul_le_mul_of_nonneg_right hbf hε_nn
        have hnum : 12288 * entryBudget 1 β u_res + 12 * d ≤ 0.06 := by
          rw [hε_val]; norm_num [β, d, u_res]
        rw [mul_zero, add_zero]
        have hstep : (3 / 4 : ℝ) * ((bondFactor (classifyBond b.1 b.2) : ℝ) * entryBudget 1 β u_res +
            if bondMeetsGate (classifyBond b.1 b.2) then 12 * d else 0) ≤
            (3 / 4 : ℝ) * (12288 * entryBudget 1 β u_res + 12 * d) :=
          mul_le_mul_of_nonneg_left (add_le_add hbf_mul hmg) (by norm_num)
        have hstep2 : (3 / 4 : ℝ) * (12288 * entryBudget 1 β u_res + 12 * d) ≤ (3 / 4 : ℝ) * 0.06 :=
          mul_le_mul_of_nonneg_left hnum (by norm_num)
        linarith
      exact herr.trans h1
    rcases abs_le.mp herr_num with ⟨h1, h2⟩
    constructor <;> linarith
  have hsum_le (L : List (Window × Window)) (hsub : ∀ b ∈ L, b ∈ nearestBondList ++ diagonalBondList) :
      (L.map ref).sum ≤ (L.length : ℝ) * 0.3 := by
    induction L with
    | nil => simp
    | cons b rest ih =>
      have hb := (href_range b (hsub b (List.mem_cons_self ..))).2
      have hrest := ih fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  have hsum_ge (L : List (Window × Window)) (hsub : ∀ b ∈ L, b ∈ nearestBondList ++ diagonalBondList) :
      -(0.8 * (L.length : ℝ)) ≤ (L.map ref).sum := by
    induction L with
    | nil => simp
    | cons b rest ih =>
      have hb := (href_range b (hsub b (List.mem_cons_self ..))).1
      have hrest := ih fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  have hlenN : nearestBondList.length = 48 := by decide
  have hlenD : diagonalBondList.length = 48 := by decide
  have hlenCN : crossingNearestList.length = 12 := by decide
  have hlenCD : crossingDiagonalList.length = 24 := by decide
  have hsubCN : ∀ b ∈ crossingNearestList, b ∈ nearestBondList ++ diagonalBondList := by
    intro b hb
    apply List.mem_append_left
    simp only [crossingNearestList, nearestBondList, List.mem_append, List.mem_flatMap,
      List.mem_map, List.mem_range] at hb ⊢
    rcases hb with ⟨k, hk, rfl⟩; exact Or.inl ⟨1, by omega, k, hk, rfl⟩
  have hsubCD : ∀ b ∈ crossingDiagonalList, b ∈ nearestBondList ++ diagonalBondList := by
    intro b hb
    apply List.mem_append_right
    simp only [crossingDiagonalList, diagonalBondList, List.mem_append, List.mem_flatMap,
      List.mem_map, List.mem_range] at hb ⊢
    rcases hb with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact Or.inl ⟨1, by omega, k, hk, rfl⟩
    · exact Or.inr ⟨1, by omega, k, hk, rfl⟩
  have hε_val : entryBudget 1 β u_res = 183 * (6 * β + 6 * u_res) + u_res := by
    unfold entryBudget; rw [hsb]; ring
  have hallowN : nearestAllowance (entryBudget 1 β u_res) d + 66 * (1 / 10 ^ 5 : ℝ) / 24 ≤ 0.2 := by
    unfold nearestAllowance; rw [hε_val]; norm_num [β, d, u_res]
  have hallowD : diagonalAllowance (entryBudget 1 β u_res) d + 68 * (1 / 10 ^ 5 : ℝ) / 24 ≤ 0.2 := by
    unfold diagonalAllowance; rw [hε_val]; norm_num [β, d, u_res]
  have hcheck : RoundedStripCheck 1 (1 / 10 ^ 5) 1 1 (-1) (-1) :=
    ⟨Btilde, p, Gtilde, β, d, u_res, fun _ => β, fun _ => β, ref, ref,
      hβ0, hβ50, hd0, hd50, hu0, hsmall_step, hsmall_entry, hBβ, hGd,
      hp0, hp1, hw, ht, hδ,
      fun b hb => href_eval b (List.mem_append_left _ hb),
      fun b hb => href_eval b (List.mem_append_right _ hb),
      by have h1 := hsum_le nearestBondList (fun b hb => List.mem_append_left _ hb); rw [hlenN] at h1; norm_num at h1; linarith,
      by have h1 := hsum_le diagonalBondList (fun b hb => List.mem_append_right _ hb); rw [hlenD] at h1; norm_num at h1; linarith,
      by have h1 := hsum_ge crossingNearestList hsubCN; rw [hlenCN] at h1; norm_num at h1; linarith,
      by have h1 := hsum_ge crossingDiagonalList hsubCD; rw [hlenCD] at h1; norm_num at h1; linarith⟩
  exact ⟨hcheck, stripCertificate_of_rounded hcheck⟩

end J1J2NeelLRO
