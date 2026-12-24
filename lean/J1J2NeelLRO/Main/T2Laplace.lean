-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Main.T1Unique
public import J1J2NeelLRO.Main.T1ReflectionPositivity
public import J1J2NeelLRO.Main.T2Moments

/-!
# Theorem 1.2 (1): reflection positivity in imaginary time
-/

public section

open Matrix Finset Filter
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {g : ℝ}

private theorem extend_smul_timeWord {V : Type*} [Fintype V] [DecidableEq V]
    (A : Set V) [DecidablePred (· ∈ A)] (c : ℂ) (b : Op A) :
    extend A (c • b) = c • extend A b := by
  classical
  ext x y
  change
    (if ∀ j, j ∉ A → x j = y j then
      c * b (fun i => x i) (fun i => y i) else 0) =
    c * (if ∀ j, j ∉ A → x j = y j then
      b (fun i => x i) (fun i => y i) else 0)
  split_ifs <;> simp

private theorem supportedOn_smul_timeWord {V : Type*} [Fintype V] [DecidableEq V]
    {A : Set V} [DecidablePred (· ∈ A)] {B : Op V}
    (hB : SupportedOn A B) (c : ℂ) :
    SupportedOn A (c • B) := by
  rcases hB with ⟨b, rfl⟩
  exact ⟨c • b, (extend_smul_timeWord A c b).symm⟩

/-- An insertion is the staggered spin at its prescribed time and the identity otherwise. -/
private noncomputable def timeInsertion {ι : Type}
    (u : ι → Site L) (s : ι → ℝ) (τ : ℝ) (α : ι) : Op (Site L) :=
  if s α = τ then (stag (u α) : ℂ) • spin 2 (u α) else 1

private theorem timeInsertion_supportedOn
    (ax : Bool) (n : ZMod L) {ι : Type}
    (u : ι → Site L) (s : ι → ℝ)
    (hU : ∀ α, u α ∈ halfTorus ax n) (τ : ℝ) (α : ι) :
    SupportedOn (halfTorus ax n) (timeInsertion u s τ α) := by
  classical
  by_cases h : s α = τ
  · simpa only [timeInsertion, ite_eq_left h] using
      (supportedOn_smul_timeWord
        (spin_supportedOn (hU α) 2) (stag (u α) : ℂ))
  · simpa only [timeInsertion, ite_eq_right h] using
      (show SupportedOn (halfTorus ax n) (1 : Op (Site L)) from
        ⟨1, (extend_one (halfTorus ax n)).symm⟩)

/-- The thermal word has one reflection-cone insertion at each listed time. -/
private noncomputable def thermalTimeWord {ι : Type}
    (ax : Bool) (n : ZMod L) (g : ℝ)
    (u : ι → Site L) (s : ι → ℝ) :
    ℝ → List ℝ → ι → ι → Op (Site L)
  | β, [], _, _ =>
      NormedSpace.exp (-(β : ℂ) • hamiltonian L g)
  | β, τ :: times, α, γ =>
      NormedSpace.exp (-((β - τ : ℝ) : ℂ) • hamiltonian L g) *
        (timeInsertion u s τ α *
          timeReflection ax n (timeInsertion u s τ γ)) *
        thermalTimeWord ax n g u s τ times α γ

/-- A decreasing list of times in the thermal interval gives a word in the reflection cone. -/
private theorem thermalTimeWord_mem_reflCone
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (ax : Bool) (n : ZMod L) {ι : Type} [Fintype ι]
    (u : ι → Site L) (s : ι → ℝ)
    (hU : ∀ α, u α ∈ halfTorus ax n)
    {β : ℝ} (hβ : 0 ≤ β) (times : List ℝ)
    (htimes : times.Pairwise (fun a b : ℝ => b ≤ a))
    (hbound : ∀ τ ∈ times, τ ∈ Set.Icc 0 β) :
    thermalTimeWord ax n g u s β times ∈ reflCone ax n ι := by
  revert hβ htimes hbound
  induction times generalizing β with
  | nil =>
      intro hβ _ _
      simpa only [thermalTimeWord] using
        (exp_hamiltonian_mem_reflCone
          (ax := ax) (n := n) (ι := ι) hL h4 hg hg' hβ)
  | cons τ times ih =>
      intro hβ htimes hbound
      have hτ : τ ∈ Set.Icc 0 β := hbound τ (by simp)
      have hpair :
          (∀ t ∈ times, t ≤ τ) ∧
            times.Pairwise (fun a b : ℝ => b ≤ a) :=
        List.pairwise_cons.mp htimes
      have htail :
          thermalTimeWord ax n g u s τ times ∈ reflCone ax n ι := by
        apply ih (β := τ) hτ.1 hpair.2
        intro t ht
        exact ⟨(hbound t (by simp [ht])).1, hpair.1 t ht⟩
      have hgap :
          (fun _ _ : ι =>
            NormedSpace.exp (-((β - τ : ℝ) : ℂ) • hamiltonian L g)) ∈
              reflCone ax n ι :=
        exp_hamiltonian_mem_reflCone hL h4 hg hg' (sub_nonneg.mpr hτ.2)
      have hins :
          (fun α γ =>
            timeInsertion u s τ α *
              timeReflection ax n (timeInsertion u s τ γ)) ∈
                reflCone ax n ι :=
        reflCone_single (fun α => timeInsertion_supportedOn ax n u s hU τ α)
      exact reflCone_mul hL (reflCone_mul hL hgap hins) htail

/-- Division by the positive partition function preserves positivity of cone traces. -/
private theorem normalized_thermal_trace_posSemidef
    (hL : Even L) (ax : Bool) (n : ZMod L) (β : ℝ)
    {ι : Type} [Fintype ι] {Y : ι → ι → Op (Site L)}
    (hY : Y ∈ reflCone ax n ι) :
    (Matrix.of fun α γ =>
      (Y α γ).trace /
        (NormedSpace.exp (-(β : ℂ) • hamiltonian L g)).trace).PosSemidef := by
  have htrace := reflCone_trace_posSemidef hL hY
  let Z : ℂ := (NormedSpace.exp (-(β : ℂ) • hamiltonian L g)).trace
  have hZ : 0 < Z :=
    trace_exp_pos (hamiltonian_isHermitian (L := L) g) β
  have hZre : 0 < Z.re := (Complex.pos_iff.mp hZ).1
  have hZeq : Z = (Z.re : ℂ) :=
    Complex.eq_re_of_ofReal_le (r := 0) (le_of_lt hZ)
  have hc : (0 : ℂ) ≤ Z⁻¹ := by
    rw [hZeq, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt hZre))
  have heq :
      (Matrix.of fun α γ => (Y α γ).trace / Z) =
        Z⁻¹ • (Matrix.of fun α γ => (Y α γ).trace) := by
    ext α γ
    change (Y α γ).trace / Z = Z⁻¹ * (Y α γ).trace
    rw [div_eq_mul_inv, mul_comm]
  change (Matrix.of fun α γ => (Y α γ).trace / Z).PosSemidef
  rw [heq]
  exact htrace.smul hc

/-- The one-parameter exponential generated by the Hamiltonian. -/
private noncomputable def timeExp_timeWord (g t : ℝ) : Op (Site L) :=
  NormedSpace.exp ((t : ℂ) • hamiltonian L g)

private theorem timeExp_zero_timeWord (g : ℝ) :
    timeExp_timeWord (L := L) g 0 = 1 := by
  simp [timeExp_timeWord]

private theorem timeExp_add_timeWord (g a b : ℝ) :
    timeExp_timeWord (L := L) g (a + b) =
      timeExp_timeWord g a * timeExp_timeWord g b := by
  have hc :
      Commute ((a : ℂ) • hamiltonian L g) ((b : ℂ) • hamiltonian L g) :=
    ((Commute.refl (hamiltonian L g)).smul_left (a : ℂ)).smul_right (b : ℂ)
  simpa only [timeExp_timeWord, Complex.ofReal_add, add_smul] using
    (Matrix.exp_add_of_commute
      ((a : ℂ) • hamiltonian L g) ((b : ℂ) • hamiltonian L g) hc)

private theorem evolve_eq_timeExp_timeWord (g t : ℝ) (A : Op (Site L)) :
    evolve (hamiltonian L g) t A =
      timeExp_timeWord g t * A * timeExp_timeWord g (-t) := by
  simp only [evolve, timeExp_timeWord, Complex.ofReal_neg]

private theorem timeExp_conj_one_timeWord (g t : ℝ) :
    timeExp_timeWord (L := L) g t * 1 * timeExp_timeWord g (-t) = 1 := by
  rw [mul_one, ← timeExp_add_timeWord, add_neg_cancel, timeExp_zero_timeWord]

/-- Conjugation by the time exponential preserves multiplication. -/
private theorem timeExp_conj_mul_timeWord (g t : ℝ) (A B : Op (Site L)) :
    timeExp_timeWord g t * (A * B) * timeExp_timeWord g (-t) =
      (timeExp_timeWord g t * A * timeExp_timeWord g (-t)) *
        (timeExp_timeWord g t * B * timeExp_timeWord g (-t)) := by
  have hcancel :
      timeExp_timeWord (L := L) g (-t) * timeExp_timeWord g t = 1 := by
    rw [← timeExp_add_timeWord, neg_add_cancel, timeExp_zero_timeWord]
  symm
  calc
    (timeExp_timeWord g t * A * timeExp_timeWord g (-t)) *
        (timeExp_timeWord g t * B * timeExp_timeWord g (-t)) =
      timeExp_timeWord g t * A *
        ((timeExp_timeWord g (-t) * timeExp_timeWord g t) * B) *
          timeExp_timeWord g (-t) := by
            simp only [mul_assoc]
    _ = timeExp_timeWord g t * (A * B) * timeExp_timeWord g (-t) := by
      rw [hcancel]
      simp only [one_mul, mul_assoc]

/-- Moving an exponential gap to the left produces an evolved insertion. -/
private theorem timeExp_bridge_timeWord (g β τ : ℝ) (A : Op (Site L)) :
    timeExp_timeWord g (-(β - τ)) * A * timeExp_timeWord g (-τ) =
      timeExp_timeWord g (-β) *
        (timeExp_timeWord g τ * A * timeExp_timeWord g (-τ)) := by
  have h : -(β - τ) = -β + τ := by ring
  rw [h, timeExp_add_timeWord]
  simp only [mul_assoc]

/-- A list product with two prescribed insertion times. -/
private noncomputable def pairInsertionProduct_timeWord
    (A B : Op (Site L)) (a b : ℝ) : List ℝ → Op (Site L)
  | [] => 1
  | τ :: times =>
      ((if a = τ then A else 1) * (if b = τ then B else 1)) *
        pairInsertionProduct_timeWord A B a b times

/-- A decreasing list without repetitions orders its two possible insertions. -/
private theorem pairInsertionProduct_eq_timeWord
    (A B : Op (Site L)) (a b : ℝ) (times : List ℝ)
    (htimes : times.Pairwise (fun x y : ℝ => y ≤ x))
    (hnodup : times.Nodup) :
    pairInsertionProduct_timeWord A B a b times =
      if a ∈ times then
        if b ∈ times then
          (if b ≤ a then A * B else B * A)
        else A
      else if b ∈ times then B else 1 := by
  classical
  revert htimes hnodup
  induction times with
  | nil =>
      intro _ _
      simp [pairInsertionProduct_timeWord]
  | cons τ times ih =>
      intro htimes hnodup
      have hpair := List.pairwise_cons.mp htimes
      have hdup := List.nodup_cons.mp hnodup
      have ih' := ih hpair.2 hdup.2
      by_cases ha : a = τ
      · subst a
        by_cases hb : b = τ
        · subst b
          simp [pairInsertionProduct_timeWord, ih', hdup.1]
        · by_cases hm : b ∈ times
          · have hle : b ≤ τ := hpair.1 b hm
            simp [pairInsertionProduct_timeWord, ih', hb, hdup.1,
              hm, hle]
          · simp [pairInsertionProduct_timeWord, ih', hb, hdup.1,
              hm]
      · by_cases hb : b = τ
        · subst b
          by_cases hm : a ∈ times
          · have hnot : ¬ τ ≤ a := by
              intro h
              exact ha (le_antisymm (hpair.1 a hm) h)
            simp [pairInsertionProduct_timeWord, ih', ha, hdup.1,
              hm, hnot]
          · simp [pairInsertionProduct_timeWord, ih', ha, hdup.1,
              hm]
        · simp [pairInsertionProduct_timeWord, ih', ha, hb]

/-- Exponential cancellation turns the thermal word into a product of evolved insertions. -/
private theorem thermalTimeWord_eq_pairInsertionProduct_timeWord
    (hL : Even L) (ax : Bool) (n : ZMod L) (β : ℝ)
    {ι : Type} [Fintype ι] (u : ι → Site L) (s : ι → ℝ)
    (times : List ℝ) (α γ : ι) :
    thermalTimeWord ax n g u s β times α γ =
      timeExp_timeWord g (-β) *
        pairInsertionProduct_timeWord
          (evolve (hamiltonian L g) (s α)
            ((stag (u α) : ℂ) • spin 2 (u α)))
          (evolve (hamiltonian L g) (s γ)
            ((stag (mirror ax n (u γ)) : ℂ) • spin 2 (mirror ax n (u γ))))
          (s α) (s γ) times := by
  induction times generalizing β with
  | nil =>
      simp only [thermalTimeWord, pairInsertionProduct_timeWord,
        mul_one, timeExp_timeWord, Complex.ofReal_neg]
  | cons τ times ih =>
      let A : Op (Site L) :=
        evolve (hamiltonian L g) (s α)
          ((stag (u α) : ℂ) • spin 2 (u α))
      let B : Op (Site L) :=
        evolve (hamiltonian L g) (s γ)
          ((stag (mirror ax n (u γ)) : ℂ) • spin 2 (mirror ax n (u γ)))
      let F : Op (Site L) :=
        timeInsertion u s τ α * timeReflection ax n (timeInsertion u s τ γ)
      let P : Op (Site L) :=
        pairInsertionProduct_timeWord A B (s α) (s γ) times
      have hleft :
          timeExp_timeWord g τ * timeInsertion u s τ α *
              timeExp_timeWord g (-τ) =
            if s α = τ then A else 1 := by
        by_cases h : s α = τ
        · simp only [timeInsertion, ite_eq_left h]
          simp only [A, evolve_eq_timeExp_timeWord, h]
        · simp only [timeInsertion, ite_eq_right h, timeExp_conj_one_timeWord]
      have hright :
          timeExp_timeWord g τ *
              timeReflection ax n (timeInsertion u s τ γ) *
                timeExp_timeWord g (-τ) =
            if s γ = τ then B else 1 := by
        by_cases h : s γ = τ
        · simp only [timeInsertion, ite_eq_left h, timeReflection_stag_spin hL]
          simp only [B, evolve_eq_timeExp_timeWord, h]
        · simp only [timeInsertion, ite_eq_right h, timeReflection_one,
            timeExp_conj_one_timeWord]
      have hins :
          timeExp_timeWord g τ * F * timeExp_timeWord g (-τ) =
            (if s α = τ then A else 1) * (if s γ = τ then B else 1) := by
        dsimp only [F]
        rw [timeExp_conj_mul_timeWord, hleft, hright]
      calc
        thermalTimeWord ax n g u s β (τ :: times) α γ =
            timeExp_timeWord g (-(β - τ)) * F *
              (timeExp_timeWord g (-τ) * P) := by
          rw [thermalTimeWord, ih]
          simp only [timeExp_timeWord, Complex.ofReal_neg, F, P, A, B]
        _ = (timeExp_timeWord g (-β) *
              (timeExp_timeWord g τ * F * timeExp_timeWord g (-τ))) * P := by
          rw [← mul_assoc, timeExp_bridge_timeWord]
        _ = timeExp_timeWord g (-β) *
              pairInsertionProduct_timeWord A B (s α) (s γ) (τ :: times) := by
          rw [hins]
          simp only [pairInsertionProduct_timeWord, P, mul_assoc]

/-- A decreasing list containing each insertion time once gives the time-ordered correlation. -/
private theorem thermalTimeWord_trace_representation
    (hL : Even L) (ax : Bool) (n : ZMod L) (β : ℝ)
    {ι : Type} [Fintype ι] (u : ι → Site L) (s : ι → ℝ)
    (times : List ℝ)
    (htimes : times.Pairwise (fun a b : ℝ => b ≤ a))
    (hnodup : times.Nodup)
    (hcover : ∀ α, s α ∈ times) (α γ : ι) :
    timeKernel β g (u α) (mirror ax n (u γ)) (s α) (s γ) =
      (thermalTimeWord ax n g u s β times α γ).trace /
        (NormedSpace.exp (-(β : ℂ) • hamiltonian L g)).trace := by
  let A : Op (Site L) :=
    evolve (hamiltonian L g) (s α)
      ((stag (u α) : ℂ) • spin 2 (u α))
  let B : Op (Site L) :=
    evolve (hamiltonian L g) (s γ)
      ((stag (mirror ax n (u γ)) : ℂ) • spin 2 (mirror ax n (u γ)))
  have hproduct :
      pairInsertionProduct_timeWord A B (s α) (s γ) times =
        if s γ ≤ s α then A * B else B * A := by
    simpa only [ite_eq_left (hcover α), ite_eq_left (hcover γ)] using
      (pairInsertionProduct_eq_timeWord A B (s α) (s γ) times htimes hnodup)
  rw [thermalTimeWord_eq_pairInsertionProduct_timeWord
    (g := g) hL ax n β u s times α γ, hproduct]
  simp only [timeKernel, gibbsMean, A, B, timeExp_timeWord, Complex.ofReal_neg]

/-- Sorting the distinct insertion times expresses the kernel as a normalized thermal word. -/
private theorem exists_thermalTimeWord_representation
    (hL : Even L) (ax : Bool) (n : ZMod L) (β : ℝ)
    {ι : Type} [Fintype ι] (u : ι → Site L) (s : ι → ℝ)
    (hs : ∀ α, s α ∈ Set.Icc 0 β) :
    ∃ times : List ℝ,
      times.Pairwise (fun a b : ℝ => b ≤ a) ∧
      (∀ τ ∈ times, τ ∈ Set.Icc 0 β) ∧
      ∀ α γ,
        timeKernel β g (u α) (mirror ax n (u γ)) (s α) (s γ) =
          (thermalTimeWord ax n g u s β times α γ).trace /
            (NormedSpace.exp (-(β : ℂ) • hamiltonian L g)).trace := by
  classical
  let times : List ℝ :=
    (Finset.univ.image s).sort (fun a b : ℝ => b ≤ a)
  have htimes : times.Pairwise (fun a b : ℝ => b ≤ a) := by
    simpa only [times] using
      (Finset.pairwise_sort
        (s := Finset.univ.image s) (r := fun a b : ℝ => b ≤ a))
  have hnodup : times.Nodup := by
    simpa only [times] using
      (Finset.sort_nodup
        (s := Finset.univ.image s) (r := fun a b : ℝ => b ≤ a))
  have hmem (τ : ℝ) : τ ∈ times ↔ ∃ α, s α = τ := by
    simp [times]
  have hcover : ∀ α, s α ∈ times := by
    intro α
    exact (hmem (s α)).mpr ⟨α, rfl⟩
  refine ⟨times, htimes, ?_, ?_⟩
  · intro τ hτ
    rcases (hmem τ).mp hτ with ⟨α, rfl⟩
    exact hs α
  · intro α γ
    exact thermalTimeWord_trace_representation
      (g := g) hL ax n β u s times htimes hnodup hcover α γ

/-- The normalized thermal-word representation proves finite-temperature kernel positivity. -/
private theorem thermal_timeKernel_reflection_posSemidef_timeWord
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (ax : Bool) (n : ZMod L) (β : ℝ) (hβ : 0 < β)
    {ι : Type} [Fintype ι] (u : ι → Site L) (s : ι → ℝ)
    (hU : ∀ α, u α ∈ halfTorus ax n)
    (hs : ∀ α, s α ∈ Set.Icc 0 β) :
    (Matrix.of fun α γ =>
      timeKernel β g (u α) (mirror ax n (u γ)) (s α) (s γ)).PosSemidef := by
  obtain ⟨times, htimes, hbounds, heq⟩ :=
    exists_thermalTimeWord_representation (g := g) hL ax n β u s hs
  have hword :=
    thermalTimeWord_mem_reflCone
      hL h4 hg hg' ax n u s hU (le_of_lt hβ) times htimes hbounds
  have hnorm :=
    normalized_thermal_trace_posSemidef (g := g) hL ax n β hword
  simpa only [← heq] using hnorm

/-- Positive semidefiniteness is preserved by an entrywise matrix limit. -/
private theorem posSemidef_of_tendsto_timeWord
    {ι : Type} [Fintype ι]
    {f : ℝ → Matrix ι ι ℂ} {M : Matrix ι ι ℂ}
    (hf : Tendsto f atTop (nhds M))
    (hpos : ∀ᶠ β in atTop, (f β).PosSemidef) :
    M.PosSemidef := by
  classical
  have hentry (i j : ι) :
      Tendsto (fun β : ℝ => f β i j) atTop (nhds (M i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf i) j
  constructor
  · change Mᴴ = M
    ext i j
    change star (M j i) = M i j
    have heq :
        (fun β : ℝ => star (f β j i)) =ᶠ[atTop]
          (fun β : ℝ => f β i j) := by
      filter_upwards [hpos] with β hβ
      exact congrArg (fun A : Matrix ι ι ℂ => A i j) hβ.1
    exact tendsto_nhds_unique ((hentry j i).star)
      ((tendsto_congr' heq).mpr (hentry i j))
  · intro x
    have hcont :
        Continuous (fun A : Matrix ι ι ℂ =>
          x.sum fun i xi => x.sum fun j xj => star xi * A i j * xj) := by
      simp only [Finsupp.sum]
      fun_prop
    exact ge_of_tendsto ((hcont.tendsto M).comp hf)
      (hpos.mono fun β hβ => hβ.2 x)

/-- The ground-state time-ordered kernel uses the same imaginary-time evolved insertions. -/
private noncomputable def groundTimeKernel_timeWord
    (g : ℝ) (u v : Site L) (s t : ℝ) : ℂ :=
  let H := hamiltonian L g
  let Xu := evolve H s ((stag u : ℂ) • spin 2 u)
  let Xv := evolve H t ((stag v : ℂ) • spin 2 v)
  groundMean H (if t ≤ s then Xu * Xv else Xv * Xu)

/-- With fixed insertions, the Gibbs time kernel converges to the ground-state time kernel. -/
private theorem tendsto_timeKernel_ground_timeWord
    (g : ℝ) (u v : Site L) (s t : ℝ) :
    Tendsto (fun β : ℝ => timeKernel β g u v s t) atTop
      (nhds (groundTimeKernel_timeWord g u v s t)) := by
  simp only [timeKernel, groundTimeKernel_timeWord]
  exact tendsto_gibbsMean (hamiltonian_isHermitian (L := L) g) _

/-- Reflection positivity survives the ground-state limit for fixed nonnegative insertion times. -/
private theorem groundTimeKernel_reflection_posSemidef_timeWord
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (ax : Bool) (n : ZMod L)
    {ι : Type} [Fintype ι] (u : ι → Site L) (s : ι → ℝ)
    (hU : ∀ α, u α ∈ halfTorus ax n)
    (hs : ∀ α, 0 ≤ s α) :
    (Matrix.of fun α γ =>
      groundTimeKernel_timeWord g (u α) (mirror ax n (u γ))
        (s α) (s γ)).PosSemidef := by
  classical
  refine posSemidef_of_tendsto_timeWord
    (f := fun β : ℝ =>
      Matrix.of fun α γ =>
        timeKernel β g (u α) (mirror ax n (u γ)) (s α) (s γ)) ?_ ?_
  · apply tendsto_pi_nhds.mpr
    intro α
    apply tendsto_pi_nhds.mpr
    intro γ
    exact tendsto_timeKernel_ground_timeWord
      g (u α) (mirror ax n (u γ)) (s α) (s γ)
  · let T : ℝ := ∑ α, s α
    have hbound (α : ι) : s α ≤ T := by
      exact Finset.single_le_sum (fun γ _ => hs γ) (Finset.mem_univ α)
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop T]
      with β hβ hT
    apply thermal_timeKernel_reflection_posSemidef_timeWord
      hL h4 hg hg' ax n β hβ u s hU
    intro α
    exact ⟨hs α, (hbound α).trans hT⟩

/-- The commutator with total spin rotates a single local spin component. -/
private theorem totalSpin_spin_commutator_timeWord
    {V : Type*} [Fintype V] [DecidableEq V] (a : Fin 3) (i : V) :
    totalSpin a * spin (a + 1) i - spin (a + 1) i * totalSpin a =
      Complex.I • spin (a + 2) i := by
  classical
  have hne : (a + 1 : Fin 3) ≠ a := by
    fin_cases a <;> decide
  calc
    totalSpin a * spin (a + 1) i - spin (a + 1) i * totalSpin a =
        ∑ j : V,
          (spin a j * spin (a + 1) i - spin (a + 1) i * spin a j) := by
      simp only [totalSpin, Finset.sum_mul, Finset.mul_sum,
        Finset.sum_sub_distrib]
    _ = spin a i * spin (a + 1) i - spin (a + 1) i * spin a i := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        rw [spin_commute hji a (a + 1), sub_self]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    _ = Complex.I • spin (a + 2) i := by
      rw [spin_anticommute (a := a + 1) (b := a) hne i, sub_neg_eq_add]
      simp only [spin_mul_cyclic, ← add_smul]
      congr 1
      ring

/-- Total spin annihilates every column of the singlet ground projection. -/
private theorem totalSpin_mul_groundProj_eq_zero_timeWord
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (a : Fin 3) :
    (totalSpin a : Op (Site L)) * groundProj (hamiltonian L g) = 0 := by
  have hH := hamiltonian_isHermitian (L := L) g
  have hsinglet :=
    (theorem_1_1_unique_ground_state_proof hL h4 hg hg').2.1
  ext i j
  have hcol :
      (fun k => groundProj (hamiltonian L g) k j) ∈
        groundSpace (hamiltonian L g) := by
    change
      hamiltonian L g *ᵥ (fun k => groundProj (hamiltonian L g) k j) =
        (groundEnergy (hamiltonian L g) : ℂ) •
          (fun k => groundProj (hamiltonian L g) k j)
    funext k
    exact congrArg (fun A : Op (Site L) => A k j) (mul_groundProj hH)
  exact congrFun (hsinglet _ hcol a) i

/-- The ground projection also annihilates total spin on its right. -/
private theorem groundProj_mul_totalSpin_eq_zero_timeWord
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (a : Fin 3) :
    groundProj (hamiltonian L g) * (totalSpin a : Op (Site L)) = 0 := by
  have hS : (totalSpin a : Op (Site L))ᴴ = totalSpin a := by
    simp only [totalSpin, Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact spin_isHermitian a i
  have hP :
      (groundProj (hamiltonian L g))ᴴ = groundProj (hamiltonian L g) :=
    groundProj_isHermitian (hamiltonian_isHermitian (L := L) g)
  have hz := congrArg (fun A : Op (Site L) => Aᴴ)
    (totalSpin_mul_groundProj_eq_zero_timeWord hL h4 hg hg' a)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hP, hS] using hz

/-- A local spin has no matrix elements between singlet ground states. -/
private theorem groundProj_spin_groundProj_eq_zero_timeWord
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (a : Fin 3) (i : Site L) :
    groundProj (hamiltonian L g) * spin a i *
      groundProj (hamiltonian L g) = 0 := by
  let P : Op (Site L) := groundProj (hamiltonian L g)
  have hleft (b : Fin 3) : (totalSpin b : Op (Site L)) * P = 0 :=
    totalSpin_mul_groundProj_eq_zero_timeWord hL h4 hg hg' b
  have hright (b : Fin 3) : P * (totalSpin b : Op (Site L)) = 0 :=
    groundProj_mul_totalSpin_eq_zero_timeWord hL h4 hg hg' b
  have hcyclic (b : Fin 3) :
      P * spin (b + 2) i * P = 0 := by
    have hz : P * (Complex.I • spin (b + 2) i) * P = 0 := by
      calc
        P * (Complex.I • spin (b + 2) i) * P =
            (P * totalSpin b) * spin (b + 1) i * P -
              P * spin (b + 1) i * (totalSpin b * P) := by
          rw [← totalSpin_spin_commutator_timeWord b i]
          noncomm_ring
        _ = 0 := by
          rw [hright b, hleft b]
          simp
    have hz' : Complex.I • (P * spin (b + 2) i * P) = 0 := by
      simpa only [mul_smul_comm, smul_mul_assoc] using hz
    exact (smul_eq_zero.mp hz').resolve_left Complex.I_ne_zero
  have hidx : (a + 1 : Fin 3) + 2 = a := by
    fin_cases a <;> decide
  change P * spin a i * P = 0
  simpa only [hidx] using hcyclic (a + 1)

/-- Exchanging the rates does not change the scalar Laplace kernel. -/
private theorem laplaceKernel_comm_timeWord (a b : ℝ) :
    laplaceKernel a b = laplaceKernel b a := by
  funext ω
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [laplaceKernel, ha, hb, add_comm]

/-- The real Laplace matrix is Hermitian for arbitrary real rates. -/
private theorem laplaceMatrix_isHermitian_timeWord
    {κ : Type} [Fintype κ] (rate : κ → ℝ) (r : ℕ)
    (ax : Bool) (p : ZMod L) :
    (laplaceMatrix g rate r ax p).IsHermitian := by
  change (laplaceMatrix g rate r ax p)ᴴ = laplaceMatrix g rate r ax p
  ext u v
  change laplaceMatrix g rate r ax p v u = laplaceMatrix g rate r ax p u v
  simp only [laplaceMatrix,
    laplaceKernel_comm_timeWord (rate v.1) (rate u.1),
    add_comm (v.2 : ℝ) (u.2 : ℝ)]

/-- Away from a zero sum of rates, the Laplace kernel has a single weighted formula. -/
private theorem laplaceKernel_eq_weighted_timeWord
    (a b ω : ℝ) (hab : a + b ≠ 0) :
    laplaceKernel a b ω =
      (a * (ω / (ω + a)) + b * (ω / (ω + b))) / (a + b) := by
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := by
      simpa only [zero_add] using hab
    simp only [laplaceKernel, ite_eq_right hb, zero_mul, zero_add]
    exact (mul_div_cancel_left₀ _ hb).symm
  · by_cases hb : b = 0
    · subst b
      simp only [laplaceKernel, ite_eq_right ha, zero_mul, add_zero]
      exact (mul_div_cancel_left₀ _ ha).symm
    · simp only [laplaceKernel, ite_eq_right ha, ite_eq_right hb]

/-- For equal nonzero rates the weighted Laplace kernel reduces to one resolvent factor. -/
private theorem laplaceKernel_self_timeWord
    (a ω : ℝ) (ha : a ≠ 0) :
    laplaceKernel a a ω = ω / (ω + a) := by
  have haa : a + a ≠ 0 := by
    intro h
    apply ha
    linarith
  rw [laplaceKernel_eq_weighted_timeWord a a ω haa]
  apply (div_eq_iff haa).2
  ring

/-- Adding the same positive vanishing rate also approximates the equal-time index. -/
private theorem tendsto_laplaceKernel_regularization_timeWord
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ω : ℝ} (hω : 0 < ω) :
    Tendsto
      (fun β : ℝ => laplaceKernel (a + β⁻¹) (b + β⁻¹) ω)
      atTop (nhds (laplaceKernel a b ω)) := by
  have hδ : Tendsto (fun β : ℝ => β⁻¹) atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero
  have hc : Tendsto (fun _ : ℝ => ω) atTop (nhds ω) :=
    tendsto_const_nhds
  by_cases hz : a = 0 ∧ b = 0
  · rcases hz with ⟨rfl, rfl⟩
    have heq :
        (fun β : ℝ => laplaceKernel (0 + β⁻¹) (0 + β⁻¹) ω) =ᶠ[atTop]
          (fun β : ℝ => ω / (ω + β⁻¹)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      simpa only [zero_add] using
        laplaceKernel_self_timeWord β⁻¹ ω (ne_of_gt (inv_pos.mpr hβ))
    have hd :
        Tendsto (fun β : ℝ => ω + β⁻¹) atTop (nhds ω) := by
      simpa only [add_zero] using hc.add hδ
    have hlim :
        Tendsto (fun β : ℝ => ω / (ω + β⁻¹)) atTop (nhds (1 : ℝ)) := by
      have hquot := hc.div hd (ne_of_gt hω)
      have hfun :
          ((fun _ : ℝ => ω) / (fun β : ℝ => ω + β⁻¹)) =
            (fun β : ℝ => ω / (ω + β⁻¹)) := by
        funext β
        rfl
      rw [hfun, div_self (ne_of_gt hω)] at hquot
      exact hquot
    rw [show laplaceKernel 0 0 ω = 1 by simp [laplaceKernel]]
    exact (tendsto_congr' heq).mpr hlim
  · have hab : 0 < a + b := by
      by_contra h
      have hab' : a + b ≤ 0 := le_of_not_gt h
      apply hz
      constructor <;> linarith
    have hca : Tendsto (fun _ : ℝ => a) atTop (nhds a) :=
      tendsto_const_nhds
    have hcb : Tendsto (fun _ : ℝ => b) atTop (nhds b) :=
      tendsto_const_nhds
    have hla :
        Tendsto (fun β : ℝ => a + β⁻¹) atTop (nhds a) := by
      simpa only [add_zero] using hca.add hδ
    have hlb :
        Tendsto (fun β : ℝ => b + β⁻¹) atTop (nhds b) := by
      simpa only [add_zero] using hcb.add hδ
    have hωa : ω + a ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg hω ha)
    have hωb : ω + b ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg hω hb)
    have hfa := hc.div (hc.add hla) hωa
    have hfb := hc.div (hc.add hlb) hωb
    have hlim :=
      ((hla.mul hfa).add (hlb.mul hfb)).div
        (hla.add hlb) (ne_of_gt hab)
    have heq :
        (fun β : ℝ => laplaceKernel (a + β⁻¹) (b + β⁻¹) ω) =ᶠ[atTop]
          (fun β : ℝ =>
            ((a + β⁻¹) * (ω / (ω + (a + β⁻¹))) +
              (b + β⁻¹) * (ω / (ω + (b + β⁻¹)))) /
                ((a + β⁻¹) + (b + β⁻¹))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      have hε : 0 < β⁻¹ := inv_pos.mpr hβ
      exact laplaceKernel_eq_weighted_timeWord _ _ _
        (ne_of_gt
          (add_pos
            (add_pos_of_nonneg_of_pos ha hε)
            (add_pos_of_nonneg_of_pos hb hε)))
    rw [laplaceKernel_eq_weighted_timeWord a b ω (ne_of_gt hab)]
    exact (tendsto_congr' heq).mpr hlim

/-- Pointwise limits on the positive energies pass to the spectral integrals. -/
private theorem tendsto_spectralIntegral_timeWord
    {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (A : Matrix m m ℂ)
    {τ : Type*} {l : Filter τ} {F : τ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ ω, 0 < ω → Tendsto (fun s => F s ω) l (nhds (f ω))) :
    Tendsto (fun s => spectralIntegral H A (F s)) l (nhds (spectralIntegral H A f)) := by
  simp only [spectralIntegral_eq_sum hH]
  refine tendsto_const_nhds.mul
    (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => ?_)
  by_cases h :
      hH.eigenvalues j = groundEnergy H ∧ hH.eigenvalues k ≠ groundEnergy H
  · simp only [ite_eq_left h]
    exact tendsto_const_nhds.mul (hF _ (sub_pos.mpr
      (lt_of_le_of_ne (groundEnergy_le_eigenvalue hH k) h.2.symm)))
  · simp only [ite_eq_right h]
    exact tendsto_const_nhds

/-- A finite spectral measure preserves the rate-regularization limit. -/
private theorem tendsto_spectralIntegral_laplace_regularization_timeWord
    {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (A : Matrix m m ℂ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto
      (fun β : ℝ =>
        spectralIntegral H A (laplaceKernel (a + β⁻¹) (b + β⁻¹)))
      atTop (nhds (spectralIntegral H A (laplaceKernel a b))) := by
  exact tendsto_spectralIntegral_timeWord hH A fun _ hω =>
    tendsto_laplaceKernel_regularization_timeWord a b ha hb hω

/-- Entrywise limits of real positive semidefinite matrices are positive semidefinite. -/
private theorem real_posSemidef_of_tendsto_timeWord
    {ι : Type} [Fintype ι]
    {f : ℝ → Matrix ι ι ℝ} {M : Matrix ι ι ℝ}
    (hf : Tendsto f atTop (nhds M))
    (hpos : ∀ᶠ β in atTop, (f β).PosSemidef) :
    M.PosSemidef := by
  classical
  have hentry (i j : ι) :
      Tendsto (fun β : ℝ => f β i j) atTop (nhds (M i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf i) j
  constructor
  · change Mᴴ = M
    ext i j
    change star (M j i) = M i j
    have heq :
        (fun β : ℝ => star (f β j i)) =ᶠ[atTop]
          (fun β : ℝ => f β i j) := by
      filter_upwards [hpos] with β hβ
      exact congrArg (fun A : Matrix ι ι ℝ => A i j) hβ.1
    exact tendsto_nhds_unique ((hentry j i).star)
      ((tendsto_congr' heq).mpr (hentry i j))
  · intro x
    have hcont :
        Continuous (fun A : Matrix ι ι ℝ =>
          x.sum fun i xi => x.sum fun j xj => star xi * A i j * xj) := by
      simp only [Finsupp.sum]
      fun_prop
    exact ge_of_tendsto ((hcont.tendsto M).comp hf)
      (hpos.mono fun β hβ => hβ.2 x)

/-- Every Laplace matrix is the limit of matrices with all rates strictly positive. -/
private theorem tendsto_laplaceMatrix_regularization_timeWord
    {κ : Type} [Fintype κ] (rate : κ → ℝ) (r : ℕ)
    (ax : Bool) (p : ZMod L) (hrate : ∀ a, 0 ≤ rate a) :
    Tendsto
      (fun β : ℝ =>
        laplaceMatrix g (fun a => rate a + β⁻¹) r ax p)
      atTop (nhds (laplaceMatrix g rate r ax p)) := by
  apply tendsto_pi_nhds.mpr
  intro u
  apply tendsto_pi_nhds.mpr
  intro v
  simp only [laplaceMatrix]
  apply Tendsto.mul tendsto_const_nhds
  apply tendsto_finsetSum
  intro q hq
  apply Tendsto.mul tendsto_const_nhds
  exact tendsto_spectralIntegral_laplace_regularization_timeWord
    (hamiltonian_isHermitian (L := L) g)
    (fourierMode (if ax then (p, q) else (q, p)))
    (rate u.1) (rate v.1) (hrate u.1) (hrate v.1)

/-! ### Grid measures and their limits -/

/-- Splitting off the first row and the first column of the geometric double sum on a time grid. -/
private theorem geomGrid_succ_timeWord (x y z : ℝ) (N : ℕ) :
    ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1), x ^ k * y ^ l * z ^ ((k - l) + (l - k)) =
      x * y * ∑ k ∈ range N, ∑ l ∈ range N, x ^ k * y ^ l * z ^ ((k - l) + (l - k)) +
        ∑ k ∈ range (N + 1), (x * z) ^ k + ∑ l ∈ range (N + 1), (y * z) ^ l - 1 := by
  have hinner (k : ℕ) :
      ∑ l ∈ range (N + 1), x ^ (k + 1) * y ^ l * z ^ ((k + 1 - l) + (l - (k + 1))) =
        x * y * (∑ l ∈ range N, x ^ k * y ^ l * z ^ ((k - l) + (l - k))) + (x * z) ^ (k + 1) := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Nat.add_sub_add_right, Nat.add_sub_add_right]
      ring
    · simp only [pow_zero, Nat.sub_zero, Nat.zero_sub, add_zero, mul_one, mul_pow]
  have hfirst :
      ∑ l ∈ range (N + 1), x ^ 0 * y ^ l * z ^ ((0 - l) + (l - 0)) =
        ∑ l ∈ range (N + 1), (y * z) ^ l := by
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [pow_zero, Nat.sub_zero, Nat.zero_sub, zero_add, one_mul, mul_pow]
  rw [Finset.sum_range_succ', hfirst]
  simp only [hinner]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_succ' (fun k => (x * z) ^ k)]
  ring

/-- The geometric double sum on an infinite time grid. -/
private theorem tendsto_geomGrid_timeWord {x y z : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (hy : 0 ≤ y) (hy1 : y < 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Tendsto
      (fun N : ℕ =>
        ∑ k ∈ range N, ∑ l ∈ range N, x ^ k * y ^ l * z ^ ((k - l) + (l - k)))
      atTop (nhds (((1 - x * z)⁻¹ + (1 - y * z)⁻¹ - 1) / (1 - x * y))) := by
  set S : ℕ → ℝ := fun N =>
    ∑ k ∈ range N, ∑ l ∈ range N, x ^ k * y ^ l * z ^ ((k - l) + (l - k)) with hS
  have hmono : Monotone S := by
    intro M N hMN
    simp only [hS, ← Finset.sum_product']
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.product_subset_product
        (Finset.range_subset_range.mpr hMN) (Finset.range_subset_range.mpr hMN)
    · intro p _ _
      positivity
  have hbdd : BddAbove (Set.range S) := by
    refine ⟨(1 - x)⁻¹ * (1 - y)⁻¹, ?_⟩
    rintro _ ⟨N, rfl⟩
    have hgeom {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
        ∑ k ∈ range N, t ^ k ≤ (1 - t)⁻¹ := by
      rw [← tsum_geometric_of_lt_one ht ht1]
      exact (summable_geometric_of_lt_one ht ht1).sum_le_tsum _ fun k _ => pow_nonneg ht k
    calc
      S N ≤ ∑ k ∈ range N, ∑ l ∈ range N, x ^ k * y ^ l := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hz hz1)
      _ = (∑ k ∈ range N, x ^ k) * ∑ l ∈ range N, y ^ l := by
        rw [Finset.sum_mul_sum]
      _ ≤ (1 - x)⁻¹ * (1 - y)⁻¹ := by
        apply mul_le_mul (hgeom hx hx1) (hgeom hy hy1)
        · exact Finset.sum_nonneg fun l _ => pow_nonneg hy l
        · exact inv_nonneg.mpr (by linarith)
  have hlim : Tendsto S atTop (nhds (⨆ N, S N)) := tendsto_atTop_ciSup hmono hbdd
  have hxz : x * z < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hx hz1) hx1
  have hyz : y * z < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hy hz1) hy1
  have hxy : x * y < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hx hy1.le) hx1
  have hg1 : Tendsto (fun N : ℕ => ∑ k ∈ range (N + 1), (x * z) ^ k) atTop (nhds (1 - x * z)⁻¹) :=
    ((hasSum_geometric_of_lt_one (mul_nonneg hx hz) hxz).tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)
  have hg2 : Tendsto (fun N : ℕ => ∑ k ∈ range (N + 1), (y * z) ^ k) atTop (nhds (1 - y * z)⁻¹) :=
    ((hasSum_geometric_of_lt_one (mul_nonneg hy hz) hyz).tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)
  have hstep : Tendsto (fun N : ℕ => S (N + 1)) atTop
      (nhds (x * y * (⨆ N, S N) + (1 - x * z)⁻¹ + (1 - y * z)⁻¹ - 1)) := by
    have hrec (N : ℕ) : S (N + 1) =
        x * y * S N + ∑ k ∈ range (N + 1), (x * z) ^ k + ∑ l ∈ range (N + 1), (y * z) ^ l - 1 :=
      geomGrid_succ_timeWord x y z N
    simp only [hrec]
    exact (((hlim.const_mul (x * y)).add hg1).add hg2).sub_const 1
  have heq := tendsto_nhds_unique (hlim.comp (tendsto_add_atTop_nat 1)) hstep
  have hval : (⨆ N, S N) = ((1 - x * z)⁻¹ + (1 - y * z)⁻¹ - 1) / (1 - x * y) := by
    rw [eq_div_iff (by linarith)]
    linarith
  rw [← hval]
  exact hlim

/-- The weights of the measure `δ_0 - a e^{-at} dt` on a time grid, with `x = e^{-ah}` for the step `h`. -/
private noncomputable def gridWeight_timeWord (x : ℝ) (k : ℕ) : ℝ :=
  (if k = 0 then 1 else 0) - (1 - x) * x ^ k

/-- Two grid measures tested on the kernel `z^|k-l|`. -/
private theorem gridWeight_sum_timeWord (x y z : ℝ) (N : ℕ) :
    ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
        gridWeight_timeWord x k * gridWeight_timeWord y l * z ^ ((k - l) + (l - k)) =
      1 - (1 - x) * ∑ k ∈ range (N + 1), (x * z) ^ k -
        (1 - y) * ∑ l ∈ range (N + 1), (y * z) ^ l +
          (1 - x) * (1 - y) *
            ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
              x ^ k * y ^ l * z ^ ((k - l) + (l - k)) := by
  have hterm (k l : ℕ) :
      gridWeight_timeWord x k * gridWeight_timeWord y l * z ^ ((k - l) + (l - k)) =
        (if k = 0 then (if l = 0 then 1 else 0) else 0) -
          (if l = 0 then (1 - x) * (x * z) ^ k else 0) -
            (if k = 0 then (1 - y) * (y * z) ^ l else 0) +
              (1 - x) * (1 - y) * (x ^ k * y ^ l * z ^ ((k - l) + (l - k))) := by
    unfold gridWeight_timeWord
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp; ring
      · simp only [ite_true, hl.ne', ite_false, pow_zero, Nat.zero_sub, Nat.sub_zero, zero_add, mul_pow]
        ring
    · rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp only [ite_true, hk.ne', ite_false, pow_zero, Nat.zero_sub, Nat.sub_zero, add_zero, mul_pow]
        ring
      · simp only [hk.ne', hl.ne', ite_false]
        ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
      (if k = 0 then (if l = 0 then (1 : ℝ) else 0) else 0) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  have h2 : ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
      (if l = 0 then (1 - x) * (x * z) ^ k else 0) =
        (1 - x) * ∑ k ∈ range (N + 1), (x * z) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  have h3 : ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
      (if k = 0 then (1 - y) * (y * z) ^ l else 0) =
        (1 - y) * ∑ l ∈ range (N + 1), (y * z) ^ l := by
    rw [Finset.sum_eq_single 0]
    · simp [Finset.mul_sum]
    · intro k _ hk
      simp [hk]
    · simp
  rw [h1, h2, h3]

/-- The value of two grid measures of infinite length on the kernel `z^|k-l|`. -/
private noncomputable def gridKernel_timeWord (x y z : ℝ) : ℝ :=
  1 - (1 - x) * (1 - x * z)⁻¹ - (1 - y) * (1 - y * z)⁻¹ +
    (1 - x) * (1 - y) * (((1 - x * z)⁻¹ + (1 - y * z)⁻¹ - 1) / (1 - x * y))

private theorem tendsto_gridWeight_sum_timeWord {x y z : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (hy : 0 ≤ y) (hy1 : y < 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Tendsto
      (fun N : ℕ =>
        ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
          gridWeight_timeWord x k * gridWeight_timeWord y l * z ^ ((k - l) + (l - k)))
      atTop (nhds (gridKernel_timeWord x y z)) := by
  have hxz : x * z < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hx hz1) hx1
  have hyz : y * z < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hy hz1) hy1
  have hg1 : Tendsto (fun N : ℕ => ∑ k ∈ range (N + 1), (x * z) ^ k) atTop (nhds (1 - x * z)⁻¹) :=
    ((hasSum_geometric_of_lt_one (mul_nonneg hx hz) hxz).tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)
  have hg2 : Tendsto (fun N : ℕ => ∑ k ∈ range (N + 1), (y * z) ^ k) atTop (nhds (1 - y * z)⁻¹) :=
    ((hasSum_geometric_of_lt_one (mul_nonneg hy hz) hyz).tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)
  have hg3 := (tendsto_geomGrid_timeWord hx hx1 hy hy1 hz hz1).comp (tendsto_add_atTop_nat 1)
  simp only [gridWeight_sum_timeWord]
  exact (((tendsto_const_nhds).sub (hg1.const_mul (1 - x))).sub (hg2.const_mul (1 - y))).add
    (hg3.const_mul ((1 - x) * (1 - y)))

private theorem tendsto_exp_ratio_timeWord (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun h : ℝ => (1 - Real.exp (-a * h)) * (1 - Real.exp (-c * h))⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (a / c)) := by
  have hslope (b : ℝ) :
      Tendsto (fun h : ℝ => h⁻¹ * (1 - Real.exp (-b * h))) (nhdsWithin 0 (Set.Ioi 0)) (nhds b) := by
    have hd : HasDerivAt (fun h : ℝ => 1 - Real.exp (-b * h)) b 0 := by
      have h1 : HasDerivAt (fun h : ℝ => -b * h) (-b) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-b)
      have h2 := (h1.exp).const_sub 1
      simpa using h2
    have h3 := hd.tendsto_slope_zero_right
    simpa using h3
  have hq := (hslope a).mul ((hslope c).inv₀ hc.ne')
  rw [div_eq_mul_inv]
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := ne_of_gt hh
  rw [mul_inv, inv_inv]
  field_simp

/-- For a vanishing step the grid measures give the kernel (3.3). -/
private theorem tendsto_gridKernel_timeWord {a b ω : ℝ} (ha : 0 < a) (hb : 0 < b) (hω : 0 < ω) :
    Tendsto
      (fun h : ℝ => gridKernel_timeWord (Real.exp (-a * h)) (Real.exp (-b * h)) (Real.exp (-ω * h)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((a * (ω / (ω + a)) + b * (ω / (ω + b))) / (a + b))) := by
  have haω : 0 < a + ω := by linarith
  have hbω : 0 < b + ω := by linarith
  have hab : 0 < a + b := by linarith
  have h1 := tendsto_exp_ratio_timeWord a haω
  have h2 := tendsto_exp_ratio_timeWord b hbω
  have h3 := tendsto_exp_ratio_timeWord a hab
  have h4 := tendsto_exp_ratio_timeWord b hab
  have h5 : Tendsto (fun h : ℝ => 1 - Real.exp (-a * h)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun h : ℝ => 1 - Real.exp (-a * h)) := by fun_prop
    have := hcont.tendsto 0
    simp only [mul_zero, Real.exp_zero, sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim := ((((tendsto_const_nhds (x := (1 : ℝ))).sub h1).sub h2).add
    ((h1.mul h4).add (h2.mul h3))).sub (h5.mul h4)
  have hval : 1 - a / (a + ω) - b / (b + ω) +
      (a / (a + ω) * (b / (a + b)) + b / (b + ω) * (a / (a + b))) - 0 * (b / (a + b)) =
        (a * (ω / (ω + a)) + b * (ω / (ω + b))) / (a + b) := by
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr fun h => ?_
  have e1 : Real.exp (-(a + ω) * h) = Real.exp (-a * h) * Real.exp (-ω * h) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-(b + ω) * h) = Real.exp (-b * h) * Real.exp (-ω * h) := by
    rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp (-(a + b) * h) = Real.exp (-a * h) * Real.exp (-b * h) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, e2, e3, gridKernel_timeWord, div_eq_mul_inv]
  ring

/-! ### Functions of the Hamiltonian -/

section Calculus
variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

open scoped Matrix.Norms.L2Operator in
/-- The matrix exponential of a real multiple is a function of the Hermitian matrix. -/
private theorem exp_smul_eq_cfc_timeWord (hH : H.IsHermitian) (c : ℝ) :
    NormedSpace.exp ((c : ℂ) • H) = cfc (fun E : ℝ => Real.exp (c * E)) H := by
  have hsa : IsSelfAdjoint H := hH
  have h1 : (c : ℂ) • H = cfc (fun E : ℝ => c * E) H := by
    rw [cfc_const_mul_id (R := ℝ) c H hsa]
    ext i j
    simp
  have hsa' : IsSelfAdjoint ((c : ℂ) • H) := by
    rw [h1]
    exact cfc_predicate _ _
  rw [← CFC.real_exp_eq_normedSpace_exp hsa', h1,
    ← cfc_comp' Real.exp (fun E : ℝ => c * E) H]

private theorem continuousOn_spectrum_timeWord (H : Matrix n n ℂ) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ H) :=
  (Matrix.finite_real_spectrum (A := H)).continuousOn f

/-- A constant factor of a function of a matrix, with complex scalars. -/
private theorem cfc_const_mul_complex_timeWord (H : Matrix n n ℂ) (c : ℝ) (f : ℝ → ℝ) :
    cfc (fun E : ℝ => c * f E) H = (c : ℂ) • cfc f H := by
  rw [cfc_const_mul c f H (continuousOn_spectrum_timeWord H f)]
  ext i j
  simp

private theorem groundProj_mul_exp_timeWord (hH : H.IsHermitian) (c : ℝ) :
    groundProj H * NormedSpace.exp ((c : ℂ) • H) =
      (Real.exp (c * groundEnergy H) : ℂ) • groundProj H := by
  rw [exp_smul_eq_cfc_timeWord hH, groundProj, ← cfc_const_mul_complex_timeWord,
    ← cfc_mul _ _ H (continuousOn_spectrum_timeWord H _) (continuousOn_spectrum_timeWord H _)]
  congr 1
  funext E
  split_ifs with h
  · rw [h]; ring
  · ring

private theorem exp_mul_groundProj_timeWord (hH : H.IsHermitian) (c : ℝ) :
    NormedSpace.exp ((c : ℂ) • H) * groundProj H =
      (Real.exp (c * groundEnergy H) : ℂ) • groundProj H := by
  rw [exp_smul_eq_cfc_timeWord hH, groundProj, ← cfc_const_mul_complex_timeWord,
    ← cfc_mul _ _ H (continuousOn_spectrum_timeWord H _) (continuousOn_spectrum_timeWord H _)]
  congr 1
  funext E
  split_ifs with h
  · rw [h]
  · ring

/-- The exponential splits into its part above the ground energy and the ground projection. -/
private theorem exp_eq_excited_add_groundProj_timeWord (hH : H.IsHermitian) (c : ℝ) :
    NormedSpace.exp ((c : ℂ) • H) =
      (Real.exp (c * groundEnergy H) : ℂ) •
        (cfc (fun E : ℝ => if E = groundEnergy H then 0 else Real.exp (c * (E - groundEnergy H))) H +
          groundProj H) := by
  have hadd := cfc_add H
    (fun E : ℝ => if E = groundEnergy H then 0 else Real.exp (c * (E - groundEnergy H)))
    (fun E : ℝ => if E = groundEnergy H then (1 : ℝ) else 0)
    (continuousOn_spectrum_timeWord H _) (continuousOn_spectrum_timeWord H _)
  rw [exp_smul_eq_cfc_timeWord hH, groundProj]
  refine Eq.trans ?_ (congrArg (fun Y : Matrix n n ℂ =>
    (Real.exp (c * groundEnergy H) : ℂ) • Y) hadd)
  rw [← cfc_const_mul_complex_timeWord]
  congr 1
  funext E
  split_ifs with h
  · rw [h]; ring
  · rw [add_zero, ← Real.exp_add]
    congr 1
    ring

/-- A product of two evolved operators in the ground state is a correlation of the excitation energy, if the second
operator has no matrix elements between ground states. -/
private theorem groundMean_evolved_pair_timeWord [Nonempty n] (hH : H.IsHermitian) (A B : Matrix n n ℂ)
    (hB : groundProj H * B * groundProj H = 0) (s t : ℝ) :
    groundMean H
        ((NormedSpace.exp ((s : ℂ) • H) * A * NormedSpace.exp (-(s : ℂ) • H)) *
          (NormedSpace.exp ((t : ℂ) • H) * B * NormedSpace.exp (-(t : ℂ) • H))) =
      groundMean H
        (A * cfc (fun E : ℝ => if E = groundEnergy H then 0 else
          Real.exp (-(s - t) * (E - groundEnergy H))) H * B) := by
  set P := groundProj H with hP
  set X := cfc (fun E : ℝ => if E = groundEnergy H then 0 else
    Real.exp (-(s - t) * (E - groundEnergy H))) H with hX
  have hmid : NormedSpace.exp (-(s : ℂ) • H) * NormedSpace.exp ((t : ℂ) • H) =
      (Real.exp (-(s - t) * groundEnergy H) : ℂ) • (X + P) := by
    rw [hX, hP, ← exp_eq_excited_add_groundProj_timeWord hH,
      ← Matrix.exp_add_of_commute _ _
        (((Commute.refl H).smul_left (-(s : ℂ))).smul_right (t : ℂ)), ← add_smul]
    congr 2
    push_cast
    ring
  have hleft : NormedSpace.exp (-(t : ℂ) • H) * P * NormedSpace.exp ((s : ℂ) • H) =
      (Real.exp ((s - t) * groundEnergy H) : ℂ) • P := by
    have h1 := exp_mul_groundProj_timeWord hH (-t)
    rw [Complex.ofReal_neg] at h1
    rw [hP, h1, Matrix.smul_mul, groundProj_mul_exp_timeWord hH, smul_smul,
      ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  have hzero : (P * A * P * B).trace = 0 := by
    have hPP : P * P = P := groundProj_mul_self hH
    calc
      (P * A * P * B).trace = (P * (A * P * B)).trace := by simp only [Matrix.mul_assoc]
      _ = (A * P * B * (P * P)).trace := by rw [Matrix.trace_mul_comm, hPP]
      _ = (P * (A * (P * B * P))).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hB]; simp
  have htrace :
      (P * ((NormedSpace.exp ((s : ℂ) • H) * A * NormedSpace.exp (-(s : ℂ) • H)) *
          (NormedSpace.exp ((t : ℂ) • H) * B * NormedSpace.exp (-(t : ℂ) • H)))).trace =
        (P * (A * X * B)).trace := by
    calc
      _ = ((NormedSpace.exp (-(t : ℂ) • H) * P * NormedSpace.exp ((s : ℂ) • H)) * A *
            (NormedSpace.exp (-(s : ℂ) • H) * NormedSpace.exp ((t : ℂ) • H)) * B).trace := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      _ = (P * A * (X + P) * B).trace := by
        rw [hleft, hmid]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
        rw [show -(s - t) * groundEnergy H + (s - t) * groundEnergy H = 0 by ring]
        simp
      _ = (P * (A * X * B)).trace + (P * A * P * B).trace := by
        rw [← Matrix.trace_add]
        congr 1
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = _ := by rw [hzero, add_zero]
  simp only [groundMean]
  rw [htrace]

end Calculus

/-- Finite sums of functions of the excitation energy. -/
private theorem spectralIntegral_sum_timeWord
    {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (A : Matrix m m ℂ)
    {ι : Type*} (S : Finset ι) (c : ι → ℝ) (f : ι → ℝ → ℝ) :
    ∑ i ∈ S, c i * spectralIntegral H A (f i) =
      spectralIntegral H A (fun ω => ∑ i ∈ S, c i * f i ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have h := spectralIntegral_const_mul hH A 0 (fun _ => 0)
      simpa using h.symm
  | insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      rw [spectralIntegral_add hH A (fun ω => c a * f a ω) (fun ω => ∑ i ∈ S, c i * f i ω),
        spectralIntegral_const_mul hH, ih]

open Moments

/-! ### The transverse Fourier transform -/

omit [NeZero L] in
private theorem stag_swap_timeWord (d : Site L) : stag (d.2, d.1) = stag d := by
  simp only [stag, add_comm]

/-- The spectral measures are symmetric under the exchange of the two momenta. -/
private theorem spectralIntegral_swap_timeWord (hL : Even L) (g : ℝ) (f : ℝ → ℝ) (q : Site L) :
    spectralIntegral (hamiltonian L g) (fourierMode (q.2, q.1)) f =
      spectralIntegral (hamiltonian L g) (fourierMode q) f := by
  apply Complex.ofReal_injective
  rw [spectralIntegral_eq_site_sum hL, spectralIntegral_eq_site_sum hL]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun d => ?_
  rw [← siteCorr_swap g f d]
  simp only [Equiv.prodComm_apply, Prod.swap, planeWave_eq_stdAddChar, stag_swap_timeWord]
  ring

/-- The Laplace matrices of the two directions agree. -/
private theorem laplaceMatrix_true_timeWord (hL : Even L)
    {κ : Type} (rate : κ → ℝ) (r : ℕ) (p : ZMod L) :
    laplaceMatrix g rate r true p = laplaceMatrix g rate r false p := by
  ext u v
  simp only [laplaceMatrix, ite_true, Bool.false_eq_true, ite_false]
  refine congrArg (fun z : ℝ => (1 / L : ℝ) * z) (Finset.sum_congr rfl fun q _ => ?_)
  exact congrArg _ (spectralIntegral_swap_timeWord hL g _ (q, p))

/-- The correlation between two columns at the distance `m`, at the transverse momentum number `p`. -/
private noncomputable def columnCorr_timeWord (g : ℝ) (p : ZMod L) (m : ℕ) (f : ℝ → ℝ) : ℂ :=
  ∑ y : ZMod L, (ZMod.stdAddChar (p * y) : ℂ) *
    (stag ((m : ZMod L), y) * siteCorr g f ((m : ZMod L), y))

/-- Fourier inversion in the longitudinal coordinate. -/
private theorem cos_sum_spectralIntegral_timeWord (hL : Even L) (g : ℝ) (p : ZMod L) (m : ℕ)
    (f : ℝ → ℝ) :
    (1 / L : ℝ) * ∑ q : ZMod L, Real.cos ((m : ℝ) * (2 * Real.pi * q.valMinAbs / L)) *
        spectralIntegral (hamiltonian L g) (fourierMode (q, p)) f =
      (columnCorr_timeWord g p m f).re := by
  have hcos (q : ZMod L) (s : ℝ) :
      Real.cos ((m : ℝ) * (2 * Real.pi * q.valMinAbs / L)) * s =
        ((ZMod.stdAddChar (q * (-(m : ZMod L))) : ℂ) * (s : ℂ)).re := by
    have h1 : q * (-(m : ZMod L)) = ((q.valMinAbs * (-(m : ℤ)) : ℤ) : ZMod L) := by simp
    rw [h1, ZMod.stdAddChar_coe, Complex.re_mul_ofReal]
    congr 1
    have h2 : (2 * Real.pi * Complex.I * ((q.valMinAbs * (-(m : ℤ)) : ℤ) : ℂ) / (L : ℂ)) =
        ((-((m : ℝ) * (2 * Real.pi * q.valMinAbs / L)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h2, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have horth (t : ZMod L) :
      ∑ q : ZMod L, (ZMod.stdAddChar (q * t) : ℂ) = if t = 0 then (L : ℂ) else 0 := by
    rw [AddChar.sum_mulShift (R := ZMod L) (R' := ℂ) t (ZMod.isPrimitive_stdAddChar L)]
    simp [ZMod.card]
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hsum :
      (1 / L : ℂ) * ∑ q : ZMod L, (ZMod.stdAddChar (q * (-(m : ZMod L))) : ℂ) *
          ((spectralIntegral (hamiltonian L g) (fourierMode (q, p)) f : ℝ) : ℂ) =
        columnCorr_timeWord g p m f := by
    have h1 (q : ZMod L) :
        (ZMod.stdAddChar (q * (-(m : ZMod L))) : ℂ) *
            ((spectralIntegral (hamiltonian L g) (fourierMode (q, p)) f : ℝ) : ℂ) =
          ∑ d : Site L, (ZMod.stdAddChar (q * (d.1 - (m : ZMod L))) : ℂ) *
            ((ZMod.stdAddChar (p * d.2) : ℂ) * (stag d * siteCorr g f d)) := by
      rw [spectralIntegral_eq_site_sum hL, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [planeWave_eq_stdAddChar,
        show q * (d.1 - (m : ZMod L)) = q * (-(m : ZMod L)) + q * d.1 by ring,
        AddChar.map_add_eq_mul]
      ring
    simp only [h1]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, horth]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single ((m : ZMod L))]
    · simp only [sub_self, ite_true, ← Finset.mul_sum]
      rw [← mul_assoc, one_div, inv_mul_cancel₀ hL0, one_mul]
      rfl
    · intro c _ hc
      simp [sub_eq_zero, hc]
    · simp
  rw [← hsum]
  simp only [hcos]
  rw [← Complex.re_sum, show (1 / L : ℂ) = ((1 / L : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]

/-! ### The ground state time kernel as a correlation of two sites -/

/-- Two evolved spins in the ground state: the correlation depends on the difference of the times and of the sites. -/
private theorem groundMean_evolved_spins_timeWord
    (hspin : ∀ i : Site L, groundProj (hamiltonian L g) * spin 2 i * groundProj (hamiltonian L g) = 0)
    (u v : Site L) (cu cv : ℂ) (s t : ℝ) :
    groundMean (hamiltonian L g)
        (evolve (hamiltonian L g) s (cu • spin 2 u) * evolve (hamiltonian L g) t (cv • spin 2 v)) =
      cu * cv * siteCorr g (fun ω => Real.exp (-(s - t) * ω)) (v - u) := by
  have hB : groundProj (hamiltonian L g) * (cv • spin 2 v) * groundProj (hamiltonian L g) = 0 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hspin, smul_zero]
  have h := groundMean_evolved_pair_timeWord (hamiltonian_isHermitian (L := L) g)
    (cu • spin 2 u) (cv • spin 2 v) hB s t
  rw [← siteCorr_sub, ← groundMean_smul]
  refine h.trans (congrArg _ ?_)
  simp only [excitation, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm cv cu]

/-- The time ordered kernel of the ground state is a correlation at the distance of the times. -/
private theorem groundTimeKernel_eq_siteCorr_timeWord (hL : Even L)
    (hspin : ∀ i : Site L, groundProj (hamiltonian L g) * spin 2 i * groundProj (hamiltonian L g) = 0)
    (u v : Site L) (s t : ℝ) :
    groundTimeKernel_timeWord g u v s t =
      (stag (u - v) : ℂ) * siteCorr g (fun ω => Real.exp (-|s - t| * ω)) (u - v) := by
  have hstag : (stag (u - v) : ℂ) = stag u * stag v := by
    rw [sub_eq_add_neg, stag_add hL, stag_neg hL, Complex.ofReal_mul]
  rw [hstag]
  simp only [groundTimeKernel_timeWord]
  by_cases h : t ≤ s
  · rw [ite_eq_left h, groundMean_evolved_spins_timeWord hspin, abs_of_nonneg (sub_nonneg.mpr h),
      ← siteCorr_neg g _ (u - v), neg_sub u v]
  · have h' : s - t ≤ 0 := by linarith
    rw [ite_eq_right h, groundMean_evolved_spins_timeWord hspin, abs_of_nonpos h',
      mul_comm (stag v : ℂ), show -(t - s) = -(-(s - t)) by ring]

/-! ### Tests on a finite time grid -/

/-- Testing the time kernel on columns, grid times and a transverse plane wave. -/
private theorem columnCorr_grid_nonneg_timeWord
    (hL : Even L)
    (hspin : ∀ i : Site L, groundProj (hamiltonian L g) * spin 2 i * groundProj (hamiltonian L g) = 0)
    (hkernel :
      ∀ (ax : Bool) (n : ZMod L) {ι : Type} [Fintype ι]
        (u : ι → Site L) (s : ι → ℝ),
        (∀ α, u α ∈ halfTorus ax n) →
        (∀ α, 0 ≤ s α) →
        (Matrix.of fun α γ =>
          groundTimeKernel_timeWord g (u α) (mirror ax n (u γ))
            (s α) (s γ)).PosSemidef)
    {η : Type} [Fintype η] (col : η → ℕ) (hcol : ∀ a, col a < L / 2)
    (time : η → ℝ) (htime : ∀ a, 0 ≤ time a) (W : η → ℝ) (p : ZMod L) :
    0 ≤ ∑ a, ∑ b, W a * W b *
      (columnCorr_timeWord g p (col a + col b + 1)
        (fun ω => Real.exp (-|time a - time b| * ω))).re := by
  classical
  let site : η × ZMod L → Site L := fun α => (((col α.1 + 1 : ℕ) : ZMod L), α.2)
  have hsite (α : η × ZMod L) : site α ∈ halfTorus false (0 : ZMod L) := by
    change (((col α.1 + 1 : ℕ) : ZMod L) - (0 + 1)).val < L / 2
    have h1 : ((col α.1 + 1 : ℕ) : ZMod L) - (0 + 1) = (col α.1 : ZMod L) := by
      push_cast
      ring
    rw [h1, ZMod.val_natCast_of_lt (lt_of_lt_of_le (hcol α.1) (Nat.div_le_self L 2))]
    exact hcol α.1
  have hpos := hkernel false 0 site (fun α => time α.1) hsite (fun α => htime α.1)
  let test : η × ZMod L → ℂ := fun α => (W α.1 : ℂ) * ZMod.stdAddChar (-(p * α.2))
  have hq := hpos.dotProduct_mulVec_nonneg test
  have hentry (α γ : η × ZMod L) :
      star (test α) * (groundTimeKernel_timeWord g (site α) (mirror false 0 (site γ))
          (time α.1) (time γ.1) * test γ) =
        ((W α.1 * W γ.1 : ℝ) : ℂ) *
          ((ZMod.stdAddChar (p * (α.2 - γ.2)) : ℂ) *
            (stag (((col α.1 + col γ.1 + 1 : ℕ) : ZMod L), α.2 - γ.2) *
              siteCorr g (fun ω => Real.exp (-|time α.1 - time γ.1| * ω))
                (((col α.1 + col γ.1 + 1 : ℕ) : ZMod L), α.2 - γ.2))) := by
    have hdiff : site α - mirror false 0 (site γ) =
        (((col α.1 + col γ.1 + 1 : ℕ) : ZMod L), α.2 - γ.2) := by
      simp only [site, mirror, Bool.false_eq_true, ite_false]
      refine Prod.ext ?_ rfl
      simp only [Prod.fst_sub]
      push_cast
      ring
    rw [groundTimeKernel_eq_siteCorr_timeWord hL hspin, hdiff]
    simp only [test, star_mul', star_stdAddChar, neg_neg, Complex.star_def, Complex.conj_ofReal]
    rw [show p * (α.2 - γ.2) = p * α.2 + -(p * γ.2) by ring, AddChar.map_add_eq_mul]
    push_cast
    ring
  have hrow (a b : η) :
      ∑ y : ZMod L, ∑ y' : ZMod L,
          ((ZMod.stdAddChar (p * (y - y')) : ℂ) *
            (stag (((col a + col b + 1 : ℕ) : ZMod L), y - y') *
              siteCorr g (fun ω => Real.exp (-|time a - time b| * ω))
                (((col a + col b + 1 : ℕ) : ZMod L), y - y'))) =
        (L : ℂ) * columnCorr_timeWord g p (col a + col b + 1)
          (fun ω => Real.exp (-|time a - time b| * ω)) := by
    rw [Finset.sum_comm]
    have hshift (y' : ZMod L) :
        ∑ y : ZMod L,
          ((ZMod.stdAddChar (p * (y - y')) : ℂ) *
            (stag (((col a + col b + 1 : ℕ) : ZMod L), y - y') *
              siteCorr g (fun ω => Real.exp (-|time a - time b| * ω))
                (((col a + col b + 1 : ℕ) : ZMod L), y - y'))) =
          columnCorr_timeWord g p (col a + col b + 1)
            (fun ω => Real.exp (-|time a - time b| * ω)) :=
      Fintype.sum_equiv (Equiv.subRight y') _ _ fun y => rfl
    simp only [hshift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hform :
      star test ⬝ᵥ ((Matrix.of fun α γ =>
          groundTimeKernel_timeWord g (site α) (mirror false 0 (site γ))
            (time α.1) (time γ.1)) *ᵥ test) =
        ∑ a, ∑ b, ((W a * W b : ℝ) : ℂ) *
          ((L : ℂ) * columnCorr_timeWord g p (col a + col b + 1)
            (fun ω => Real.exp (-|time a - time b| * ω))) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, Pi.star_apply, hentry]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [← Finset.mul_sum]
    rw [hrow]
  rw [hform] at hq
  have hre := (Complex.le_def.mp hq).1
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have heq :
      (∑ a, ∑ b, ((W a * W b : ℝ) : ℂ) *
          ((L : ℂ) * columnCorr_timeWord g p (col a + col b + 1)
            (fun ω => Real.exp (-|time a - time b| * ω)))).re =
        (L : ℝ) * ∑ a, ∑ b, W a * W b *
          (columnCorr_timeWord g p (col a + col b + 1)
            (fun ω => Real.exp (-|time a - time b| * ω))).re := by
    simp only [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.re_ofReal_mul, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    ring
  rw [heq, Complex.zero_re] at hre
  exact nonneg_of_mul_nonneg_right hre hLpos

/-- The column correlations are linear in the function of the excitation energy. -/
private theorem columnCorr_re_sum_timeWord (hL : Even L) (g : ℝ) (p : ZMod L) (m : ℕ)
    {ι : Type*} (S : Finset ι) (c : ι → ℝ) (f : ι → ℝ → ℝ) :
    ∑ i ∈ S, c i * (columnCorr_timeWord g p m (f i)).re =
      (columnCorr_timeWord g p m (fun ω => ∑ i ∈ S, c i * f i ω)).re := by
  simp only [← cos_sum_spectralIntegral_timeWord hL,
    ← spectralIntegral_sum_timeWord (hamiltonian_isHermitian (L := L) g), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The column correlations are continuous in the function of the excitation energy. -/
private theorem tendsto_columnCorr_re_timeWord (hL : Even L) (g : ℝ) (p : ZMod L) (m : ℕ)
    {τ : Type*} {l : Filter τ} {F : τ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ ω, 0 < ω → Tendsto (fun s => F s ω) l (nhds (f ω))) :
    Tendsto (fun s => (columnCorr_timeWord g p m (F s)).re) l
      (nhds (columnCorr_timeWord g p m f).re) := by
  simp only [← cos_sum_spectralIntegral_timeWord hL]
  exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun q _ => tendsto_const_nhds.mul
    (tendsto_spectralIntegral_timeWord (hamiltonian_isHermitian (L := L) g) _ hF))

/-- The entries of the Laplace matrix are column correlations. -/
private theorem laplaceMatrix_eq_columnCorr_timeWord (hL : Even L) (g : ℝ)
    {κ : Type} (rate : κ → ℝ) (r : ℕ) (p : ZMod L) (u v : κ × Fin r) :
    laplaceMatrix g rate r false p u v =
      (columnCorr_timeWord g p (u.2.val + v.2.val + 1)
        (laplaceKernel (rate u.1) (rate v.1))).re := by
  rw [← cos_sum_spectralIntegral_timeWord hL]
  simp only [laplaceMatrix, Bool.false_eq_true, ite_false]
  push_cast
  rfl

/-- For a positive time step the grid measures give a nonnegative form. -/
private theorem gridKernel_form_nonneg_timeWord
    (hL : Even L)
    (hspin : ∀ i : Site L, groundProj (hamiltonian L g) * spin 2 i * groundProj (hamiltonian L g) = 0)
    (hkernel :
      ∀ (ax : Bool) (n : ZMod L) {ι : Type} [Fintype ι]
        (u : ι → Site L) (s : ι → ℝ),
        (∀ α, u α ∈ halfTorus ax n) →
        (∀ α, 0 ≤ s α) →
        (Matrix.of fun α γ =>
          groundTimeKernel_timeWord g (u α) (mirror ax n (u γ))
            (s α) (s γ)).PosSemidef)
    {κ : Type} [Fintype κ] (rate : κ → ℝ) (r : ℕ) (p : ZMod L)
    (hrate : ∀ a, 0 < rate a) (hr : r ≤ L / 2) (x : κ × Fin r → ℝ) {h : ℝ} (hh : 0 < h) :
    0 ≤ ∑ u : κ × Fin r, ∑ v : κ × Fin r, x u * x v *
      (columnCorr_timeWord g p (u.2.val + v.2.val + 1)
        (fun ω => gridKernel_timeWord (Real.exp (-rate u.1 * h)) (Real.exp (-rate v.1 * h))
          (Real.exp (-ω * h)))).re := by
  have hexp_lt {c : ℝ} (hc : 0 < c) : Real.exp (-c * h) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith [mul_pos hc hh]
  have hlim : Tendsto (fun N : ℕ => ∑ u : κ × Fin r, ∑ v : κ × Fin r, x u * x v *
      (columnCorr_timeWord g p (u.2.val + v.2.val + 1)
        (fun ω => ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
          gridWeight_timeWord (Real.exp (-rate u.1 * h)) k *
            gridWeight_timeWord (Real.exp (-rate v.1 * h)) l *
              Real.exp (-ω * h) ^ ((k - l) + (l - k)))).re) atTop
      (nhds (∑ u : κ × Fin r, ∑ v : κ × Fin r, x u * x v *
        (columnCorr_timeWord g p (u.2.val + v.2.val + 1)
          (fun ω => gridKernel_timeWord (Real.exp (-rate u.1 * h)) (Real.exp (-rate v.1 * h))
            (Real.exp (-ω * h)))).re)) := by
    refine tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ =>
      tendsto_const_nhds.mul (tendsto_columnCorr_re_timeWord hL g p _ fun ω hω => ?_)
    exact tendsto_gridWeight_sum_timeWord (Real.exp_pos _).le (hexp_lt (hrate u.1))
      (Real.exp_pos _).le (hexp_lt (hrate v.1)) (Real.exp_pos _).le (hexp_lt hω).le
  refine ge_of_tendsto' hlim fun N => ?_
  have htest := columnCorr_grid_nonneg_timeWord hL hspin hkernel
    (η := (κ × Fin r) × Fin (N + 1)) (fun a => a.1.2.val)
    (fun a => lt_of_lt_of_le a.1.2.isLt hr) (fun a => (a.2.val : ℝ) * h)
    (fun a => by positivity)
    (fun a => x a.1 * gridWeight_timeWord (Real.exp (-rate a.1.1 * h)) a.2.val) p
  refine htest.trans_eq ?_
  simp only [Fintype.sum_prod_type (α₁ := κ × Fin r) (α₂ := Fin (N + 1))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hpower (k l : ℕ) (ω : ℝ) :
      Real.exp (-|(k : ℝ) * h - (l : ℝ) * h| * ω) = Real.exp (-ω * h) ^ ((k - l) + (l - k)) := by
    have habs : |(k : ℝ) * h - (l : ℝ) * h| = (((k - l) + (l - k) : ℕ) : ℝ) * h := by
      rw [← sub_mul, abs_mul, abs_of_pos hh]
      congr 1
      rcases le_total k l with hkl | hkl
      · rw [Nat.sub_eq_zero_of_le hkl, zero_add, Nat.cast_sub hkl, abs_of_nonpos, neg_sub]
        exact sub_nonpos.mpr (by exact_mod_cast hkl)
      · rw [Nat.sub_eq_zero_of_le hkl, add_zero, Nat.cast_sub hkl, abs_of_nonneg]
        exact sub_nonneg.mpr (by exact_mod_cast hkl)
    rw [habs, ← Real.exp_nat_mul]
    congr 1
    ring
  have hprod (ω : ℝ) :
      ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
          gridWeight_timeWord (Real.exp (-rate u.1 * h)) k *
            gridWeight_timeWord (Real.exp (-rate v.1 * h)) l *
              Real.exp (-ω * h) ^ ((k - l) + (l - k)) =
        ∑ i : Fin (N + 1) × Fin (N + 1),
          (gridWeight_timeWord (Real.exp (-rate u.1 * h)) i.1.val *
            gridWeight_timeWord (Real.exp (-rate v.1 * h)) i.2.val) *
              Real.exp (-|(i.1.val : ℝ) * h - (i.2.val : ℝ) * h| * ω) := by
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun k => ∑ l ∈ range (N + 1),
      gridWeight_timeWord (Real.exp (-rate u.1 * h)) k *
        gridWeight_timeWord (Real.exp (-rate v.1 * h)) l *
          Real.exp (-ω * h) ^ ((k - l) + (l - k)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun l =>
      gridWeight_timeWord (Real.exp (-rate u.1 * h)) k.val *
        gridWeight_timeWord (Real.exp (-rate v.1 * h)) l *
          Real.exp (-ω * h) ^ ((k.val - l) + (l - k.val)))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hpower]
  simp only [hprod]
  rw [← columnCorr_re_sum_timeWord hL g p _ Finset.univ
    (fun i : Fin (N + 1) × Fin (N + 1) =>
      gridWeight_timeWord (Real.exp (-rate u.1 * h)) i.1.val *
        gridWeight_timeWord (Real.exp (-rate v.1 * h)) i.2.val)
    (fun i ω => Real.exp (-|(i.1.val : ℝ) * h - (i.2.val : ℝ) * h| * ω)),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Signed Laplace testing gives a nonnegative quadratic form at positive rates. -/
private theorem laplaceMatrix_quadratic_nonneg_positive_timeWord
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (hkernel :
      ∀ (ax : Bool) (n : ZMod L) {ι : Type} [Fintype ι]
        (u : ι → Site L) (s : ι → ℝ),
        (∀ α, u α ∈ halfTorus ax n) →
        (∀ α, 0 ≤ s α) →
        (Matrix.of fun α γ =>
          groundTimeKernel_timeWord g (u α) (mirror ax n (u γ))
            (s α) (s γ)).PosSemidef)
    {κ : Type} [Fintype κ] (rate : κ → ℝ) (r : ℕ)
    (ax : Bool) (p : ZMod L)
    (hrate : ∀ a, 0 < rate a) (hr : r ≤ L / 2)
    (x : κ × Fin r → ℝ) :
    0 ≤ star x ⬝ᵥ (laplaceMatrix g rate r ax p *ᵥ x) := by
  have hspin :=
    groundProj_spin_groundProj_eq_zero_timeWord hL h4 hg hg' 2
  have hax : laplaceMatrix g rate r ax p = laplaceMatrix g rate r false p := by
    cases ax
    · rfl
    · exact laplaceMatrix_true_timeWord hL rate r p
  have hform : star x ⬝ᵥ (laplaceMatrix g rate r ax p *ᵥ x) =
      ∑ u : κ × Fin r, ∑ v : κ × Fin r, x u * x v *
        (columnCorr_timeWord g p (u.2.val + v.2.val + 1)
          (laplaceKernel (rate u.1) (rate v.1))).re := by
    rw [hax]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, star_trivial,
      laplaceMatrix_eq_columnCorr_timeWord hL]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hform]
  have hlim : Tendsto (fun h : ℝ => ∑ u : κ × Fin r, ∑ v : κ × Fin r, x u * x v *
      (columnCorr_timeWord g p (u.2.val + v.2.val + 1)
        (fun ω => gridKernel_timeWord (Real.exp (-rate u.1 * h)) (Real.exp (-rate v.1 * h))
          (Real.exp (-ω * h)))).re) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ u : κ × Fin r, ∑ v : κ × Fin r, x u * x v *
        (columnCorr_timeWord g p (u.2.val + v.2.val + 1)
          (laplaceKernel (rate u.1) (rate v.1))).re)) := by
    refine tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ =>
      tendsto_const_nhds.mul (tendsto_columnCorr_re_timeWord hL g p _ fun ω hω => ?_)
    rw [laplaceKernel_eq_weighted_timeWord _ _ _ (add_pos (hrate u.1) (hrate v.1)).ne']
    exact tendsto_gridKernel_timeWord (hrate u.1) (hrate v.1) hω
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact gridKernel_form_nonneg_timeWord hL hspin hkernel rate r p hrate hr x hh

/-- Signed Laplace testing and transverse Fourier transformation give positivity at positive rates. -/
private theorem laplaceMatrix_posSemidef_of_groundTimeKernel_positive_timeWord
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (hkernel :
      ∀ (ax : Bool) (n : ZMod L) {ι : Type} [Fintype ι]
        (u : ι → Site L) (s : ι → ℝ),
        (∀ α, u α ∈ halfTorus ax n) →
        (∀ α, 0 ≤ s α) →
        (Matrix.of fun α γ =>
          groundTimeKernel_timeWord g (u α) (mirror ax n (u γ))
            (s α) (s γ)).PosSemidef)
    {κ : Type} [Fintype κ] (rate : κ → ℝ) (r : ℕ)
    (ax : Bool) (p : ZMod L)
    (hrate : ∀ a, 0 < rate a) (hr : r ≤ L / 2) :
    (laplaceMatrix g rate r ax p).PosSemidef := by
  classical
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (laplaceMatrix_isHermitian_timeWord (g := g) rate r ax p)
  intro x
  exact laplaceMatrix_quadratic_nonneg_positive_timeWord
    hL h4 hg hg' hkernel rate r ax p hrate hr x

/-- Laplace integration and the transverse Fourier transform turn ground-kernel positivity into (3.4). -/
private theorem laplaceMatrix_posSemidef_of_groundTimeKernel_timeWord
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (hkernel :
      ∀ (ax : Bool) (n : ZMod L) {ι : Type} [Fintype ι]
        (u : ι → Site L) (s : ι → ℝ),
        (∀ α, u α ∈ halfTorus ax n) →
        (∀ α, 0 ≤ s α) →
        (Matrix.of fun α γ =>
          groundTimeKernel_timeWord g (u α) (mirror ax n (u γ))
            (s α) (s γ)).PosSemidef)
    {κ : Type} [Fintype κ] (rate : κ → ℝ) (r : ℕ)
    (ax : Bool) (p : ZMod L)
    (hrate : ∀ a, 0 ≤ rate a) (hr : r ≤ L / 2) :
    (laplaceMatrix g rate r ax p).PosSemidef := by
  apply real_posSemidef_of_tendsto_timeWord
    (tendsto_laplaceMatrix_regularization_timeWord
      (g := g) rate r ax p hrate)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  apply laplaceMatrix_posSemidef_of_groundTimeKernel_positive_timeWord
    hL h4 hg hg' hkernel (fun a => rate a + β⁻¹) r ax p
    (fun a => add_pos_of_nonneg_of_pos (hrate a) (inv_pos.mpr hβ)) hr

/-- The ground-state Laplace matrices inherit reflection positivity. -/
private theorem ground_laplaceMatrix_posSemidef
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    {κ : Type} [Fintype κ] (rate : κ → ℝ) (r : ℕ)
    (ax : Bool) (p : ZMod L)
    (hrate : ∀ a, 0 ≤ rate a) (hr : r ≤ L / 2) :
    (laplaceMatrix g rate r ax p).PosSemidef := by
  refine laplaceMatrix_posSemidef_of_groundTimeKernel_timeWord
    hL h4 hg hg' ?_ rate r ax p hrate hr
  intro ax n ι _ u s hU hs
  exact groundTimeKernel_reflection_posSemidef_timeWord
    hL h4 hg hg' ax n u s hU hs

/-- The proof of `theorem_1_2_laplace_reflection_positivity`, see `MainTheorems.lean`. -/
theorem theorem_1_2_laplace_reflection_positivity_proof (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) :
    (∀ (ax : Bool) (n : ZMod L) (β : ℝ), 0 < β → ∀ {ι : Type} [Fintype ι] (u : ι → Site L) (s : ι → ℝ),
      (∀ α, u α ∈ halfTorus ax n) → (∀ α, s α ∈ Set.Icc 0 β) →
      (Matrix.of fun α γ => timeKernel β g (u α) (mirror ax n (u γ)) (s α) (s γ)).PosSemidef) ∧
    (∀ {κ : Type} [Fintype κ] (rate : κ → ℝ) (r : ℕ) (ax : Bool) (p : ZMod L),
      (∀ a, 0 ≤ rate a) → r ≤ L / 2 → (laplaceMatrix g rate r ax p).PosSemidef) := by
  constructor
  · intro ax n β hβ ι _ u s hU hs
    exact thermal_timeKernel_reflection_posSemidef_timeWord
      hL h4 hg hg' ax n β hβ u s hU hs
  · intro κ _ rate r ax p hrate hr
    exact ground_laplaceMatrix_posSemidef hL h4 hg hg' rate r ax p hrate hr

end J1J2NeelLRO
