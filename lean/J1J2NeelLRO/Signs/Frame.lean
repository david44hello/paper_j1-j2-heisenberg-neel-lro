-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Defs

/-!
# Bonds, cores and words: the frame of the cluster expansion of Section 4.1
-/

public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace J1J2NeelLRO

/-- Operators with real entries on the configurations of `V`. The norm is the operator norm. -/
abbrev ROp (V : Type*) := Matrix (Conf V) (Conf V) ℝ

/-- Sites `V`, bonds `E` with their two ends, disjoint cores numbered by `ι`, and on each core a flip of the configurations. -/
structure Frame (V E ι : Type) where
  /-- the first end of a bond -/
  fst : E → V
  /-- the second end of a bond -/
  snd : E → V
  /-- the sites of a core -/
  core : ι → Finset V
  /-- the flip of a core -/
  flip : ι → Conf V → Conf V

namespace Frame
variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  (𝓕 : Frame V E ι)

/-- The conditions on a frame: the two ends of a bond are different, the cores are nonempty and disjoint, and the flip of a core is an involution
that changes and sees only the spins of the core. -/
structure IsGood : Prop where
  ne : ∀ e, 𝓕.fst e ≠ 𝓕.snd e
  nonempty : ∀ i, (𝓕.core i).Nonempty
  disjoint : ∀ i j, i ≠ j → Disjoint (𝓕.core i) (𝓕.core j)
  flip_flip : ∀ i x, 𝓕.flip i (𝓕.flip i x) = x
  flip_outside : ∀ i x v, v ∉ 𝓕.core i → 𝓕.flip i x v = x v
  flip_congr : ∀ i x y, (∀ v ∈ 𝓕.core i, x v = y v) → ∀ v ∈ 𝓕.core i, 𝓕.flip i x v = 𝓕.flip i y v

/-- The bond projector `ℓ_e` of (4.1) in the Marshall gauge: the entry is `1/2` if the two spins of the bond are opposite and either stay or are
exchanged, and `0` otherwise. -/
noncomputable def bond (e : E) : ROp V := fun x y =>
  if x (𝓕.fst e) ≠ x (𝓕.snd e) ∧ (y = x ∨ y = x ∘ Equiv.swap (𝓕.fst e) (𝓕.snd e)) then 1 / 2 else 0

/-- The generator of a set of bonds. -/
noncomputable def gen (B : Finset E) : ROp V := ∑ e ∈ B, 𝓕.bond e

/-- The bonds with both ends in `U`. -/
def inside (U : Finset V) : Finset E := univ.filter fun e => 𝓕.fst e ∈ U ∧ 𝓕.snd e ∈ U

/-- The cores inside of `U`. -/
def coresIn (U : Finset V) : Finset ι := univ.filter fun i => 𝓕.core i ⊆ U

/-- `U` contains every core that it meets. -/
def Closed (U : Finset V) : Prop := ∀ i, ∀ v ∈ 𝓕.core i, v ∈ U → 𝓕.core i ⊆ U

/-- Two sites are wired if a bond of `B` joins them or if they lie in one core. -/
def Wired (B : Finset E) (u v : V) : Prop :=
  (∃ e ∈ B, (𝓕.fst e = u ∧ 𝓕.snd e = v) ∨ (𝓕.fst e = v ∧ 𝓕.snd e = u)) ∨ ∃ i, u ∈ 𝓕.core i ∧ v ∈ 𝓕.core i

open Classical in
/-- The cluster of the core `r`: all sites that the bonds of `B` and the cores connect with it. -/
noncomputable def cluster (B : Finset E) (r : ι) : Finset V :=
  univ.filter fun v => ∃ u ∈ 𝓕.core r, Relation.ReflTransGen (𝓕.Wired B) u v

/-- The product of the bond projectors of a word. -/
noncomputable def wordProd {M : ℕ} (w : Fin M → E) : ROp V := (List.ofFn fun k => 𝓕.bond (w k)).prod

/-- The bonds of the word lie in `S` and connect all of `S` with the core `r`. -/
def Spans (r : ι) (S : Finset V) {M : ℕ} (w : Fin M → E) : Prop :=
  (∀ k, w k ∈ 𝓕.inside S) ∧ 𝓕.cluster (univ.image w) r = S

open Classical in
/-- `(1/M!) ∑ ℓ_w` over the words of length `M` that span `S`. -/
noncomputable def clusterCoeff (r : ι) (S : Finset V) (M : ℕ) : ROp V :=
  (1 / (M.factorial : ℝ)) • ∑ w : Fin M → E, if 𝓕.Spans r S w then 𝓕.wordProd w else 0

/-- `E_S`: the part of `e^(tL)` with the cluster `S`. -/
noncomputable def clusterExp (t : ℝ) (r : ι) (S : Finset V) : ROp V := fun x y => ∑' M : ℕ, t ^ M * 𝓕.clusterCoeff r S M x y

/-- The part of `E_S` with fewer than `R` events. -/
noncomputable def clusterShort (t : ℝ) (R : ℕ) (r : ι) (S : Finset V) : ROp V := ∑ M ∈ range R, t ^ M • 𝓕.clusterCoeff r S M

/-- The part of `E_S` with at least `R` events. -/
noncomputable def clusterLong (t : ℝ) (R : ℕ) (r : ι) (S : Finset V) : ROp V := 𝓕.clusterExp t r S - 𝓕.clusterShort t R r S

/-- The operator `X_i`: the flip of the core `i` on the configurations that it changes. -/
def flipR (i : ι) : ROp V := fun x y => if y = 𝓕.flip i x ∧ 𝓕.flip i x ≠ x then 1 else 0

/-- The projection `P_i = X_i^2` onto the active configurations. -/
def actR (i : ι) : ROp V := fun x y => if y = x ∧ 𝓕.flip i x ≠ x then 1 else 0

/-- The product over the cores of `J` of the pulses `1 + κ P_i + a X_i`. -/
noncomputable def pulse (κ a : ℝ) (J : Finset ι) : ROp V :=
  ((J.sort (· ≤ ·)).map fun i => 1 + κ • 𝓕.actR i + a • 𝓕.flipR i).prod

/-- `A` acts on the sites of `S` only. -/
def IsLocal (S : Finset V) (A : ROp V) : Prop :=
  (∀ x y, (∃ v, v ∉ S ∧ x v ≠ y v) → A x y = 0) ∧
  ∀ x y x' y' : Conf V, (∀ v, v ∉ S → x v = y v) → (∀ v, v ∉ S → x' v = y' v) → (∀ v ∈ S, x v = x' v ∧ y v = y' v) → A x y = A x' y'

/-- From every active configuration of a core a path of at most `d` exchanges of opposite neighbors inside of the core leads to its flip. -/
def HasPaths (d : ℕ) : Prop := ∀ i x, 𝓕.flip i x ≠ x → ∃ m, 1 ≤ m ∧ m ≤ d ∧ ∃ w : Fin m → E,
  (∀ k, w k ∈ 𝓕.inside (𝓕.core i)) ∧ (1 / 2 : ℝ) ^ m ≤ 𝓕.wordProd w x (𝓕.flip i x)

end Frame

end J1J2NeelLRO
