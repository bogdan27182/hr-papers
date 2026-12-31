module

public import Mathlib

@[expose] public section

/-!
# Definitions for Reich's problem on the Halpern iteration

These are the definitions used in `ReichChallenge.lean`, copied verbatim. Comparator checks that the two copies are
the same constants.
-/

open Filter Topology

namespace ReichHalpern

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `x` is a Halpern iteration of `T` with anchor `u` and parameters `lam`:
`x_{n+1} = λ_n u + (1 - λ_n) T x_n` for all `n ≥ 0`. The starting point `x 0` is not restricted here. -/
def IsHalpern (lam : ℕ → ℝ) (T : E → E) (u : E) (x : ℕ → E) : Prop :=
  ∀ n, x (n + 1) = lam n • u + (1 - lam n) • T (x n)

/-- The norm of `E` is Gateaux differentiable at every nonzero point: at each `x ≠ 0` there is a
continuous linear functional `f` such that `t ↦ ‖x + t v‖` has derivative `f v` at `t = 0` for every
direction `v`. -/
def Smooth (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ x : E, x ≠ 0 → ∃ f : E →L[ℝ] ℝ, ∀ v, HasDerivAt (fun t : ℝ => ‖x + t • v‖) (f v) 0

/-- `C` has the fixed point property for nonexpansive mappings: every nonexpansive self-map of `C`
has a fixed point in `C`. Maps are total functions on `E`; only their values on `C` matter. -/
def HasFPP (C : Set E) : Prop :=
  ∀ T : E → E, Set.MapsTo T C C → LipschitzOnWith 1 T C → ∃ p ∈ C, T p = p

/-- The property required of the sequence `lam` in Reich's problem for the space `E`: for every
nonempty weakly compact convex set `C` with the fixed point property, every nonexpansive `T : C → C`
and every `u ∈ C`, the Halpern iteration started at its anchor, `x 0 = u`, converges in norm to a fixed
point of `T`. This asks for less than convergence for all anchors and starting points in `C`, so a
sequence without this property fails for both readings of the problem. Weak compactness is compactness
of the image of `C` in `WeakSpace ℝ E`. -/
def ReichSequence (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (lam : ℕ → ℝ) : Prop :=
  ∀ C : Set E, C.Nonempty → Convex ℝ C → IsCompact (toWeakSpace ℝ E '' C) → HasFPP C →
    ∀ T : E → E, Set.MapsTo T C C → LipschitzOnWith 1 T C → ∀ (u : E) (x : ℕ → E), u ∈ C → x 0 = u →
      IsHalpern lam T u x → ∃ l ∈ C, T l = l ∧ Tendsto x atTop (𝓝 l)

/-- The Halpern iteration with parameters `lam` converges in norm to a fixed point of `T` for every
compact convex set `C`, every nonexpansive `T : C → C` and all `u, x 0 ∈ C`. -/
def CompactGood (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (lam : ℕ → ℝ) : Prop :=
  ∀ C : Set E, IsCompact C → Convex ℝ C → ∀ T : E → E, Set.MapsTo T C C → LipschitzOnWith 1 T C →
    ∀ (u : E) (x : ℕ → E), u ∈ C → x 0 ∈ C → IsHalpern lam T u x →
      ∃ l ∈ C, T l = l ∧ Tendsto x atTop (𝓝 l)

/-- For every compact convex set `C`, every nonexpansive `T : C → C` and every `u ∈ C`, the solutions
`z t ∈ C` of `z = t u + (1 - t) T z`, `0 < t < 1`, converge in norm as `t → 0⁺`. The solutions exist by
`Main.exists_implicit_path`. -/
def PathGood (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ C : Set E, IsCompact C → Convex ℝ C → ∀ T : E → E, Set.MapsTo T C C → LipschitzOnWith 1 T C →
    ∀ (u : E) (z : ℝ → E), u ∈ C →
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, z t ∈ C ∧ z t = t • u + (1 - t) • T (z t)) →
      ∃ l, Tendsto z (𝓝[>] 0) (𝓝 l)

/-- The map `(x, y) ↦ (φ, φ)` of the plane, where
`φ = (x + y) / 2 - (x - y) / 4 * sin (log (|x - y| / 2))`. The second term is `0` if `x = y`. -/
noncomputable def explicitMap (v : ℝ × ℝ) : ℝ × ℝ :=
  let φ := (v.1 + v.2) / 2 - (v.1 - v.2) / 4 * Real.sin (Real.log (|v.1 - v.2| / 2))
  (φ, φ)

end ReichHalpern
