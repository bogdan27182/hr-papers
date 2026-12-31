module

public import Mathlib

@[expose] public section

/-!
# A negative answer to a problem of Reich on the Halpern iteration

This is the statement file of record. It imports only Mathlib. Every advertised theorem appears below
with `sorry`; `ReichSolution.lean` proves the same statements, and Comparator checks that the two agree.

## The problem

Let `C` be a nonempty convex subset of a real Banach space `X`, let `T : C → C` be nonexpansive and let
`u, x₀ ∈ C`. The Halpern iteration with parameters `λ_n ∈ [0, 1]` and anchor `u` is
`x_{n+1} = λ_n u + (1 - λ_n) T x_n`. S. Reich asked (Problem 6 in *Some problems and results in fixed point
theory*, Contemp. Math. 21, 1983; quoted here from Kohlenbach and Leuştean, Adv. Math. 231, 2012):

> Let `X` be a Banach space. Is there a sequence `(λ_n)` such that whenever a weakly compact convex subset
> `C` of `X` possesses the fixed point property for nonexpansive mappings, then `(x_n)` converges to a fixed
> point of `T` for all `x ∈ C` and all nonexpansive mappings `T : C → C`?

Here `x = x₀`. Depending on the source, the anchor is `x₀` itself or an arbitrary point of `C`.

## The answer

If the norm of `X` is not Gateaux differentiable at some nonzero point, then no sequence in `[0, 1]` has
this property (`halpern_not_smooth`, `not_reichSequence`). The plane with the maximum norm is an example, so
the answer is negative (`reich_problem_negative`). The counterexamples live on compact convex sets of
dimension at most two and satisfy `x₀ = u`, so they cover both readings of the anchor. For compact convex
sets, a sequence with the required property exists if and only if the norm is Gateaux differentiable at
every nonzero point (`smooth_tfae`).

What this does not settle: for spaces that are smooth but not covered by the known positive theorems, whether
a sequence as in Reich's problem exists for all weakly compact convex sets. `smooth_tfae` treats norm-compact
sets only.

## Conventions

A nonexpansive map of `C` is a function `T : E → E` with `Set.MapsTo T C C` and `LipschitzOnWith 1 T C`;
its values outside `C` play no role. In the counterexamples `T` is even nonexpansive on the whole space. A
Halpern iteration is a sequence satisfying the recursion `IsHalpern`; for given `x 0` there is exactly one.
Completeness of the space is assumed only where it is written.

Theorem numbers refer to B. Dumitru, *A negative answer to a problem of Reich on the Halpern iteration*
(unpublished manuscript).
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

namespace ReichHalpern.Main

/-! ### Theorem 1.1: norms that are not smooth -/

/-- **Theorem 1.1, first part.** Let the norm of `E` fail to be Gateaux differentiable at some nonzero
point, and let `lam` be any sequence in `[0, 1]`. There are a compact convex set `C` contained in a subspace
of dimension at most two, a nonexpansive self-map `T` of `C` and `u ∈ C` such that the Halpern iteration
started at the anchor, `x 0 = u`, does not converge to a fixed point of `T`. -/
theorem halpern_not_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : ¬ Smooth E)
    (lam : ℕ → ℝ) (hlam : ∀ n, lam n ∈ Set.Icc 0 1) :
    ∃ (C : Set E) (T : E → E) (u : E), IsCompact C ∧ Convex ℝ C ∧
      (∃ V : Submodule ℝ E, Module.Finite ℝ V ∧ Module.finrank ℝ V ≤ 2 ∧ C ⊆ V) ∧ u ∈ C ∧
      Set.MapsTo T C C ∧ LipschitzWith 1 T ∧ ∀ x : ℕ → E, x 0 = u → IsHalpern lam T u x →
        ¬ ∃ l, T l = l ∧ Tendsto x atTop (𝓝 l) := by
  sorry

/-- **Theorem 1.1, second part.** If moreover `λ_n → 0` and `∑ λ_n = ∞`, the two conditions that are
necessary for convergence, then `C`, `T` and `u` can be chosen so that for every starting point `x 0 ∈ C` the
iteration has no limit at all, although `‖x_n - T x_n‖ → 0`. For a sequence of nonnegative numbers,
`¬ Summable lam` means `∑ λ_n = ∞`. -/
theorem halpern_not_smooth_divergent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : ¬ Smooth E) (lam : ℕ → ℝ) (hlam : ∀ n, lam n ∈ Set.Icc 0 1)
    (h0 : Tendsto lam atTop (𝓝 0)) (hs : ¬ Summable lam) :
    ∃ (C : Set E) (T : E → E) (u : E), IsCompact C ∧ Convex ℝ C ∧
      (∃ V : Submodule ℝ E, Module.Finite ℝ V ∧ Module.finrank ℝ V ≤ 2 ∧ C ⊆ V) ∧ u ∈ C ∧
      Set.MapsTo T C C ∧ LipschitzWith 1 T ∧ ∀ x : ℕ → E, x 0 ∈ C → IsHalpern lam T u x →
        (¬ ∃ l, Tendsto x atTop (𝓝 l)) ∧ Tendsto (fun n => ‖x n - T (x n)‖) atTop (𝓝 0) := by
  sorry

/-! ### Corollary 1.2: the answer to Reich's problem -/

/-- **Corollary 1.2.** If the norm of `E` is not smooth, no sequence in `[0, 1]` has the property required
in Reich's problem. Completeness of `E` is not needed. -/
theorem not_reichSequence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : ¬ Smooth E)
    (lam : ℕ → ℝ) (hlam : ∀ n, lam n ∈ Set.Icc 0 1) : ¬ ReichSequence E lam := by
  sorry

/-- **The answer to Reich's problem is negative**: it is not true that every real Banach space admits a
sequence in `[0, 1]` with the required property. The witness is the plane with the maximum norm. -/
theorem reich_problem_negative :
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      ∃ lam : ℕ → ℝ, (∀ n, lam n ∈ Set.Icc 0 1) ∧ ReichSequence X lam := by
  sorry

/-- The plane with the maximum norm, which is Mathlib's norm on `ℝ × ℝ`, is not smooth. -/
theorem not_smooth_max_plane : ¬ Smooth (ℝ × ℝ) := by
  sorry

/-- The space `c₀` of real null sequences with the supremum norm is not smooth. -/
theorem not_smooth_c0 : ¬ Smooth (ZeroAtInftyContinuousMap ℕ ℝ) := by
  sorry

/-- The space `ℓ₁` of real sequences is not smooth. -/
theorem not_smooth_l1 : ¬ Smooth (lp (fun _ : ℕ => ℝ) 1) := by
  sorry

/-- The space `ℓ_∞` of bounded real sequences is not smooth. -/
theorem not_smooth_linfty : ¬ Smooth (lp (fun _ : ℕ => ℝ) ⊤) := by
  sorry

/-- The space `L₁[0, 1]` for Lebesgue measure is not smooth. -/
theorem not_smooth_L1 :
    ¬ Smooth (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  sorry

/-- The space `C(K)` of real continuous functions with the supremum norm is not smooth, for every compact
Hausdorff space `K` with at least two points. -/
theorem not_smooth_continuousMap {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [Nontrivial K] : ¬ Smooth C(K, ℝ) := by
  sorry

/-! ### Corollary 1.3: compact convex sets -/

/-- The implicit path exists: for a compact convex set `C`, a nonexpansive `T : C → C`, `u ∈ C` and
`0 < t ≤ 1`, the equation `z = t u + (1 - t) T z` has a solution in `C`. This shows that the hypotheses on the
path in `PathGood` and in `explicitMap_path` can be satisfied. -/
theorem exists_implicit_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : IsCompact C) (hconv : Convex ℝ C) {T : E → E} (hmaps : Set.MapsTo T C C)
    (hlip : LipschitzOnWith 1 T C) {u : E} (hu : u ∈ C) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ z ∈ C, z = t • u + (1 - t) • T z := by
  sorry

/-- **Corollary 1.3.** For every real normed space `E`, of finite or infinite dimension, the following are
equivalent: `E` is smooth; for `λ_n = 1 / (n + 2)` the Halpern iteration converges to a fixed point for all
nonexpansive self-maps of compact convex sets; some sequence in `[0, 1]` has this property; the implicit path
converges for all nonexpansive self-maps of compact convex sets. -/
theorem smooth_tfae (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : List.TFAE
    [Smooth E, CompactGood E fun n => 1 / ((n : ℝ) + 2),
      ∃ lam : ℕ → ℝ, (∀ n, lam n ∈ Set.Icc 0 1) ∧ CompactGood E lam, PathGood E] := by
  sorry

/-! ### Proposition 1.4: one explicit map -/

/-- **Proposition 1.4, first assertion.** For the maximum norm, `explicitMap` is a nonexpansive self-map of
the square `[-1, 1]²`, and its fixed points in the plane are the points `(c, c)`. -/
theorem explicitMap_nonexpansive :
    Set.MapsTo explicitMap (Set.Icc (-1, -1) (1, 1)) (Set.Icc (-1, -1) (1, 1)) ∧
    LipschitzWith 1 explicitMap ∧ ∀ v, explicitMap v = v ↔ ∃ c : ℝ, v = (c, c) := by
  sorry

/-- **Proposition 1.4 (a).** Let `u = (1, -1)`. For `0 < t < 1` every solution of
`z = t u + (1 - t) explicitMap z` satisfies `explicitMap z = -(1/2) sin (log t) (1, 1)`, and the implicit path
has no limit as `t → 0⁺`. Solutions exist by `exists_implicit_path`. -/
theorem explicitMap_path :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ z, z = t • ((1 : ℝ), (-1 : ℝ)) + (1 - t) • explicitMap z →
      explicitMap z = (-(1 / 2) * Real.sin (Real.log t), -(1 / 2) * Real.sin (Real.log t))) ∧
    ∀ z : ℝ → ℝ × ℝ, (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        z t = t • ((1 : ℝ), (-1 : ℝ)) + (1 - t) • explicitMap (z t)) →
      ¬ ∃ l, Tendsto z (𝓝[>] 0) (𝓝 l) := by
  sorry

/-- **Proposition 1.4 (b).** Let `u = (1, -1)` and `λ_n = (n + 2)^(-a)` with `0 < a ≤ 1`. For every starting
point, the set of cluster points of the Halpern iteration of `explicitMap` is the segment of all `(c, c)` with
`|c| ≤ σ`, where `σ = 1/2` if `a < 1` and `σ = 1/(2 √2)` if `a = 1`. In particular the iteration diverges. -/
theorem explicitMap_cluster (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (x : ℕ → ℝ × ℝ)
    (hx : IsHalpern (fun n => ((n : ℝ) + 2) ^ (-a)) explicitMap (1, -1) x) :
    {w | MapClusterPt w atTop x}
      = {w | ∃ c : ℝ, |c| ≤ (if a < 1 then 1 / 2 else 1 / (2 * Real.sqrt 2)) ∧ w = (c, c)} := by
  sorry

/-! ### Propositions 5.1 and 5.2: the norm and the order of the quantifiers -/

/-- **Proposition 5.1.** Every real normed space `E` of dimension at least two has an equivalent norm,
arbitrarily close to the original one, that is not smooth. It is given by a normed space `F` and a
linear isomorphism `L` from `E` onto `F`: the new norm on `E` is `x ↦ ‖L x‖`. -/
theorem exists_renorm.{v} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdim : 2 ≤ Module.rank ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Type v) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (L : E ≃L[ℝ] F),
      (∀ x, ‖x‖ ≤ ‖L x‖ ∧ ‖L x‖ ≤ (1 + ε) * ‖x‖) ∧ ¬ Smooth F := by
  sorry

/-- **Proposition 5.2.** In `halpern_not_smooth` the map depends on the parameters, and this cannot be
avoided on compact sets: for a single nonexpansive self-map `T` of a compact convex set `C` and `u ∈ C`, some
sequence in `(0, 1)` with `λ_n → 0` and `∑ λ_n = ∞` makes the iteration converge, for every starting point in
`C`, to a fixed point `l` that does not depend on the starting point. -/
theorem exists_good_parameters {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : IsCompact C) (hconv : Convex ℝ C) {T : E → E} (hmaps : Set.MapsTo T C C)
    (hlip : LipschitzOnWith 1 T C) {u : E} (hu : u ∈ C) :
    ∃ lam : ℕ → ℝ, (∀ n, 0 < lam n ∧ lam n < 1) ∧ Tendsto lam atTop (𝓝 0) ∧ ¬ Summable lam ∧
      ∃ l ∈ C, T l = l ∧ ∀ x : ℕ → E, x 0 ∈ C → IsHalpern lam T u x → Tendsto x atTop (𝓝 l) := by
  sorry

end ReichHalpern.Main
