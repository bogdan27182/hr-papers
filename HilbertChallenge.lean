module

public import Mathlib

@[expose] public section

/-!
# The parameter sequences for which the Halpern iteration converges in Hilbert spaces

This is the statement file of record. It imports only Mathlib. Every advertised theorem appears below
with `sorry`; `HilbertSolution.lean` proves the same statements, and Comparator checks that the two agree.

## The problem

Let `H` be a real Hilbert space, `C` a nonempty closed convex subset of `H`, `T : C → C` a nonexpansive map
with a fixed point, and `u, x₀ ∈ C`. The Halpern iteration with parameters `λ_n ∈ [0, 1]` is
`x_{n+1} = λ_n u + (1 - λ_n) T x_n`. The sequence `(λ_n)` is called acceptable in `H` if `x_n` converges in
norm to a fixed point of `T` for all such `C`, `T`, `u` and `x₀`. B. Halpern (1967) showed that `λ_n → 0` and
`∏ (1 - λ_n) = 0`, that is, `∑ λ_n = ∞` if all `λ_n < 1`, are necessary for a sequence that is acceptable in
every Hilbert space. S. Reich (1974, 1983) asked for the necessary and sufficient conditions.
T. Suzuki (Arch. Math. 92, 2009, Problem 2) quotes the question, shows that `λ_n → 0` and `∑ λ_n = ∞` are not
sufficient in Hilbert spaces, and describes the problem as open.

## The answer in Hilbert spaces

Put `S_n(θ) = (1 - λ_n) S_{n-1}(θ) + λ_n exp (-i n θ)` with `S_{-1}(θ) = 0`. In dimension at least two, a
sequence in `[0, 1]` that is not identically zero is acceptable if and only if `S_n(θ) → 0` for every
`θ ∈ (0, 2π)` (`acceptable_iff`), and then the limit is the fixed point nearest to `u`
(`halpern_converges_nearest`). Equivalently, it suffices to test the rotations of one plane
(`acceptable_iff_rotations`). On the real line, a sequence in `(0, 1)` is acceptable if and only if
`∑ λ_n = ∞` and `S_n(π) → 0` (`acceptable_real_iff`).

The remaining theorems compare the condition with a sufficient condition of Wittmann and a necessary
condition of Suzuki, and show by examples that it lies strictly between them. The answer concerns Hilbert
spaces only; Reich's question for other Banach spaces is not addressed.

## Conventions

A nonexpansive map of `C` is a function `T : H → H` with `Set.MapsTo T C C` and `LipschitzOnWith 1 T C`;
its values outside `C` play no role. For a sequence of nonnegative numbers, `¬ Summable lam` means
`∑ λ_n = ∞`. All indices start at `0`.

Theorem numbers refer to B. Dumitru, *The parameter sequences for which the Halpern iteration converges
in Hilbert spaces* (unpublished manuscript). Part (ii) of Corollary 4.4 there, on random signs, is not formalized.
-/

open Filter Topology Finset

namespace HalpernHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `x` is a Halpern iteration of `T` with anchor `u` and parameters `lam`:
`x_{n+1} = λ_n u + (1 - λ_n) T x_n` for all `n ≥ 0`. The starting point `x 0` is not restricted here. -/
def IsHalpern (lam : ℕ → ℝ) (T : H → H) (u : H) (x : ℕ → H) : Prop :=
  ∀ n, x (n + 1) = lam n • u + (1 - lam n) • T (x n)

/-- `lam` is acceptable in `H`: for every closed convex set `C`, every nonexpansive `T : C → C` with a
fixed point in `C`, every anchor `u ∈ C` and every starting point `x 0 ∈ C`, the Halpern iteration
converges in norm to a fixed point of `T`. -/
def Acceptable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (lam : ℕ → ℝ) : Prop :=
  ∀ (C : Set H) (T : H → H) (u : H) (x : ℕ → H), IsClosed C → Convex ℝ C → Set.MapsTo T C C →
    LipschitzOnWith 1 T C → (∃ p ∈ C, T p = p) → u ∈ C → x 0 ∈ C → IsHalpern lam T u x →
    ∃ l ∈ C, T l = l ∧ Tendsto x atTop (𝓝 l)

/-- The exponential sum `S_n(θ) = ∑_{k ≤ n} λ_k (∏_{k < j ≤ n} (1 - λ_j)) exp (-i k θ)`. It satisfies the
recursion `S_n(θ) = (1 - λ_n) S_{n-1}(θ) + λ_n exp (-i n θ)`; see `Main.expSum_recursion`. -/
noncomputable def expSum (lam : ℕ → ℝ) (θ : ℝ) (n : ℕ) : ℂ :=
  ∑ k ∈ range (n + 1), (lam k : ℂ) * (∏ j ∈ Ioc k n, (1 - lam j : ℂ))
    * Complex.exp (-(k * θ * Complex.I))

/-- The orthogonal projection onto the plane spanned by the orthonormal vectors `e₁, e₂`, followed by
the rotation of this plane by the angle `θ`. -/
noncomputable def rotMap (e₁ e₂ : H) (θ : ℝ) (v : H) : H :=
  (Real.cos θ * inner ℝ e₁ v - Real.sin θ * inner ℝ e₂ v) • e₁
    + (Real.sin θ * inner ℝ e₁ v + Real.cos θ * inner ℝ e₂ v) • e₂

/-- The weight `λ_j ∏_{j < i < b} (1 - λ_i)`. For `b = n + 1` this is the weight `w_{j,n}` of the paper,
the coefficient of `exp (-i j θ)` in `S_n(θ)`. -/
def wt (lam : ℕ → ℝ) (b j : ℕ) : ℝ := lam j * ∏ i ∈ Ico (j + 1) b, (1 - lam i)

/-- The total weight `∑ w_{k,n}` of the indices `k ≤ n` with `k ≡ r (mod m)`, for `r < m`. -/
noncomputable def residue (lam : ℕ → ℝ) (m r n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), if k % m = r then wt lam (n + 1) k else 0

/-- The total variation `∑_{k=1}^n |w_{k,n} - w_{k-1,n}|` of the weights. -/
def weightVar (lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, |wt lam (n + 1) (k + 1) - wt lam (n + 1) k|

/-- The weighted variation `∑_{k=1}^n |λ_k - λ_{k-1}| ∏_{k < j ≤ n} (1 - λ_j)` of the parameters. -/
def paramVar (lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, |lam (k + 1) - lam k| * ∏ j ∈ Ico (k + 2) (n + 1), (1 - lam j)

/-- The average `(1 / (n + 1)) ∑_{k=0}^n e_k exp (-i k θ)`. -/
noncomputable def expMean (e : ℕ → ℝ) (θ : ℝ) (n : ℕ) : ℂ :=
  ((n : ℂ) + 1)⁻¹ * ∑ k ∈ range (n + 1), (e k : ℂ) * Complex.exp (-(k * θ * Complex.I))

/-- The Thue-Morse sequence with values `±1`: `(-1)` to the power of the sum of the binary digits of
`n`. -/
def tm (n : ℕ) : ℝ := (-1) ^ (Nat.digits 2 n).sum
end HalpernHilbert

namespace HalpernHilbert.Main

/-! ### The characterization -/

/-- The recursion for the exponential sums: `S_0(θ) = λ_0` and
`S_{n+1}(θ) = (1 - λ_{n+1}) S_n(θ) + λ_{n+1} exp (-i (n + 1) θ)`. -/
theorem expSum_recursion (lam : ℕ → ℝ) (θ : ℝ) :
    expSum lam θ 0 = lam 0 ∧ ∀ n : ℕ, expSum lam θ (n + 1)
      = (1 - lam (n + 1)) * expSum lam θ n
        + lam (n + 1) * Complex.exp (-((n + 1 : ℕ) * θ * Complex.I)) := by
  sorry

/-- **Theorem 1.1**, dimension at least two. Let `H` be a real Hilbert space of dimension at least two,
finite or infinite, and let `lam` be a sequence in `[0, 1]` that is not identically zero. Then `lam` is
acceptable in `H` if and only if `S_n(θ) → 0` for each `θ ∈ (0, 2π)`. No uniformity in `θ` is required. -/
theorem acceptable_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hdim : 2 ≤ Module.rank ℝ H) {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Set.Icc 0 1)
    (hne : ∃ n, lam n ≠ 0) :
    Acceptable H lam ↔ ∀ θ ∈ Set.Ioo 0 (2 * Real.pi), Tendsto (expSum lam θ) atTop (𝓝 0) := by
  sorry

/-- **Theorem 1.1**, the limit. Under the condition of `acceptable_iff`, the Halpern iteration converges in
norm to a fixed point `l` of `T` in `C` that is nearest to the anchor `u` among the fixed points in `C`. The
dimension of `H` is arbitrary here. -/
theorem halpern_converges_nearest {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Set.Icc 0 1) (hne : ∃ n, lam n ≠ 0)
    (hS : ∀ θ ∈ Set.Ioo 0 (2 * Real.pi), Tendsto (expSum lam θ) atTop (𝓝 0))
    {C : Set H} {T : H → H} (hC : IsClosed C) (hconv : Convex ℝ C) (hmaps : Set.MapsTo T C C)
    (hlip : LipschitzOnWith 1 T C) (hfix : ∃ p ∈ C, T p = p) {u : H} (hu : u ∈ C) {x : ℕ → H}
    (hx0 : x 0 ∈ C) (hx : IsHalpern lam T u x) :
    ∃ l ∈ C, T l = l ∧ (∀ q ∈ C, T q = q → ‖u - l‖ ≤ ‖u - q‖) ∧ Tendsto x atTop (𝓝 l) := by
  sorry

/-- **Theorem 1.1**, the real line. A sequence in `(0, 1)` is acceptable in `ℝ` if and only if
`∑ λ_n = ∞` and `S_n(π) → 0`. -/
theorem acceptable_real_iff {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Set.Ioo 0 1) :
    Acceptable ℝ lam ↔ ¬ Summable lam ∧ Tendsto (expSum lam Real.pi) atTop (𝓝 0) := by
  sorry

/-- **Corollary 1.2.** Let `e₁, e₂` be orthonormal in the Hilbert space `H`. A sequence in `[0, 1]` is
acceptable in `H` if and only if, for every `θ ∈ (0, 2π)`, all Halpern iterations of the projection onto the
plane of `e₁, e₂` followed by the rotation by `θ` converge to `0`, the only fixed point of this map. -/
theorem acceptable_iff_rotations {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {e₁ e₂ : H} (h11 : ‖e₁‖ = 1) (h22 : ‖e₂‖ = 1) (h12 : inner ℝ e₁ e₂ = (0 : ℝ))
    {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Set.Icc 0 1) :
    Acceptable H lam ↔ ∀ θ ∈ Set.Ioo 0 (2 * Real.pi), ∀ (u : H) (x : ℕ → H),
      IsHalpern lam (rotMap e₁ e₂ θ) u x → Tendsto x atTop (𝓝 0) := by
  sorry

/-! ### Comparison with the conditions of Wittmann and Suzuki -/

/-- **Proposition 4.1.** Let `λ_n ∈ [0, 1]`, `λ_n → 0` and `∑ λ_n = ∞`. (1) The total variation of the weights
tends to `0` (essentially a condition of Wittmann) if and only if the weighted variation of the parameters does.
(2) In this case `S_n(θ) → 0` for every `θ ∈ (0, 2π)`. The weighted variation tends to `0` (3) if
`∑ |λ_{n+1} - λ_n| < ∞` (Wittmann) and (4) if `λ_n > 0` and `λ_n / λ_{n+1} → 1` (Xu). -/
theorem known_conditions {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Set.Icc 0 1)
    (h0 : Tendsto lam atTop (𝓝 0)) (hs : ¬ Summable lam) :
    (Tendsto (weightVar lam) atTop (𝓝 0) ↔ Tendsto (paramVar lam) atTop (𝓝 0)) ∧
    (Tendsto (weightVar lam) atTop (𝓝 0) →
      ∀ θ ∈ Set.Ioo 0 (2 * Real.pi), Tendsto (expSum lam θ) atTop (𝓝 0)) ∧
    (Summable (fun n => |lam (n + 1) - lam n|) → Tendsto (paramVar lam) atTop (𝓝 0)) ∧
    ((∀ n, 0 < lam n) → Tendsto (fun n => lam n / lam (n + 1)) atTop (𝓝 1) →
      Tendsto (paramVar lam) atTop (𝓝 0)) := by
  sorry

/-- **Proposition 4.2.** Suzuki's necessary condition says that for all `m ≥ 2` and `r < m` the total weight of
the indices congruent to `r` modulo `m` tends to `1 / m`. For a sequence in `[0, 1]` that is not identically
zero it holds if and only if `S_n(θ) → 0` for all `θ = 2 π q` with `q` rational and `0 < q < 1`. Suzuki's own
formulation contains an additional term `∏_{j ≤ n} (1 - λ_j)`, which tends to `0` in both cases. -/
theorem suzuki_iff_rational {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Set.Icc 0 1) (hne : ∃ n, lam n ≠ 0) :
    (∀ m, 2 ≤ m → ∀ r < m, Tendsto (residue lam m r) atTop (𝓝 (1 / m))) ↔
      ∀ q : ℚ, 0 < q → q < 1 → Tendsto (expSum lam (2 * Real.pi * q)) atTop (𝓝 0) := by
  sorry

/-! ### Perturbations of `1 / (n + 2)` -/

/-- **Proposition 4.3**, first part. Let `|e_n| ≤ c < 1`, let the averages of `(e_n)` tend to `0`, and let
`λ_n = (1 + e_n) / (n + 2)`. For `θ ∈ (0, 2π)` the difference between `S_n(θ)` and the average of the numbers
`e_k exp (-i k θ)`, `k ≤ n`, tends to `0`. -/
theorem perturb_expSum {c : ℝ} (hc1 : c < 1) {e : ℕ → ℝ} (he : ∀ n, |e n| ≤ c)
    (hmean : Tendsto (expMean e 0) atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Tendsto (fun n => expSum (fun n => (1 + e n) / ((n : ℝ) + 2)) θ n - expMean e θ n) atTop (𝓝 0) := by
  sorry

/-- **Proposition 4.3**, second part. Under the same assumptions, in dimension at least two, the sequence
`(1 + e_n) / (n + 2)` is acceptable if and only if the averages of `e_k exp (-i k θ)` tend to `0` for every
`θ ∈ (0, 2π)`. -/
theorem perturb_acceptable_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hdim : 2 ≤ Module.rank ℝ H) {c : ℝ} (hc1 : c < 1) {e : ℕ → ℝ}
    (he : ∀ n, |e n| ≤ c) (hmean : Tendsto (expMean e 0) atTop (𝓝 0)) :
    Acceptable H (fun n => (1 + e n) / ((n : ℝ) + 2)) ↔
      ∀ θ ∈ Set.Ioo 0 (2 * Real.pi), Tendsto (expMean e θ) atTop (𝓝 0) := by
  sorry

/-! ### Examples -/

/-- **Corollary 4.4 (i).** For the Thue-Morse sequence `(t_n)` and `0 < c < 1`, the sequence
`(1 + c t_n) / (n + 2)` is acceptable in dimension at least two, but the total variation of its weights does not
tend to `0`. The sufficient condition in `known_conditions` is therefore not necessary. -/
theorem thueMorse_acceptable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hdim : 2 ≤ Module.rank ℝ H) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Acceptable H (fun n => (1 + c * tm n) / ((n : ℝ) + 2)) ∧
    ¬ Tendsto (weightVar fun n => (1 + c * tm n) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  sorry

/-- **Corollary 4.4 (iii).** For `0 < c < 1` and `φ ∈ (0, 2π)`, the sequence `(1 + c cos (n φ)) / (n + 2)` is not
acceptable in dimension at least two. For the rotation by `φ` of the plane of two orthonormal vectors `e₁, e₂`,
composed with the projection onto this plane, the iteration with anchor `e₁` started at `0` has no limit. -/
theorem cosine_not_acceptable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hdim : 2 ≤ Module.rank ℝ H) {c φ : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hφ : φ ∈ Set.Ioo 0 (2 * Real.pi)) :
    ¬ Acceptable H (fun n => (1 + c * Real.cos (n * φ)) / ((n : ℝ) + 2)) ∧
    ∀ e₁ e₂ : H, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = (0 : ℝ) → ∀ x : ℕ → H, x 0 = 0 →
      IsHalpern (fun n => (1 + c * Real.cos (n * φ)) / ((n : ℝ) + 2)) (rotMap e₁ e₂ φ) e₁ x →
      ¬ ∃ l, Tendsto x atTop (𝓝 l) := by
  sorry

/-- **Corollary 4.4**, last assertion. If `φ / 2π` is irrational, the sequence `(1 + c cos (n φ)) / (n + 2)` of
`cosine_not_acceptable` satisfies Suzuki's condition, which is therefore not sufficient. -/
theorem cosine_suzuki {c φ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hφ : φ ∈ Set.Ioo 0 (2 * Real.pi))
    (hirr : Irrational (φ / (2 * Real.pi))) : ∀ m, 2 ≤ m → ∀ r < m,
      Tendsto (residue (fun n => (1 + c * Real.cos (n * φ)) / ((n : ℝ) + 2)) m r) atTop
        (𝓝 (1 / m)) := by
  sorry

end HalpernHilbert.Main
