module

public import HalpernHilbert

public section

/-!
# Proofs of the advertised statements

Each theorem below has exactly the statement of its namesake in `HilbertChallenge.lean` and is proved from the
development in `HalpernHilbert/`. The definitions used by the statements are in `HalpernHilbert/Defs.lean`, a verbatim copy of
those in `HilbertChallenge.lean`.
-/

open Filter Topology Finset

namespace HalpernHilbert.Main

/-! ### The characterization -/

/-- The recursion for the exponential sums: `S_0(θ) = λ_0` and
`S_{n+1}(θ) = (1 - λ_{n+1}) S_n(θ) + λ_{n+1} exp (-i (n + 1) θ)`. -/
theorem expSum_recursion (lam : ℕ → ℝ) (θ : ℝ) :
    expSum lam θ 0 = lam 0 ∧ ∀ n : ℕ, expSum lam θ (n + 1)
      = (1 - lam (n + 1)) * expSum lam θ n
        + lam (n + 1) * Complex.exp (-((n + 1 : ℕ) * θ * Complex.I)) := by
  exact HalpernHilbert.expSum_recursion lam θ

/-- **Theorem 1.1**, dimension at least two. Let `H` be a real Hilbert space of dimension at least two,
finite or infinite, and let `lam` be a sequence in `[0, 1]` that is not identically zero. Then `lam` is
acceptable in `H` if and only if `S_n(θ) → 0` for each `θ ∈ (0, 2π)`. No uniformity in `θ` is required. -/
theorem acceptable_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hdim : 2 ≤ Module.rank ℝ H) {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Set.Icc 0 1)
    (hne : ∃ n, lam n ≠ 0) :
    Acceptable H lam ↔ ∀ θ ∈ Set.Ioo 0 (2 * Real.pi), Tendsto (expSum lam θ) atTop (𝓝 0) := by
  exact HalpernHilbert.acceptable_iff hdim hlam hne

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
  exact HalpernHilbert.halpern_converges_nearest (fun n => (hlam n).1) (fun n => (hlam n).2) hne hS
    hC hconv hmaps hlip hfix hu hx0 hx

/-- **Theorem 1.1**, the real line. A sequence in `(0, 1)` is acceptable in `ℝ` if and only if
`∑ λ_n = ∞` and `S_n(π) → 0`. -/
theorem acceptable_real_iff {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Set.Ioo 0 1) :
    Acceptable ℝ lam ↔ ¬ Summable lam ∧ Tendsto (expSum lam Real.pi) atTop (𝓝 0) := by
  exact HalpernHilbert.acceptable_real_iff hlam

/-- **Corollary 1.2.** Let `e₁, e₂` be orthonormal in the Hilbert space `H`. A sequence in `[0, 1]` is
acceptable in `H` if and only if, for every `θ ∈ (0, 2π)`, all Halpern iterations of the projection onto the
plane of `e₁, e₂` followed by the rotation by `θ` converge to `0`, the only fixed point of this map. -/
theorem acceptable_iff_rotations {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {e₁ e₂ : H} (h11 : ‖e₁‖ = 1) (h22 : ‖e₂‖ = 1) (h12 : inner ℝ e₁ e₂ = (0 : ℝ))
    {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Set.Icc 0 1) :
    Acceptable H lam ↔ ∀ θ ∈ Set.Ioo 0 (2 * Real.pi), ∀ (u : H) (x : ℕ → H),
      IsHalpern lam (rotMap e₁ e₂ θ) u x → Tendsto x atTop (𝓝 0) := by
  exact HalpernHilbert.acceptable_iff_rotations h11 h22 h12 (fun n => (hlam n).1) fun n => (hlam n).2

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
  exact HalpernHilbert.known_conditions (fun n => (hlam n).1) (fun n => (hlam n).2) h0 hs

/-- **Proposition 4.2.** Suzuki's necessary condition says that for all `m ≥ 2` and `r < m` the total weight of
the indices congruent to `r` modulo `m` tends to `1 / m`. For a sequence in `[0, 1]` that is not identically
zero it holds if and only if `S_n(θ) → 0` for all `θ = 2 π q` with `q` rational and `0 < q < 1`. Suzuki's own
formulation contains an additional term `∏_{j ≤ n} (1 - λ_j)`, which tends to `0` in both cases. -/
theorem suzuki_iff_rational {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Set.Icc 0 1) (hne : ∃ n, lam n ≠ 0) :
    (∀ m, 2 ≤ m → ∀ r < m, Tendsto (residue lam m r) atTop (𝓝 (1 / m))) ↔
      ∀ q : ℚ, 0 < q → q < 1 → Tendsto (expSum lam (2 * Real.pi * q)) atTop (𝓝 0) := by
  exact HalpernHilbert.suzuki_iff_rational (fun n => (hlam n).1) (fun n => (hlam n).2) hne

/-! ### Perturbations of `1 / (n + 2)` -/

/-- **Proposition 4.3**, first part. Let `|e_n| ≤ c < 1`, let the averages of `(e_n)` tend to `0`, and let
`λ_n = (1 + e_n) / (n + 2)`. For `θ ∈ (0, 2π)` the difference between `S_n(θ)` and the average of the numbers
`e_k exp (-i k θ)`, `k ≤ n`, tends to `0`. -/
theorem perturb_expSum {c : ℝ} (hc1 : c < 1) {e : ℕ → ℝ} (he : ∀ n, |e n| ≤ c)
    (hmean : Tendsto (expMean e 0) atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Tendsto (fun n => expSum (fun n => (1 + e n) / ((n : ℝ) + 2)) θ n - expMean e θ n) atTop (𝓝 0) := by
  exact HalpernHilbert.perturb_expSum hc1 he hmean hθ

/-- **Proposition 4.3**, second part. Under the same assumptions, in dimension at least two, the sequence
`(1 + e_n) / (n + 2)` is acceptable if and only if the averages of `e_k exp (-i k θ)` tend to `0` for every
`θ ∈ (0, 2π)`. -/
theorem perturb_acceptable_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hdim : 2 ≤ Module.rank ℝ H) {c : ℝ} (hc1 : c < 1) {e : ℕ → ℝ}
    (he : ∀ n, |e n| ≤ c) (hmean : Tendsto (expMean e 0) atTop (𝓝 0)) :
    Acceptable H (fun n => (1 + e n) / ((n : ℝ) + 2)) ↔
      ∀ θ ∈ Set.Ioo 0 (2 * Real.pi), Tendsto (expMean e θ) atTop (𝓝 0) := by
  exact HalpernHilbert.perturb_acceptable_iff hdim hc1 he hmean

/-! ### Examples -/

/-- **Corollary 4.4 (i).** For the Thue-Morse sequence `(t_n)` and `0 < c < 1`, the sequence
`(1 + c t_n) / (n + 2)` is acceptable in dimension at least two, but the total variation of its weights does not
tend to `0`. The sufficient condition in `known_conditions` is therefore not necessary. -/
theorem thueMorse_acceptable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hdim : 2 ≤ Module.rank ℝ H) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Acceptable H (fun n => (1 + c * tm n) / ((n : ℝ) + 2)) ∧
    ¬ Tendsto (weightVar fun n => (1 + c * tm n) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  exact HalpernHilbert.thueMorse_acceptable hdim hc0 hc1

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
  exact HalpernHilbert.cosine_not_acceptable hdim hc0 hc1 hφ

/-- **Corollary 4.4**, last assertion. If `φ / 2π` is irrational, the sequence `(1 + c cos (n φ)) / (n + 2)` of
`cosine_not_acceptable` satisfies Suzuki's condition, which is therefore not sufficient. -/
theorem cosine_suzuki {c φ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hφ : φ ∈ Set.Ioo 0 (2 * Real.pi))
    (hirr : Irrational (φ / (2 * Real.pi))) : ∀ m, 2 ≤ m → ∀ r < m,
      Tendsto (residue (fun n => (1 + c * Real.cos (n * φ)) / ((n : ℝ) + 2)) m r) atTop
        (𝓝 (1 / m)) := by
  exact HalpernHilbert.cosine_suzuki hc0 hc1 hφ hirr

end HalpernHilbert.Main
