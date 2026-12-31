module

public import Mathlib

@[expose] public section

/-!
# Definitions for the parameter sequences of the Halpern iteration

These are the definitions used in `HilbertChallenge.lean`, copied verbatim. Comparator checks that the two copies are
the same constants.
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
