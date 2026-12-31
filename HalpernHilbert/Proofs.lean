module

public import HalpernHilbert.Defs

@[expose] public section

/-!
# Parameter sequences of the Halpern iteration in Hilbert spaces

Formalization of B. Dumitru, *The parameter sequences for which the Halpern iteration converges in
Hilbert spaces*.

| Paper | Lean |
|---|---|
| Theorem 1.1, `dim H ≥ 2` | `acceptable_iff` |
| Theorem 1.1, limit is the fixed point nearest to the anchor | `halpern_converges_nearest` |
| Theorem 1.1, `H = ℝ` | `acceptable_real_iff` |
| Corollary 1.2 | `acceptable_iff_rotations` |
| Proposition 4.1 | `known_conditions` |
| Proposition 4.2 | `suzuki_iff_rational` |
| Proposition 4.3 | `perturb_expSum`, `perturb_acceptable_iff` |
| Corollary 4.4 (i) | `thueMorse_acceptable` |
| Corollary 4.4 (iii) | `cosine_not_acceptable`, `cosine_suzuki` |

Corollary 4.4 (ii) on random signs is not formalized.

`herglotz` is Herglotz's theorem for real even sequences. Limits along subsequences in the paper are
replaced by limits along ultrafilters.
-/

open Filter Topology MeasureTheory Finset
open scoped RealInnerProductSpace ComplexConjugate

namespace HalpernHilbert

/-- The circle `ℝ / 2πℤ`. -/
abbrev Circ := AddCircle (2 * Real.pi)

instance factTwoPi : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-! ### Herglotz's theorem for real even sequences -/

lemma re_fourier_sub (s t : ℤ) (x : Circ) :
    (AddCircle.fourier (s - t) x).re
      = (AddCircle.fourier s x).re * (AddCircle.fourier t x).re + (AddCircle.fourier s x).im * (AddCircle.fourier t x).im := by
  rw [sub_eq_add_neg, AddCircle.fourier_add, AddCircle.fourier_neg, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Fejer means of the Fourier series with coefficients `r`. -/
noncomputable def fejer (r : ℤ → ℝ) (N : ℕ) (x : Circ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ s ∈ range N, ∑ t ∈ range N, r ((s : ℤ) - t) * (AddCircle.fourier ((s : ℤ) - t) x).re

lemma fejer_nonneg {r : ℤ → ℝ}
    (hpos : ∀ (N : ℕ) (c : ℕ → ℝ),
      0 ≤ ∑ s ∈ range N, ∑ t ∈ range N, c s * c t * r ((s : ℤ) - t)) (N : ℕ) (x : Circ) :
    0 ≤ fejer r N x := by
  unfold fejer
  refine mul_nonneg (by positivity) ?_
  have h1 := hpos N fun s => (AddCircle.fourier (s : ℤ) x).re
  have h2 := hpos N fun s => (AddCircle.fourier (s : ℤ) x).im
  have h3 := add_nonneg h1 h2
  rw [← sum_add_distrib] at h3
  refine h3.trans_eq (sum_congr rfl fun s _ => ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [re_fourier_sub]; ring

lemma continuous_fejer (r : ℤ → ℝ) (N : ℕ) : Continuous (fejer r N) := by
  unfold fejer
  refine continuous_const.mul (continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
    continuous_const.mul (Complex.continuous_re.comp (AddCircle.fourier _).continuous))

lemma fejer_ofReal {r : ℤ → ℝ} (heven : ∀ s, r (-s) = r s) (N : ℕ) (x : Circ) :
    (fejer r N x : ℂ)
      = (N : ℂ)⁻¹ * ∑ s ∈ range N, ∑ t ∈ range N, (r ((s : ℤ) - t) : ℂ) * AddCircle.fourier ((s : ℤ) - t) x := by
  unfold fejer
  push_cast
  congr 1
  have hswap : ∑ s ∈ range N, ∑ t ∈ range N, (r ((s : ℤ) - t) : ℂ) * AddCircle.fourier ((s : ℤ) - t) x
      = ∑ s ∈ range N, ∑ t ∈ range N, (r ((s : ℤ) - t) : ℂ) * conj (AddCircle.fourier ((s : ℤ) - t) x) := by
    rw [sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    rw [← AddCircle.fourier_neg, neg_sub, ← heven, neg_sub]
  have h2 : ∑ s ∈ range N, ∑ t ∈ range N, (r ((s : ℤ) - t) : ℂ) * ((AddCircle.fourier ((s : ℤ) - t) x).re : ℂ)
      = (1 / 2) * (∑ s ∈ range N, ∑ t ∈ range N, (r ((s : ℤ) - t) : ℂ) * AddCircle.fourier ((s : ℤ) - t) x
        + ∑ s ∈ range N, ∑ t ∈ range N, (r ((s : ℤ) - t) : ℂ) * conj (AddCircle.fourier ((s : ℤ) - t) x)) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [Complex.re_eq_add_conj]; ring
  rw [h2, ← hswap]; ring

lemma integral_fourier_mul (m n : ℤ) :
    ∫ x : Circ, AddCircle.fourier (-m) x * AddCircle.fourier n x ∂AddCircle.haarAddCircle = if n = m then 1 else 0 := by
  have h := congrFun (AddCircle.fourierCoeff_fourier (T := 2 * Real.pi) n) m
  rw [AddCircle.fourierCoeff] at h
  simp only [smul_eq_mul] at h
  rw [h, Pi.single_apply]
  simp only [eq_comm]

lemma integral_fejer {r : ℤ → ℝ} (heven : ∀ s, r (-s) = r s) (N : ℕ) (m : ℤ) :
    ∫ x : Circ, (fejer r N x : ℂ) * AddCircle.fourier (-m) x ∂AddCircle.haarAddCircle
      = (N : ℂ)⁻¹ * (∑ s ∈ range N, ∑ t ∈ range N, if (s : ℤ) - t = m then (1 : ℂ) else 0) * r m := by
  have hint : ∀ n : ℤ, Integrable (fun x : Circ => (r n : ℂ) * (AddCircle.fourier (-m) x * AddCircle.fourier n x))
      AddCircle.haarAddCircle := fun n =>
    (continuous_const.mul ((AddCircle.fourier (-m)).continuous.mul (AddCircle.fourier n).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : ∀ x : Circ, (fejer r N x : ℂ) * AddCircle.fourier (-m) x
      = (N : ℂ)⁻¹ * ∑ s ∈ range N, ∑ t ∈ range N,
        (r ((s : ℤ) - t) : ℂ) * (AddCircle.fourier (-m) x * AddCircle.fourier ((s : ℤ) - t) x) := by
    intro x
    rw [fejer_ofReal heven, mul_assoc, sum_mul]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun t _ => by ring
  simp_rw [h1]
  rw [integral_const_mul, integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => hint _]
  rw [mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ fun t _ => hint _, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [integral_const_mul, integral_fourier_mul]
  split_ifs with h
  · rw [h]; ring
  · simp

lemma count_bounds (N : ℕ) (m : ℤ) :
    (N : ℝ) - |(m : ℝ)| ≤ ∑ s ∈ range N, ∑ t ∈ range N, (if (s : ℤ) - t = m then (1 : ℝ) else 0) ∧
      ∑ s ∈ range N, ∑ t ∈ range N, (if (s : ℤ) - t = m then (1 : ℝ) else 0) ≤ N := by
  have hle1 : ∀ s ∈ range N, ∑ t ∈ range N, (if (s : ℤ) - t = m then (1 : ℝ) else 0) ≤ 1 := by
    intro s _
    rw [sum_boole]
    have : #{t ∈ range N | (s : ℤ) - (t : ℕ) = m} ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      simp only [mem_filter] at ha hb
      omega
    exact_mod_cast this
  constructor
  · -- the good indices
    have h1 : ∑ s ∈ range N, (if m ≤ s ∧ (s : ℤ) - m < N then (1 : ℝ) else 0)
        ≤ ∑ s ∈ range N, ∑ t ∈ range N, (if (s : ℤ) - t = m then (1 : ℝ) else 0) := by
      refine sum_le_sum fun s hs => ?_
      split_ifs with h
      · have hmem : ((s : ℤ) - m).toNat ∈ range N := by rw [mem_range]; omega
        have := single_le_sum (f := fun t : ℕ => if (s : ℤ) - t = m then (1 : ℝ) else 0)
          (fun t _ => by positivity) hmem
        refine le_trans ?_ this
        rw [ite_eq_left (by omega)]
      · exact sum_nonneg fun t _ => by positivity
    refine le_trans ?_ h1
    rw [sum_boole]
    have h2 : N ≤ #{s ∈ range N | m ≤ (s : ℕ) ∧ ((s : ℕ) : ℤ) - m < N} + m.natAbs := by
      have h3 := card_filter_add_card_filter_not (s := range N)
        (fun s : ℕ => m ≤ (s : ℕ) ∧ ((s : ℕ) : ℤ) - m < N)
      rw [card_range] at h3
      have h4 : #{s ∈ range N | ¬ (m ≤ (s : ℕ) ∧ ((s : ℕ) : ℤ) - m < N)} ≤ m.natAbs := by
        rcases le_total 0 m with hm | hm
        · refine (card_le_card (t := range m.natAbs) fun s hs => ?_).trans (card_range _).le
          simp only [mem_filter, mem_range] at hs ⊢
          omega
        · refine (card_le_card (t := Ico (N - m.natAbs) N) fun s hs => ?_).trans
            (by rw [Nat.card_Ico]; omega)
          simp only [mem_filter, mem_range, mem_Ico] at hs ⊢
          omega
      omega
    have h5 : (N : ℝ) ≤ (#{s ∈ range N | m ≤ (s : ℕ) ∧ ((s : ℕ) : ℤ) - m < N} : ℝ) + (m.natAbs : ℝ) := by
      exact_mod_cast h2
    have h6 : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    linarith
  · refine (sum_le_sum hle1).trans ?_
    simp

theorem herglotz {r : ℤ → ℝ} (heven : ∀ s, r (-s) = r s)
    (hpos : ∀ (N : ℕ) (c : ℕ → ℝ),
      0 ≤ ∑ s ∈ range N, ∑ t ∈ range N, c s * c t * r ((s : ℤ) - t)) :
    ∃ μ : Measure Circ, IsFiniteMeasure μ ∧ ∀ m : ℤ, ∫ x, (AddCircle.fourier m x).re ∂μ = r m := by
  have hr0 : 0 ≤ r 0 := by simpa using hpos 1 fun _ => 1
  -- the density of the approximating measures
  let f : ℕ → Circ → NNReal := fun N x => (fejer r N x).toNNReal
  have hfm : ∀ N, Measurable (f N) := fun N => ((continuous_fejer r N).measurable).real_toNNReal
  have hint : ∀ (N : ℕ) (m : ℤ),
      ∫ x, (AddCircle.fourier (-m) x : ℂ) ∂(AddCircle.haarAddCircle.withDensity fun x => (f N x : ENNReal))
        = (N : ℂ)⁻¹ * (∑ s ∈ range N, ∑ t ∈ range N, if (s : ℤ) - t = m then (1 : ℂ) else 0) * r m := by
    intro N m
    rw [integral_withDensity_eq_integral_smul (hfm N), ← integral_fejer heven]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [f, NNReal.smul_def, Real.coe_toNNReal _ (fejer_nonneg hpos N x)]
    exact Complex.real_smul
  have hfin : ∀ N, IsFiniteMeasure
      (AddCircle.haarAddCircle.withDensity fun x => (f N x : ENNReal) : Measure Circ) := by
    intro N
    refine isFiniteMeasure_withDensity_ofReal (f := fejer r N) ?_
    exact ((continuous_fejer r N).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).2
  let ν : ℕ → FiniteMeasure Circ := fun N => ⟨_, hfin N⟩
  have hcoe : ∀ N, ((ν N : FiniteMeasure Circ) : Measure Circ)
      = AddCircle.haarAddCircle.withDensity fun x => (f N x : ENNReal) := fun N => rfl
  have hcount : ∀ N m, (∑ s ∈ range N, ∑ t ∈ range N, if (s : ℤ) - t = m then (1 : ℂ) else 0)
      = ((∑ s ∈ range N, ∑ t ∈ range N, if (s : ℤ) - t = m then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    intro N m; push_cast
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by split_ifs <;> simp
  have hre : ∀ (N : ℕ) (m : ℤ), ∫ x, (AddCircle.fourier (-m) x : ℂ).re ∂(ν N : Measure Circ)
        = (N : ℝ)⁻¹ * (∑ s ∈ range N, ∑ t ∈ range N, if (s : ℤ) - t = m then (1 : ℝ) else 0) * r m := by
    intro N m
    have h1 := hint N m
    rw [← hcoe, hcount] at h1
    have h2 : Integrable (fun x : Circ => (AddCircle.fourier (-m) x : ℂ)) (ν N : Measure Circ) :=
      (AddCircle.fourier (-m)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h3 := integral_re h2
    simp only [RCLike.re_eq_complex_re] at h3
    rw [h3, h1, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hmass : ∀ N, 1 ≤ N → (ν N).mass = (r 0).toNNReal := by
    intro N hN
    have h1 := hre N 0
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have h2 : (∑ s ∈ range N, ∑ t ∈ range N, if (s : ℤ) - t = 0 then (1 : ℝ) else 0) = N := by
      have := count_bounds N 0
      simp only [Int.cast_zero, abs_zero, sub_zero] at this
      exact le_antisymm this.2 this.1
    rw [h2, inv_mul_cancel₀ hN', one_mul] at h1
    simp only [neg_zero, AddCircle.fourier_zero, Complex.one_re, integral_const, smul_eq_mul, mul_one] at h1
    rw [← NNReal.coe_inj, Real.coe_toNNReal _ hr0, ← h1]
    rfl
  -- a limit point
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨μ, -, hμ⟩ := (isCompact_setOfPred_finiteMeasure_eq_of_compactSpace (E := Circ)
    (r 0).toNNReal).ultrafilter_le_nhds' (U.map ν) (by
      refine hU ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact hmass N hN)
  have hμ' : Tendsto ν U (𝓝 μ) := hμ
  refine ⟨(μ : Measure Circ), inferInstance, fun m => ?_⟩
  let g : BoundedContinuousFunction Circ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (AddCircle.fourier (-(-m)) x : ℂ).re, Complex.continuous_re.comp (AddCircle.fourier _).continuous⟩
  have h1 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hμ') g
  have h2 : Tendsto (fun N => ∫ x, g x ∂(ν N : Measure Circ)) atTop (𝓝 (r (-m))) := by
    have h3 : ∀ N, ∫ x, g x ∂(ν N : Measure Circ)
        = (N : ℝ)⁻¹ * (∑ s ∈ range N, ∑ t ∈ range N, if (s : ℤ) - t = -m then (1 : ℝ) else 0)
          * r (-m) := fun N => hre N (-m)
    simp_rw [h3]
    have h4 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
        (∑ s ∈ range N, ∑ t ∈ range N, if (s : ℤ) - t = -m then (1 : ℝ) else 0)) atTop (𝓝 1) := by
      have h5 : Tendsto (fun N : ℕ => 1 - |((-m : ℤ) : ℝ)| * (N : ℝ)⁻¹) atTop (𝓝 (1 - |((-m : ℤ) : ℝ)| * 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_nhds_zero_nat.const_mul _)
      rw [mul_zero, sub_zero] at h5
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h5 tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hN' : (0 : ℝ) < N := by exact_mod_cast hN
        have := (count_bounds N (-m)).1
        rw [← sub_nonneg] at this ⊢
        have h6 := mul_nonneg (inv_nonneg.2 hN'.le) this
        have h7 : (N : ℝ)⁻¹ * N = 1 := inv_mul_cancel₀ hN'.ne'
        nlinarith
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hN' : (0 : ℝ) < N := by exact_mod_cast hN
        have := mul_le_mul_of_nonneg_left (count_bounds N (-m)).2 (inv_nonneg.2 hN'.le)
        rwa [inv_mul_cancel₀ hN'.ne'] at this
    simpa using h4.mul_const (r (-m))
  have h3 := tendsto_nhds_unique h1 (h2.mono_left hU)
  rw [heven] at h3
  rw [← h3]
  simp [g]

section

/-- The trigonometric polynomial with real coefficients `c`. -/
noncomputable def hat (c : ℤ →₀ ℝ) (x : Circ) : ℂ :=
  Finsupp.linearCombination ℝ (fun s : ℤ => (AddCircle.fourier s x : ℂ)) c

lemma hat_eq (c : ℤ →₀ ℝ) (x : Circ) : hat c x = ∑ s ∈ c.support, (c s : ℂ) * AddCircle.fourier s x := by
  simp [hat, Finsupp.linearCombination_apply, Finsupp.sum]

lemma continuous_hat (c : ℤ →₀ ℝ) : Continuous (hat c) := by
  have : hat c = fun x => ∑ s ∈ c.support, (c s : ℂ) * AddCircle.fourier s x := funext (hat_eq c)
  rw [this]
  exact continuous_finsetSum _ fun s _ => continuous_const.mul (AddCircle.fourier s).continuous

lemma hat_sub (c d : ℤ →₀ ℝ) (x : Circ) : hat (c - d) x = hat c x - hat d x := by
  simp [hat, map_sub]

lemma normSq_hat (c : ℤ →₀ ℝ) (x : Circ) :
    ‖hat c x‖ ^ 2 = ∑ s ∈ c.support, ∑ t ∈ c.support, c s * c t * (AddCircle.fourier (s - t) x : ℂ).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hat_eq, Complex.re_sum, Complex.im_sum,
    sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [re_fourier_sub]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma integral_normSq_hat {r : ℤ → ℝ} {μ : Measure Circ} [IsFiniteMeasure μ]
    (hμ : ∀ m : ℤ, ∫ x, (AddCircle.fourier m x : ℂ).re ∂μ = r m) (c : ℤ →₀ ℝ) :
    ∫ x, ‖hat c x‖ ^ 2 ∂μ = ∑ s ∈ c.support, ∑ t ∈ c.support, c s * c t * r (s - t) := by
  have hint : ∀ (a : ℝ) (n : ℤ), Integrable (fun x : Circ => a * (AddCircle.fourier n x : ℂ).re) μ := fun a n =>
    (continuous_const.mul (Complex.continuous_re.comp (AddCircle.fourier n).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [normSq_hat]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => hint _ _]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ fun t _ => hint _ _]
  refine sum_congr rfl fun t _ => ?_
  rw [integral_const_mul, hμ]

/-- Cesaro coefficients. -/
noncomputable def cesaro (N : ℕ) : ℤ →₀ ℝ :=
  ∑ j ∈ range (N + 1), Finsupp.single (j : ℤ) ((N + 1 : ℝ)⁻¹)

lemma fourier_natCast_eq (j : ℕ) (x : Circ) :
    (AddCircle.fourier (j : ℤ) x : ℂ) = (AddCircle.fourier 1 x : ℂ) ^ j := by
  induction j with
  | zero => simp
  | succ n ih => rw [pow_succ, ← ih]; push_cast; rw [AddCircle.fourier_add]

lemma AddCircle.fourier_one_injective {x y : Circ} (h : (AddCircle.fourier 1 x : ℂ) = AddCircle.fourier 1 y) : x = y := by
  rw [AddCircle.fourier_one, AddCircle.fourier_one] at h
  exact AddCircle.injective_toCircle (by positivity) (Subtype.ext h)

lemma hat_cesaro (N : ℕ) (x : Circ) :
    hat (cesaro N) x = (N + 1 : ℂ)⁻¹ * ∑ j ∈ range (N + 1), (AddCircle.fourier 1 x : ℂ) ^ j := by
  unfold hat cesaro
  rw [map_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Finsupp.linearCombination_single, Complex.real_smul]
  push_cast
  congr 1
  exact fourier_natCast_eq j x

lemma norm_fourier_one (x : Circ) : ‖(AddCircle.fourier 1 x : ℂ)‖ = 1 := by
  rw [AddCircle.fourier_apply]; exact Circle.norm_coe _

lemma norm_fourier_apply (n : ℤ) (x : Circ) : ‖(AddCircle.fourier n x : ℂ)‖ = 1 := by
  rw [AddCircle.fourier_apply]; exact Circle.norm_coe _

lemma AddCircle.fourier_one_ne_one {x : Circ} (hx : x ≠ 0) : (AddCircle.fourier 1 x : ℂ) ≠ 1 := by
  intro h
  apply hx
  exact AddCircle.fourier_one_injective (h.trans (AddCircle.fourier_eval_zero 1).symm)

lemma hat_cesaro_bound (N : ℕ) (x : Circ) : ‖hat (cesaro N) x‖ ≤ 1 := by
  rw [hat_cesaro, norm_mul, norm_inv]
  have h1 : ‖∑ j ∈ range (N + 1), (AddCircle.fourier 1 x : ℂ) ^ j‖ ≤ N + 1 := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_pow, norm_fourier_one]
    simp
  have h2 : ‖(N + 1 : ℂ)‖ = N + 1 := by
    have := Complex.norm_natCast (N + 1)
    push_cast at this; exact this
  rw [h2]
  have h3 : (0 : ℝ) < N + 1 := by positivity
  calc (N + 1 : ℝ)⁻¹ * _ ≤ (N + 1 : ℝ)⁻¹ * (N + 1) := by gcongr
    _ = 1 := inv_mul_cancel₀ h3.ne'

lemma hat_cesaro_zero (N : ℕ) : hat (cesaro N) 0 = 1 := by
  rw [hat_cesaro, AddCircle.fourier_eval_zero]
  have h3 : (N + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  simp [h3]

lemma hat_cesaro_tendsto {x : Circ} (hx : x ≠ 0) :
    Tendsto (fun N => hat (cesaro N) x) atTop (𝓝 0) := by
  have hne := sub_ne_zero.2 (AddCircle.fourier_one_ne_one hx)
  have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹ * (2 / ‖(AddCircle.fourier 1 x : ℂ) - 1‖)) atTop
      (𝓝 (0 * (2 / ‖(AddCircle.fourier 1 x : ℂ) - 1‖))) := by
    refine Tendsto.mul_const _ ?_
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  rw [zero_mul] at h1
  refine squeeze_zero_norm (fun N => ?_) h1
  rw [hat_cesaro, geom_sum_eq (AddCircle.fourier_one_ne_one hx), norm_mul, norm_inv, norm_div]
  have h2 : ‖(N + 1 : ℂ)‖ = N + 1 := by
    have := Complex.norm_natCast (N + 1)
    push_cast at this; exact this
  rw [h2]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, norm_fourier_one]; norm_num

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Families of coefficients that concentrate at `0` have the same limit `Q` in `H`. -/
theorem exists_mean (M : ℤ → H) {r : ℤ → ℝ} (heven : ∀ s, r (-s) = r s)
    (hdom : ∀ c : ℤ →₀ ℝ, ‖Finsupp.linearCombination ℝ M c‖ ^ 2
      ≤ ∑ s ∈ c.support, ∑ t ∈ c.support, c s * c t * r (s - t))
    (Z : Set Circ) (hZ : (∀ x, x ≠ 0 → x ∈ Z) ∨ (r 2 = r 0 ∧ ((Real.pi : ℝ) : Circ) ∈ Z)) :
    ∃ Q : H, ∀ c : ℕ → ℤ →₀ ℝ, (∀ᶠ k in atTop, ∀ x, ‖hat (c k) x‖ ≤ 1) →
      (∀ᶠ k in atTop, hat (c k) 0 = 1) →
      (∀ x ∈ Z, Tendsto (fun k => hat (c k) x) atTop (𝓝 0)) →
      Tendsto (fun k => Finsupp.linearCombination ℝ M (c k)) atTop (𝓝 Q) := by
  classical
  -- the spectral measure
  have hpos : ∀ (N : ℕ) (c : ℕ → ℝ),
      0 ≤ ∑ s ∈ range N, ∑ t ∈ range N, c s * c t * r ((s : ℤ) - t) := by
    intro N c
    let d : ℤ →₀ ℝ := Finsupp.onFinset ((range N).image fun s : ℕ => (s : ℤ))
      (fun z => if 0 ≤ z ∧ z < N then c z.toNat else 0) (by
        intro z hz
        have : 0 ≤ z ∧ z < N := by
          by_contra h; simp [h] at hz
        rw [mem_image]
        exact ⟨z.toNat, by rw [mem_range]; omega, by omega⟩)
    have hd := (sq_nonneg _).trans (hdom d)
    have hsub : d.support ⊆ (range N).image fun s : ℕ => (s : ℤ) := Finsupp.support_onFinset_subset
    have h1 : ∑ s ∈ d.support, ∑ t ∈ d.support, d s * d t * r (s - t)
        = ∑ s ∈ (range N).image (fun s : ℕ => (s : ℤ)),
            ∑ t ∈ (range N).image (fun s : ℕ => (s : ℤ)), d s * d t * r (s - t) := by
      rw [sum_subset hsub fun s _ hs => ?_]
      · refine sum_congr rfl fun s _ => sum_subset hsub fun t _ ht => ?_
        rw [Finsupp.notMem_support_iff.1 ht]; ring
      · refine sum_eq_zero fun t _ => ?_
        rw [Finsupp.notMem_support_iff.1 hs]; ring
    rw [h1] at hd
    rw [sum_image (by intro a _ b _ h; exact Int.ofNat_inj.1 h)] at hd
    refine hd.trans_eq (sum_congr rfl fun s hs => ?_)
    rw [sum_image (by intro a _ b _ h; exact Int.ofNat_inj.1 h)]
    refine sum_congr rfl fun t ht => ?_
    have hs' := mem_range.1 hs
    have ht' := mem_range.1 ht
    have e1 : d (s : ℤ) = c s := by
      simp only [d, Finsupp.onFinset_apply]; rw [ite_eq_left (by omega)]; simp
    have e2 : d (t : ℤ) = c t := by
      simp only [d, Finsupp.onFinset_apply]; rw [ite_eq_left (by omega)]; simp
    rw [e1, e2]
  obtain ⟨μ, hμfin, hμ⟩ := herglotz heven hpos
  have hdom' : ∀ c : ℤ →₀ ℝ, ‖Finsupp.linearCombination ℝ M c‖ ^ 2 ≤ ∫ x, ‖hat c x‖ ^ 2 ∂μ :=
    fun c => (hdom c).trans_eq (integral_normSq_hat hμ c).symm
  -- the measure lives on `{0} ∪ Z`
  have hae : ∀ᵐ x ∂μ, x = 0 ∨ x ∈ Z := by
    rcases hZ with hZ | ⟨h2, hpi⟩
    · exact Eventually.of_forall fun x => or_iff_not_imp_left.2 (hZ x)
    · have hi : ∀ n : ℤ, Integrable (fun x : Circ => (AddCircle.fourier n x : ℂ).re) μ := fun n =>
        (Complex.continuous_re.comp (AddCircle.fourier n).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h3 : ∫ x, ((AddCircle.fourier 0 x : ℂ).re - (AddCircle.fourier 2 x : ℂ).re) ∂μ = 0 := by
        rw [integral_sub (hi 0) (hi 2), hμ, hμ, h2, sub_self]
      have h4 : ∀ x : Circ, 0 ≤ (AddCircle.fourier 0 x : ℂ).re - (AddCircle.fourier 2 x : ℂ).re := by
        intro x
        have h5 := (Complex.re_le_norm (AddCircle.fourier 2 x : ℂ)).trans_eq (norm_fourier_apply 2 x)
        rw [AddCircle.fourier_zero, Complex.one_re]; linarith
      have h5 := (integral_eq_zero_iff_of_nonneg h4 ((hi 0).sub (hi 2))).1 h3
      filter_upwards [h5] with x hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      right
      have h6 : (AddCircle.fourier 2 x : ℂ).re = 1 := by
        have : (AddCircle.fourier 0 x : ℂ).re - (AddCircle.fourier 2 x : ℂ).re = 0 := hx
        rw [AddCircle.fourier_zero, Complex.one_re] at this; linarith
      have h7 : (AddCircle.fourier 2 x : ℂ) = AddCircle.fourier 1 x * AddCircle.fourier 1 x := by
        rw [← AddCircle.fourier_add]; rfl
      have h8 := norm_fourier_one x
      have h9 := Complex.sq_norm (AddCircle.fourier 1 x : ℂ)
      rw [h8, Complex.normSq_apply] at h9
      rw [h7, Complex.mul_re] at h6
      have him : (AddCircle.fourier 1 x : ℂ).im = 0 := by nlinarith
      have hre : (AddCircle.fourier 1 x : ℂ).re = -1 := by
        have h10 : ((AddCircle.fourier 1 x : ℂ).re - 1) * ((AddCircle.fourier 1 x : ℂ).re + 1) = 0 := by nlinarith
        rcases mul_eq_zero.1 h10 with h | h
        · have h' : (AddCircle.fourier 1 x : ℂ).re = 1 := by linarith
          exact absurd (Complex.ext (h'.trans Complex.one_re.symm) (him.trans Complex.one_im.symm))
            (AddCircle.fourier_one_ne_one hx0)
        · linarith
      have h11 : (AddCircle.fourier 1 ((Real.pi : ℝ) : Circ) : ℂ) = -1 := by
        rw [AddCircle.fourier_coe_apply]
        have : (2 * Real.pi * Complex.I * (1 : ℤ) * (Real.pi : ℝ) / ((2 * Real.pi : ℝ) : ℂ) : ℂ)
            = Real.pi * Complex.I := by
          have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
          push_cast; field_simp
        rw [this, Complex.exp_pi_mul_I]
      have h12 : x = ((Real.pi : ℝ) : Circ) := by
        have h13 : (AddCircle.fourier 1 x : ℂ) = AddCircle.fourier 1 ((Real.pi : ℝ) : Circ) := by
          rw [h11]
          refine Complex.ext (hre.trans ?_) (him.trans ?_) <;> simp
        exact AddCircle.fourier_one_injective h13
      rw [h12]; exact hpi
  -- `L²` convergence
  let ind : Circ → ℂ := Set.indicator {0} fun _ => 1
  have hindm : Measurable ind := measurable_const.indicator (measurableSet_singleton _)
  have hind1 : ∀ x, ‖ind x‖ ≤ 1 := by
    intro x; by_cases hx : x = 0 <;> simp [ind, hx]
  let e : (ℤ →₀ ℝ) → ℝ := fun c => ∫ x, ‖hat c x - ind x‖ ^ 2 ∂μ
  have hbd : ∀ c : ℤ →₀ ℝ, (∀ x, ‖hat c x‖ ≤ 1) → ∀ x, ‖hat c x - ind x‖ ^ 2 ≤ 4 := by
    intro c hc x
    have := (norm_sub_le (hat c x) (ind x)).trans (add_le_add (hc x) (hind1 x))
    nlinarith [norm_nonneg (hat c x - ind x)]
  have hmeas : ∀ c, AEStronglyMeasurable (fun x => ‖hat c x - ind x‖ ^ 2) μ := fun c =>
    ((((continuous_hat c).measurable.sub hindm).norm).pow_const 2).aestronglyMeasurable
  have he : ∀ c : ℕ → ℤ →₀ ℝ, (∀ᶠ k in atTop, ∀ x, ‖hat (c k) x‖ ≤ 1) →
      (∀ᶠ k in atTop, hat (c k) 0 = 1) →
      (∀ x ∈ Z, Tendsto (fun k => hat (c k) x) atTop (𝓝 0)) →
      Tendsto (fun k => e (c k)) atTop (𝓝 0) := by
    intro c h1 h2 h3
    have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
      (F := fun k x => ‖hat (c k) x - ind x‖ ^ 2) (f := fun _ => 0) (fun _ => 4)
      (Eventually.of_forall fun k => hmeas _)
      (by
        filter_upwards [h1] with k hk
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_of_nonneg (by positivity)]
        exact hbd _ hk x)
      (integrable_const _) (by
        filter_upwards [hae] with x hx
        by_cases hx0 : x = 0
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [h2] with k hk
          simp [ind, hx0, hk]
        · have h4 := h3 x (hx.resolve_left hx0)
          have h5 : ind x = 0 := by simp [ind, hx0]
          have h6 := (h4.norm).pow 2
          simpa [h5] using h6)
    simpa using this
  have hdist : ∀ c d : ℤ →₀ ℝ, (∀ x, ‖hat c x‖ ≤ 1) → (∀ x, ‖hat d x‖ ≤ 1) →
      ‖Finsupp.linearCombination ℝ M c - Finsupp.linearCombination ℝ M d‖ ^ 2
        ≤ 2 * e c + 2 * e d := by
    intro c d hc hd
    have hi : ∀ c : ℤ →₀ ℝ, (∀ x, ‖hat c x‖ ≤ 1) → Integrable (fun x => ‖hat c x - ind x‖ ^ 2) μ :=
      fun c hc => (integrable_const (4 : ℝ)).mono' (hmeas c) (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity)]; exact hbd c hc x)
    rw [← map_sub]
    refine (hdom' _).trans ?_
    simp only [e]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi c hc).const_mul 2) ((hi d hd).const_mul 2)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
      (((hi c hc).const_mul 2).add ((hi d hd).const_mul 2)) (Eventually.of_forall fun x => ?_)
    have h1 : ‖hat (c - d) x‖ ≤ ‖hat c x - ind x‖ + ‖hat d x - ind x‖ := by
      rw [hat_sub]
      have := norm_sub_le (hat c x - ind x) (hat d x - ind x)
      simpa using this
    have h2 := norm_nonneg (hat (c - d) x)
    show ‖hat (c - d) x‖ ^ 2 ≤ 2 * ‖hat c x - ind x‖ ^ 2 + 2 * ‖hat d x - ind x‖ ^ 2
    nlinarith [sq_nonneg (‖hat c x - ind x‖ - ‖hat d x - ind x‖)]
  -- the reference family
  have hces : Tendsto (fun N => e (cesaro N)) atTop (𝓝 0) := by
    have h0 : ∀ x : Circ, x ≠ 0 → Tendsto (fun k => hat (cesaro k) x) atTop (𝓝 0) :=
      fun x hx => hat_cesaro_tendsto hx
    have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
      (F := fun k x => ‖hat (cesaro k) x - ind x‖ ^ 2) (f := fun _ => 0) (fun _ => 4)
      (Eventually.of_forall fun k => hmeas _)
      (Eventually.of_forall fun k => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hbd _ (hat_cesaro_bound k) x)
      (integrable_const _) (Eventually.of_forall fun x => by
        by_cases hx0 : x = 0
        · refine tendsto_const_nhds.congr fun k => ?_
          simp [ind, hx0, hat_cesaro_zero]
        · have h5 : ind x = 0 := by simp [ind, hx0]
          have h6 := ((h0 x hx0).norm).pow 2
          simpa [h5] using h6)
    simpa using this
  have hcau : CauchySeq fun N => Finsupp.linearCombination ℝ M (cesaro N) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hces.eventually (gt_mem_nhds
      (show (0 : ℝ) < ε ^ 2 / 4 by positivity)))
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hdist _ _ (hat_cesaro_bound n) (hat_cesaro_bound N)
    have h2 := hN n hn
    have h3 := hN N le_rfl
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)
  obtain ⟨Q, hQ⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨Q, fun c h1 h2 h3 => ?_⟩
  have h4 := he c h1 h2 h3
  have h5 : Tendsto (fun k => Finsupp.linearCombination ℝ M (c k)
      - Finsupp.linearCombination ℝ M (cesaro k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h6 : Tendsto (fun k => Real.sqrt (2 * e (c k) + 2 * e (cesaro k))) atTop (𝓝 0) := by
      have := ((h4.const_mul 2).add (hces.const_mul 2)).sqrt
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ h6
    filter_upwards [h1] with k hk
    exact Real.le_sqrt_of_sq_le (hdist _ _ hk (hat_cesaro_bound k))
  simpa using h5.add hQ

end

section

section Basic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The situation in the sufficiency proof after translating the fixed point to `0`. -/
structure Setup (lam : ℕ → ℝ) (C : Set H) (T : H → H) (u : H) (x : ℕ → H) (R : ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ lam n
  le_one : ∀ n, lam n ≤ 1
  closed : IsClosed C
  convex : Convex ℝ C
  maps : Set.MapsTo T C C
  lip : ∀ y ∈ C, ∀ z ∈ C, ‖T y - T z‖ ≤ ‖y - z‖
  zero : (0 : H) ∈ C
  T0 : T 0 = 0
  uC : u ∈ C
  x0 : x 0 ∈ C
  hx : IsHalpern lam T u x
  uR : ‖u‖ ≤ R
  xR : ‖x 0‖ ≤ R

namespace Setup

variable {lam : ℕ → ℝ} {C : Set H} {T : H → H} {u : H} {x : ℕ → H} {R : ℝ}

lemma mem (S : Setup lam C T u x R) (n : ℕ) : x n ∈ C := by
  induction n with
  | zero => exact S.x0
  | succ n ih =>
    rw [S.hx n]
    exact S.convex S.uC (S.maps ih) (S.nonneg n) (by linarith [S.le_one n]) (by ring)

lemma R_nonneg (S : Setup lam C T u x R) : 0 ≤ R := (norm_nonneg _).trans S.uR

lemma T_le (S : Setup lam C T u x R) {y : H} (hy : y ∈ C) : ‖T y‖ ≤ ‖y‖ := by
  simpa [S.T0] using S.lip y hy 0 S.zero

lemma norm_step (S : Setup lam C T u x R) (n : ℕ) :
    ‖x (n + 1)‖ ≤ lam n * R + (1 - lam n) * ‖x n‖ := by
  rw [S.hx n]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (S.nonneg n),
    Real.norm_of_nonneg (by linarith [S.le_one n])]
  have h1 := mul_le_mul_of_nonneg_left S.uR (S.nonneg n)
  have h2 := mul_le_mul_of_nonneg_left (S.T_le (S.mem n))
    (show (0 : ℝ) ≤ 1 - lam n by linarith [S.le_one n])
  linarith

lemma norm_le (S : Setup lam C T u x R) (n : ℕ) : ‖x n‖ ≤ R := by
  induction n with
  | zero => exact S.xR
  | succ n ih =>
    have h1 := S.norm_step n
    have h2 := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 1 - lam n by linarith [S.le_one n])
    linarith

lemma sq_step (S : Setup lam C T u x R) (n : ℕ) :
    ‖x (n + 1)‖ ^ 2 ≤ ‖x n‖ ^ 2 + R ^ 2 * lam n := by
  have h1 := S.norm_step n
  have h2 := S.nonneg n
  have h3 := S.le_one n
  have h4 := norm_nonneg (x n)
  have h5 := S.R_nonneg
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h7 : (lam n * R + (1 - lam n) * ‖x n‖) ^ 2
      ≤ lam n * R ^ 2 + (1 - lam n) * ‖x n‖ ^ 2 := by
    have : 0 ≤ lam n * (1 - lam n) * (R - ‖x n‖) ^ 2 :=
      mul_nonneg (mul_nonneg h2 (by linarith)) (sq_nonneg _)
    nlinarith
  have h8 : 0 ≤ lam n * ‖x n‖ ^ 2 := by positivity
  linarith

lemma dist_T (S : Setup lam C T u x R) (n : ℕ) : ‖x (n + 1) - T (x n)‖ ≤ 2 * R * lam n := by
  have h1 : x (n + 1) - T (x n) = lam n • (u - T (x n)) := by rw [S.hx n]; module
  rw [h1, norm_smul, Real.norm_of_nonneg (S.nonneg n)]
  have h2 := norm_sub_le u (T (x n))
  have h3 := (S.T_le (S.mem n)).trans (S.norm_le n)
  nlinarith [S.nonneg n, S.uR]

lemma point_step (S : Setup lam C T u x R) {q : H} (hq : q ∈ C) (hqR : ‖q‖ ≤ R) (n : ℕ) :
    ‖x (n + 1) - T q‖ ^ 2 ≤ ‖x n - q‖ ^ 2 + 12 * R ^ 2 * lam n := by
  have h1 : ‖x (n + 1) - T q‖ ≤ ‖x n - q‖ + 2 * R * lam n := by
    have := norm_add_le (x (n + 1) - T (x n)) (T (x n) - T q)
    rw [sub_add_sub_cancel] at this
    linarith [S.dist_T n, S.lip _ (S.mem n) _ hq]
  have h2 : ‖x n - q‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith [S.norm_le n])
  have h3 := S.nonneg n
  have h4 := S.le_one n
  have h5 := S.R_nonneg
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h7 : ‖x n - q‖ * (R * lam n) ≤ 2 * R * (R * lam n) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have h8 : R ^ 2 * lam n * lam n ≤ R ^ 2 * lam n * 1 :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  nlinarith

lemma pair_step (S : Setup lam C T u x R) (n m : ℕ) :
    ‖x (n + 1) - x (m + 1)‖ ^ 2 ≤ ‖x n - x m‖ ^ 2 + 16 * R ^ 2 * (lam n + lam m) := by
  have h1 : ‖x (n + 1) - x (m + 1)‖ ≤ ‖x n - x m‖ + 2 * R * (lam n + lam m) := by
    have e : x (n + 1) - x (m + 1)
        = (x (n + 1) - T (x n)) + (T (x n) - T (x m)) - (x (m + 1) - T (x m)) := by abel
    rw [e]
    have := norm_sub_le ((x (n + 1) - T (x n)) + (T (x n) - T (x m))) (x (m + 1) - T (x m))
    have := norm_add_le (x (n + 1) - T (x n)) (T (x n) - T (x m))
    linarith [S.dist_T n, S.dist_T m, S.lip _ (S.mem n) _ (S.mem m)]
  have h2 : ‖x n - x m‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith [S.norm_le n, S.norm_le m])
  have h3 : 0 ≤ lam n + lam m := add_nonneg (S.nonneg n) (S.nonneg m)
  have h4 : lam n + lam m ≤ 2 := by linarith [S.le_one n, S.le_one m]
  have h5 := S.R_nonneg
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h7 : ‖x n - x m‖ * (R * (lam n + lam m)) ≤ 2 * R * (R * (lam n + lam m)) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have h8 : R ^ 2 * (lam n + lam m) * (lam n + lam m) ≤ R ^ 2 * (lam n + lam m) * 2 :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  nlinarith

lemma rec_step (S : Setup lam C T u x R) (n : ℕ) :
    ‖x (n + 1)‖ ^ 2 ≤ (1 - lam n) * ‖x n‖ ^ 2 + lam n * (2 * inner ℝ u (x (n + 1))) := by
  have h2 := S.nonneg n
  have h3 := S.le_one n
  have h1 : ‖x (n + 1)‖ ^ 2 ≤ ‖(1 - lam n) • T (x n)‖ ^ 2 + 2 * inner ℝ (lam n • u) (x (n + 1)) := by
    have e : (1 - lam n) • T (x n) = x (n + 1) - lam n • u := by rw [S.hx n]; module
    rw [e, norm_sub_sq_real, real_inner_comm]
    nlinarith [sq_nonneg ‖lam n • u‖]
  rw [inner_smul_left, norm_smul, Real.norm_of_nonneg (by linarith), mul_pow] at h1
  simp only [conj_trivial] at h1
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (S.T_le (S.mem n)) 2
  have h5 : (1 - lam n) ^ 2 * ‖T (x n)‖ ^ 2 ≤ (1 - lam n) * ‖x n‖ ^ 2 := by
    have : (1 - lam n) ^ 2 ≤ 1 - lam n := by nlinarith
    calc (1 - lam n) ^ 2 * ‖T (x n)‖ ^ 2 ≤ (1 - lam n) * ‖T (x n)‖ ^ 2 := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by linarith)
  linarith

end Setup

end Basic

/-! ### Limits along an ultrafilter -/

lemma exists_lim {ι : Type*} (U : Ultrafilter ι) {f : ι → ℝ} {B : ℝ} (hf : ∀ i, |f i| ≤ B) :
    ∃ L, Tendsto f U (𝓝 L) := by
  obtain ⟨L, -, hL⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds' (U.map f)
    (by
      change f ⁻¹' _ ∈ (U : Filter ι)
      exact univ_mem' fun i => abs_le.1 (hf i))
  exact ⟨L, hL⟩

lemma exists_weak_lim {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} (U : Ultrafilter ι) {y : ι → H} {R : ℝ} (hy : ∀ i, ‖y i‖ ≤ R) :
    ∃ M : H, ‖M‖ ≤ R ∧ ∀ v, Tendsto (fun i => inner ℝ (y i) v) U (𝓝 (inner ℝ M v)) := by
  have hb : ∀ v i, |inner ℝ (y i) v| ≤ R * ‖v‖ := fun v i =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hy i) (norm_nonneg _))
  choose φ hφ using fun v => exists_lim U (hb v)
  have hR : 0 ≤ R := by
    obtain ⟨i⟩ : Nonempty ι := U.neBot.nonempty
    exact (norm_nonneg _).trans (hy i)
  let ψ : H →ₗ[ℝ] ℝ :=
    { toFun := φ
      map_add' := fun v w => tendsto_nhds_unique (hφ (v + w)) (by
        simpa only [inner_add_right] using (hφ v).add (hφ w))
      map_smul' := fun c v => tendsto_nhds_unique (hφ (c • v)) (by
        simpa only [inner_smul_right, RingHom.id_apply, smul_eq_mul] using (hφ v).const_mul c) }
  have hψ : ∀ v, ‖ψ v‖ ≤ R * ‖v‖ := fun v =>
    le_of_tendsto (hφ v).abs (Eventually.of_forall (hb v))
  let Ψ : H →L[ℝ] ℝ := ψ.mkContinuous R hψ
  refine ⟨(InnerProductSpace.toDual ℝ H).symm Ψ, ?_, fun v => ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ hR _
  · rw [InnerProductSpace.toDual_symm_apply]
    exact hφ v

/-! ### Weighted averages over blocks -/

/-- Blocks `[a k, b k)` with probability weights whose maximum tends to `0`. -/
structure Avg (a b : ℕ → ℕ) (al : ℕ → ℕ → ℝ) (ε : ℕ → ℝ) : Prop where
  ha : ∀ k, k ≤ a k
  hab : ∀ k, a k ≤ b k
  nonneg : ∀ k j, 0 ≤ al k j
  sum_one : ∀ k, ∑ j ∈ Ico (a k) (b k), al k j = 1
  le : ∀ k, ∀ j ∈ Ico (a k) (b k), al k j ≤ ε k
  lim : Tendsto ε atTop (𝓝 0)

/-- The average of `f` over block `k`. -/
def av (a b : ℕ → ℕ) (al : ℕ → ℕ → ℝ) (k : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Ico (a k) (b k), al k j * f j

section Avg

variable {a b : ℕ → ℕ} {al : ℕ → ℕ → ℝ} {ε : ℕ → ℝ}

lemma av_add (k : ℕ) (f g : ℕ → ℝ) :
    av a b al k (fun j => f j + g j) = av a b al k f + av a b al k g := by
  simp only [av, mul_add, sum_add_distrib]

lemma av_sub (k : ℕ) (f g : ℕ → ℝ) :
    av a b al k (fun j => f j - g j) = av a b al k f - av a b al k g := by
  simp only [av, mul_sub, sum_sub_distrib]

lemma av_const_mul (k : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    av a b al k (fun j => c * f j) = c * av a b al k f := by
  simp only [av, mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma av_sum {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → ℕ → ℝ) :
    av a b al k (fun j => ∑ i ∈ s, f i j) = ∑ i ∈ s, av a b al k (f i) := by
  simp only [av, mul_sum]
  exact sum_comm

namespace Avg

lemma av_const (V : Avg a b al ε) (k : ℕ) (c : ℝ) : av a b al k (fun _ => c) = c := by
  simp only [av]; rw [← sum_mul, V.sum_one, one_mul]

lemma av_mono (V : Avg a b al ε) (k : ℕ) {f g : ℕ → ℝ} (h : ∀ j ∈ Ico (a k) (b k), f j ≤ g j) :
    av a b al k f ≤ av a b al k g :=
  sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j hj) (V.nonneg k j)

lemma abs_av_le (V : Avg a b al ε) (k : ℕ) {f : ℕ → ℝ} {B : ℝ}
    (h : ∀ j ∈ Ico (a k) (b k), |f j| ≤ B) : |av a b al k f| ≤ B := by
  rw [abs_le]
  constructor
  · rw [← V.av_const k (-B)]; exact V.av_mono k fun j hj => (abs_le.1 (h j hj)).1
  · rw [← V.av_const k B]; exact V.av_mono k fun j hj => (abs_le.1 (h j hj)).2

lemma eps_nonneg (V : Avg a b al ε) (k : ℕ) : 0 ≤ ε k := by
  have : (Ico (a k) (b k)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have := V.sum_one k
    rw [h] at this; simp at this
  obtain ⟨j, hj⟩ := this
  exact (V.nonneg k j).trans (V.le k j hj)

/-- Averages of `f` and of its shift agree in the limit. -/
lemma shift (V : Avg a b al ε) {f : ℕ → ℝ} {B G : ℝ} (hf : ∀ j, |f j| ≤ B) {g : ℕ → ℝ}
    (hg : ∀ k, ∑ j ∈ Ico (a k) (b k), g j ≤ G)
    (hfg : ∀ᶠ k in atTop, ∀ j ∈ Ico (a k) (b k), f (j + 1) - f j ≤ g j) 
    (hg0 : ∀ j, 0 ≤ g j) :
    Tendsto (fun k => av a b al k (fun j => f (j + 1) - f j)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => ε k * (2 * G + 2 * B)) atTop (𝓝 0) := by
    simpa using V.lim.mul_const (2 * G + 2 * B)
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hfg] with k hk
  rw [Real.norm_eq_abs]
  have h2 : |av a b al k (fun j => f (j + 1) - f j)|
      ≤ ∑ j ∈ Ico (a k) (b k), ε k * |f (j + 1) - f j| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rw [abs_mul, abs_of_nonneg (V.nonneg k j)]
    exact mul_le_mul_of_nonneg_right (V.le k j hj) (abs_nonneg _)
  refine h2.trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (V.eps_nonneg k)
  have h3 : ∑ j ∈ Ico (a k) (b k), |f (j + 1) - f j|
      ≤ ∑ j ∈ Ico (a k) (b k), (2 * g j - (f (j + 1) - f j)) := by
    refine sum_le_sum fun j hj => ?_
    have := hk j hj
    have := hg0 j
    rw [abs_le]; constructor <;> linarith
  refine h3.trans ?_
  rw [sum_sub_distrib, ← mul_sum, sum_Ico_sub f (V.hab k)]
  have := hg k
  have := abs_le.1 (hf (a k))
  have := abs_le.1 (hf (b k))
  linarith

end Avg

end Avg

end

section

/-- The iterate with (possibly negative) offset `s`, seen from the index `j + 1`. -/
def off {α : Type*} (x : ℕ → α) (s : ℤ) (j : ℕ) : α := x ((j : ℤ) + 1 + s).toNat

lemma off_succ {α : Type*} (x : ℕ → α) (s : ℤ) (j : ℕ) : off x s (j + 1) = off x (s + 1) j := by
  unfold off; congr 2; push_cast; ring

lemma off_zero {α : Type*} (x : ℕ → α) (j : ℕ) : off x 0 j = x (j + 1) := by
  unfold off; congr 1

lemma off_neg_one {α : Type*} (x : ℕ → α) (j : ℕ) : off x (-1) j = x j := by
  unfold off; congr 1; omega

lemma sum_off_le {lam : ℕ → ℝ} (h0 : ∀ n, 0 ≤ lam n) (h1 : ∀ n, lam n ≤ 1) {a b : ℕ} (hab : a ≤ b)
    (s : ℤ) : ∑ j ∈ Ico a b, off lam s j ≤ ∑ j ∈ Ico a b, off lam 0 j + |(s : ℝ)| := by
  have hstep : ∀ s : ℤ, |∑ j ∈ Ico a b, off lam (s + 1) j - ∑ j ∈ Ico a b, off lam s j| ≤ 1 := by
    intro s
    have e : ∑ j ∈ Ico a b, off lam (s + 1) j - ∑ j ∈ Ico a b, off lam s j
        = off lam s b - off lam s a := by
      rw [← sum_sub_distrib, ← sum_Ico_sub (off lam s) hab]
      exact sum_congr rfl fun j _ => by rw [off_succ]
    rw [e, abs_le]
    have := h0 ((b : ℤ) + 1 + s).toNat
    have := h1 ((b : ℤ) + 1 + s).toNat
    have := h0 ((a : ℤ) + 1 + s).toNat
    have := h1 ((a : ℤ) + 1 + s).toNat
    unfold off
    constructor <;> linarith
  have key : |∑ j ∈ Ico a b, off lam s j - ∑ j ∈ Ico a b, off lam 0 j| ≤ |(s : ℝ)| := by
    induction s using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have h2 := hstep i
      have h3 : |((i : ℤ) : ℝ)| = i := by simp
      have h4 : |(((i : ℤ) + 1 : ℤ) : ℝ)| = i + 1 := by
        push_cast; exact abs_of_nonneg (by positivity)
      rw [h3] at ih; rw [h4]
      rw [abs_le] at *; constructor <;> linarith [h2.1, h2.2, ih.1, ih.2]
    | pred i ih =>
      have h2 := hstep (-(i : ℤ) - 1)
      rw [sub_add_cancel] at h2
      have h3 : |((-(i : ℤ) : ℤ) : ℝ)| = i := by simp
      have h4 : |((-(i : ℤ) - 1 : ℤ) : ℝ)| = i + 1 := by
        push_cast; rw [abs_of_nonpos (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])]; ring
      rw [h3] at ih; rw [h4]
      rw [abs_le] at *; constructor <;> linarith [h2.1, h2.2, ih.1, ih.2]
  linarith [(abs_le.1 key).2]

/-- Cutting a block at a prescribed mass. -/
lemma exists_cut {a b : ℕ} {al : ℕ → ℝ} {ε : ℝ} (hab : a ≤ b) (hε : 0 ≤ ε)
    (h1 : ∑ j ∈ Ico a b, al j = 1) (h2 : ∀ j ∈ Ico a b, al j ≤ ε) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ t ≤ ∑ j ∈ Ico a c, al j ∧ ∑ j ∈ Ico a c, al j ≤ t + ε := by
  classical
  have hex : ∃ c, a ≤ c ∧ t ≤ ∑ j ∈ Ico a c, al j := ⟨b, hab, by rw [h1]; exact ht1⟩
  obtain ⟨hc1, hc2⟩ := Nat.find_spec hex
  have hcb : Nat.find hex ≤ b := Nat.find_min' hex ⟨hab, by rw [h1]; exact ht1⟩
  refine ⟨Nat.find hex, hc1, hcb, hc2, ?_⟩
  rcases hc1.eq_or_lt with h | h
  · rw [← h]; simp; linarith
  · obtain ⟨c, hc⟩ : ∃ c, Nat.find hex = c + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hac : a ≤ c := by omega
    have h3 := Nat.find_min hex (m := c) (by omega)
    push Not at h3
    have h4 := h3 hac
    rw [hc, sum_Ico_succ_top hac]
    linarith [h2 c (mem_Ico.2 ⟨hac, by omega⟩)]

/-- The telescoping argument on `[0,1]`. -/
lemma telescope {P P' f : ℝ → ℝ} {η : ℝ}
    (h : ∀ t t', 0 ≤ t → t < t' → t' ≤ 1 →
      (t' - t) * (f t - η) ≤ P t' - P t ∧ P t' - P t ≤ (t' - t) * (f t' + η))
    (h' : ∀ t t', 0 ≤ t → t < t' → t' ≤ 1 →
      (t' - t) * (f t - η) ≤ P' t' - P' t ∧ P' t' - P' t ≤ (t' - t) * (f t' + η)) :
    (P 1 - P 0) - (P' 1 - P' 0) ≤ 2 * η := by
  have key : ∀ N : ℕ, (P 1 - P 0) - (P' 1 - P' 0) ≤ (f 1 - f 0) * (1 / ((N : ℝ) + 1)) + 2 * η := by
    intro N
    have hN : (0 : ℝ) < N + 1 := by positivity
    have hsum : ∀ g : ℝ → ℝ, g 1 - g 0
        = ∑ i ∈ range (N + 1), (g (((i + 1 : ℕ) : ℝ) / (N + 1)) - g ((i : ℝ) / (N + 1))) := by
      intro g
      rw [sum_range_sub fun i : ℕ => g ((i : ℝ) / (N + 1))]
      push_cast
      rw [div_self hN.ne', zero_div]
    rw [hsum P, hsum P', hsum f, ← sum_sub_distrib, sum_mul]
    have h2 : (2 * η : ℝ) = ∑ i ∈ range (N + 1), 2 * η * (1 / ((N : ℝ) + 1)) := by
      rw [sum_const, card_range, nsmul_eq_mul]; push_cast; field_simp
    rw [h2, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hi' : (i : ℝ) + 1 ≤ N + 1 := by exact_mod_cast mem_range.1 hi
    have e1 : ((i + 1 : ℕ) : ℝ) / (N + 1) - (i : ℝ) / (N + 1) = 1 / (N + 1) := by
      push_cast; field_simp; ring
    have h3 : (0 : ℝ) ≤ (i : ℝ) / (N + 1) := by positivity
    have h4 : (i : ℝ) / (N + 1) < ((i + 1 : ℕ) : ℝ) / (N + 1) := by
      have : (0 : ℝ) < 1 / (N + 1) := by positivity
      linarith
    have h5 : ((i + 1 : ℕ) : ℝ) / (N + 1) ≤ 1 := by
      rw [div_le_one hN]; push_cast; exact hi'
    have h6 := (h _ _ h3 h4 h5).2
    have h7 := (h' _ _ h3 h4 h5).1
    rw [e1] at h6 h7
    linarith
  have hlim : Tendsto (fun N : ℕ => (f 1 - f 0) * (1 / ((N : ℝ) + 1)) + 2 * η) atTop
      (𝓝 ((f 1 - f 0) * 0 + 2 * η)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _).add_const _
  rw [mul_zero, zero_add] at hlim
  exact ge_of_tendsto' hlim key

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {lam : ℕ → ℝ} {C : Set H} {T : H → H} {u : H} {x : ℕ → H} {R : ℝ}

theorem block_limit (S : Setup lam C T u x R) {a b : ℕ → ℕ} {al : ℕ → ℕ → ℝ} {ε : ℕ → ℝ}
    (V : Avg a b al ε) {δ A : ℝ} {e e' : ℕ → ℝ} (hlam : Tendsto lam atTop (𝓝 0))
    (hsum : ∀ k, ∑ j ∈ Ico (a k) (b k), lam j ≤ 2 * δ)
    (he : Tendsto e atTop (𝓝 0)) (hup : ∀ k n, a k ≤ n → ‖x n‖ ^ 2 ≤ A + e k)
    (hlow : ∀ k, A - e k ≤ ‖x (b k)‖ ^ 2) (he' : Tendsto e' atTop (𝓝 0))
    (hanchor : ∀ k, A / 2 - e' k ≤ av a b al k fun j => inner ℝ u (x (j + 1)))
    (Z : Set Circ) (hZ : (∀ y, y ≠ 0 → y ∈ Z) ∨
      (Tendsto (fun n => x (n + 2) - x n) atTop (𝓝 0) ∧ ((Real.pi : ℝ) : Circ) ∈ Z))
    (hcoef : ∀ c d : ℕ → ℕ, (∀ᶠ k in atTop, a k ≤ c k ∧ c k ≤ d k ∧ d k ≤ b k) → ∀ y ∈ Z,
      Tendsto (fun k => ∑ j ∈ Ico (c k) (d k), (al k j : ℂ) * AddCircle.fourier (-(j : ℤ)) y) atTop (𝓝 0)) :
    ∃ m ∈ C, ‖m‖ ≤ R ∧ ‖T m - m‖ ^ 2 ≤ 68 * R ^ 2 * δ ∧ A / 2 ≤ inner ℝ u m := by
  classical
  have hR := S.R_nonneg
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hYR : ∀ s j, ‖off x s j‖ ≤ R := fun s j => S.norm_le _
  have hinner : ∀ v w : H, ‖v‖ ≤ R → ‖w‖ ≤ R → |inner ℝ v w| ≤ R * R := fun v w hv hw =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hv hw (norm_nonneg _) hR)
  -- offsets are eventually harmless
  have hoff : ∀ s : ℤ, ∀ᶠ k in atTop, ∀ j ∈ Ico (a k) (b k), 0 ≤ (j : ℤ) + 1 + s := by
    intro s
    filter_upwards [eventually_ge_atTop s.natAbs] with k hk j hj
    have := V.ha k
    have := (mem_Ico.1 hj).1
    omega
  have hoffs : ∀ {s : ℤ} {j : ℕ}, 0 ≤ (j : ℤ) + 1 + s →
      ((j : ℤ) + 1 + (s + 1)).toNat = ((j : ℤ) + 1 + s).toNat + 1 := by intros; omega
  -- averages of the parameters
  have hlamav : ∀ s, Tendsto (fun k => av a b al k (off lam s)) atTop (𝓝 0) := by
    intro s
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlam.eventually (gt_mem_nhds (half_pos hr)))
    refine ⟨N + s.natAbs, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero]
    refine (V.abs_av_le k (B := r / 2) fun j hj => ?_).trans_lt (by linarith)
    have := V.ha k
    have := (mem_Ico.1 hj).1
    have h1 := hN ((j : ℤ) + 1 + s).toNat (by omega)
    unfold off
    rw [abs_of_nonneg (S.nonneg _)]
    exact h1.le
  have hsumoff : ∀ s k, ∑ j ∈ Ico (a k) (b k), off lam s j ≤ 2 * δ + 1 + |(s : ℝ)| := by
    intro s k
    refine (sum_off_le S.nonneg S.le_one (V.hab k) s).trans ?_
    have h1 := sum_off_le S.nonneg S.le_one (V.hab k) 0
    have h2 : ∑ j ∈ Ico (a k) (b k), off lam 0 j ≤ 2 * δ + 1 := by
      have e1 : ∑ j ∈ Ico (a k) (b k), off lam 0 j - ∑ j ∈ Ico (a k) (b k), lam j
          = lam (b k) - lam (a k) := by
        rw [← sum_sub_distrib, ← sum_Ico_sub lam (V.hab k)]
        exact sum_congr rfl fun j _ => by rw [off_zero]
      linarith [hsum k, S.le_one (b k), S.nonneg (a k)]
    linarith
  -- weak limits of the block averages
  have hMex : ∀ s : ℤ, ∃ M : H, ‖M‖ ≤ R ∧ ∀ v,
      Tendsto (fun k => av a b al k fun j => inner ℝ (off x s j) v) U (𝓝 (inner ℝ M v)) := by
    intro s
    obtain ⟨M, hM1, hM2⟩ := exists_weak_lim U
      (y := fun k => ∑ j ∈ Ico (a k) (b k), al k j • off x s j) (R := R) (by
        intro k
        refine (norm_sum_le _ _).trans ?_
        rw [← V.av_const k R]
        refine sum_le_sum fun j hj => ?_
        rw [norm_smul, Real.norm_of_nonneg (V.nonneg k j)]
        exact mul_le_mul_of_nonneg_left (hYR s j) (V.nonneg k j))
    refine ⟨M, hM1, fun v => (hM2 v).congr fun k => ?_⟩
    simp only [av, sum_inner, inner_smul_left, conj_trivial]
  choose M hMR hM using hMex
  have hρex : ∀ s t : ℤ, ∃ L, Tendsto (fun k => av a b al k fun j => inner ℝ (off x s j) (off x t j))
      U (𝓝 L) := fun s t =>
    exists_lim U fun k => V.abs_av_le k fun j _ => hinner _ _ (hYR s j) (hYR t j)
  choose ρ hρ using hρex
  -- stationarity
  have hstat1 : ∀ s, Tendsto (fun k => av a b al k fun j => ‖off x (s + 1) j‖ ^ 2 - ‖off x s j‖ ^ 2)
      atTop (𝓝 0) := by
    intro s
    have := V.shift (f := fun j => ‖off x s j‖ ^ 2) (B := R ^ 2) (g := fun j => R ^ 2 * off lam s j)
      (G := R ^ 2 * (2 * δ + 1 + |(s : ℝ)|))
      (fun j => by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hYR s j) 2)
      (fun k => by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hsumoff s k) (by positivity))
      (by
        filter_upwards [hoff s] with k hk j hj
        rw [off_succ]
        unfold off
        rw [hoffs (hk j hj)]
        linarith [S.sq_step ((j : ℤ) + 1 + s).toNat])
      (fun j => mul_nonneg (by positivity) (S.nonneg _))
    simpa only [off_succ] using this
  have hstat2 : ∀ s t, Tendsto (fun k => av a b al k fun j =>
      ‖off x (s + 1) j - off x (t + 1) j‖ ^ 2 - ‖off x s j - off x t j‖ ^ 2) atTop (𝓝 0) := by
    intro s t
    have := V.shift (f := fun j => ‖off x s j - off x t j‖ ^ 2) (B := (2 * R) ^ 2)
      (g := fun j => 16 * R ^ 2 * (off lam s j + off lam t j))
      (G := 16 * R ^ 2 * ((2 * δ + 1 + |(s : ℝ)|) + (2 * δ + 1 + |(t : ℝ)|)))
      (fun j => by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith [hYR s j, hYR t j])) 2)
      (fun k => by
        rw [← mul_sum, sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (add_le_add (hsumoff s k) (hsumoff t k)) (by positivity))
      (by
        filter_upwards [hoff s, hoff t] with k hk hk' j hj
        rw [off_succ, off_succ]
        unfold off
        rw [hoffs (hk j hj), hoffs (hk' j hj)]
        linarith [S.pair_step ((j : ℤ) + 1 + s).toNat ((j : ℤ) + 1 + t).toNat])
      (fun j => mul_nonneg (by positivity) (add_nonneg (S.nonneg _) (S.nonneg _)))
    simpa only [off_succ] using this
  have hρstep : ∀ s t, ρ (s + 1) (t + 1) = ρ s t := by
    intro s t
    have h1 := (((hstat1 s).add (hstat1 t)).sub (hstat2 s t)).const_mul (1 / 2)
    have h2 := (hρ (s + 1) (t + 1)).sub (hρ s t)
    have h3 : ∀ k, 1 / 2 * (av a b al k (fun j => ‖off x (s + 1) j‖ ^ 2 - ‖off x s j‖ ^ 2)
        + av a b al k (fun j => ‖off x (t + 1) j‖ ^ 2 - ‖off x t j‖ ^ 2)
        - av a b al k (fun j => ‖off x (s + 1) j - off x (t + 1) j‖ ^ 2
          - ‖off x s j - off x t j‖ ^ 2))
        = av a b al k (fun j => inner ℝ (off x (s + 1) j) (off x (t + 1) j))
          - av a b al k (fun j => inner ℝ (off x s j) (off x t j)) := by
      intro k
      rw [← av_add, ← av_sub, ← av_const_mul, ← av_sub]
      congr 1; funext j
      rw [norm_sub_sq_real, norm_sub_sq_real]; ring
    simp only [h3, add_zero, sub_zero, mul_zero] at h1
    linarith [tendsto_nhds_unique h2 (h1.mono_left hU)]
  have hρdiag : ∀ s t c, ρ (s + c) (t + c) = ρ s t := by
    intro s t c
    induction c using Int.induction_on with
    | zero => simp
    | succ i ih => rw [← add_assoc, ← add_assoc, hρstep, ih]
    | pred i ih =>
      rw [← ih, ← hρstep]
      congr 1 <;> ring
  let r : ℤ → ℝ := fun s => ρ s 0
  have hρr : ∀ s t, ρ s t = r (s - t) := by
    intro s t
    have := hρdiag (s - t) 0 t
    simpa using this
  have hρsymm : ∀ s t, ρ s t = ρ t s := fun s t =>
    tendsto_nhds_unique (hρ s t) ((hρ t s).congr fun k => by
      congr 1; funext j; exact real_inner_comm _ _)
  have heven : ∀ s, r (-s) = r s := by
    intro s
    have h1 := hρr 0 s
    rw [zero_sub] at h1
    rw [← h1, hρsymm]
  have hnormav : ∀ s, Tendsto (fun k => av a b al k fun j => ‖off x s j‖ ^ 2) U (𝓝 (r 0)) := by
    intro s
    have h1 := hρ s s
    rw [hρr, sub_self] at h1
    refine h1.congr fun k => ?_
    congr 1; funext j; exact real_inner_self_eq_norm_sq _
  -- domination by the correlations
  have hdom : ∀ c : ℤ →₀ ℝ, ‖Finsupp.linearCombination ℝ M c‖ ^ 2
      ≤ ∑ s ∈ c.support, ∑ t ∈ c.support, c s * c t * r (s - t) := by
    intro c
    set W := Finsupp.linearCombination ℝ M c with hW
    have hWs : W = ∑ s ∈ c.support, c s • M s := by
      rw [hW, Finsupp.linearCombination_apply, Finsupp.sum]
    have h1 : Tendsto (fun k => av a b al k fun j => ‖∑ s ∈ c.support, c s • off x s j‖ ^ 2) U
        (𝓝 (∑ s ∈ c.support, ∑ t ∈ c.support, c s * c t * r (s - t))) := by
      have h2 : Tendsto (fun k => ∑ s ∈ c.support, ∑ t ∈ c.support, c s * c t *
          av a b al k fun j => inner ℝ (off x s j) (off x t j)) U
          (𝓝 (∑ s ∈ c.support, ∑ t ∈ c.support, c s * c t * r (s - t))) :=
        tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun t _ => by
          rw [← hρr]; exact (hρ s t).const_mul _
      refine h2.congr fun k => ?_
      have e1 : (fun j => ‖∑ s ∈ c.support, c s • off x s j‖ ^ 2)
          = fun j => ∑ s ∈ c.support, ∑ t ∈ c.support,
              c s * c t * inner ℝ (off x s j) (off x t j) := by
        funext j
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        refine sum_congr rfl fun s _ => ?_
        rw [inner_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [inner_smul_left, inner_smul_right, conj_trivial]; ring
      rw [e1, av_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [av_sum]
      exact sum_congr rfl fun t _ => (av_const_mul k _ _).symm
    have h3 : Tendsto (fun k => av a b al k fun j => inner ℝ (∑ s ∈ c.support, c s • off x s j) W) U
        (𝓝 (‖W‖ ^ 2)) := by
      have h4 : Tendsto (fun k => ∑ s ∈ c.support, c s *
          av a b al k fun j => inner ℝ (off x s j) W) U (𝓝 (∑ s ∈ c.support, c s * inner ℝ (M s) W)) :=
        tendsto_finsetSum _ fun s _ => (hM s W).const_mul _
      have e1 : ∑ s ∈ c.support, c s * inner ℝ (M s) W = ‖W‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        conv_rhs => rw [hWs, sum_inner]
        simp only [inner_smul_left, conj_trivial, ← hWs]
      rw [e1] at h4
      refine h4.congr fun k => ?_
      have e2 : (fun j => inner ℝ (∑ s ∈ c.support, c s • off x s j) W)
          = fun j => ∑ s ∈ c.support, c s * inner ℝ (off x s j) W := by
        funext j; rw [sum_inner]
        exact sum_congr rfl fun s _ => by rw [inner_smul_left, conj_trivial]
      rw [e2, av_sum]
      exact sum_congr rfl fun s _ => (av_const_mul k _ _).symm
    have h5 := h1.sub (h3.const_mul 2)
    have h6 : -‖W‖ ^ 2 ≤ (∑ s ∈ c.support, ∑ t ∈ c.support, c s * c t * r (s - t)) - 2 * ‖W‖ ^ 2 := by
      refine ge_of_tendsto' h5 fun k => ?_
      rw [← av_const_mul, ← av_sub, ← V.av_const k (-‖W‖ ^ 2)]
      refine V.av_mono k fun j _ => ?_
      have := sq_nonneg ‖(∑ s ∈ c.support, c s • off x s j) - W‖
      rw [norm_sub_sq_real] at this
      linarith
    linarith
  -- the vector `Q`
  have hZ' : (∀ y, y ≠ 0 → y ∈ Z) ∨ (r 2 = r 0 ∧ ((Real.pi : ℝ) : Circ) ∈ Z) := by
    rcases hZ with h | ⟨h1, h2⟩
    · exact Or.inl h
    refine Or.inr ⟨?_, h2⟩
    have h3 : Tendsto (fun k => av a b al k fun j => inner ℝ (off x 1 j - off x (-1) j) (off x (-1) j))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro s hs
      have hs' : 0 < s / (2 * (R + 1)) := by positivity
      obtain ⟨N, hN⟩ := eventually_atTop.1 (((tendsto_zero_iff_norm_tendsto_zero.1 h1)).eventually
        (gt_mem_nhds hs'))
      refine ⟨N, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero]
      refine (V.abs_av_le k (B := s / 2) fun j hj => ?_).trans_lt (by linarith)
      have h4 := hN j (hk.trans ((V.ha k).trans (mem_Ico.1 hj).1))
      have e1 : off x 1 j = x (j + 2) := by unfold off; congr 1
      rw [off_neg_one, e1]
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc ‖x (j + 2) - x j‖ * ‖x j‖ ≤ s / (2 * (R + 1)) * (R + 1) :=
            mul_le_mul h4.le (by linarith [S.norm_le j]) (norm_nonneg _) hs'.le
        _ = s / 2 := by field_simp
    have h4 := (hρ 1 (-1)).sub (hρ (-1) (-1))
    have h5 : ∀ k, av a b al k (fun j => inner ℝ (off x 1 j) (off x (-1) j))
        - av a b al k (fun j => inner ℝ (off x (-1) j) (off x (-1) j))
        = av a b al k fun j => inner ℝ (off x 1 j - off x (-1) j) (off x (-1) j) := by
      intro k
      rw [← av_sub]; congr 1; funext j; rw [inner_sub_left]
    simp only [h5] at h4
    have h6 := tendsto_nhds_unique h4 (h3.mono_left hU)
    rw [hρr, hρr] at h6
    norm_num at h6
    linarith
  obtain ⟨Q, hQ⟩ := exists_mean M heven hdom Z hZ'
  -- `M 0` belongs to `C`
  have hM0C : M 0 ∈ C := by
    obtain ⟨P, hPC, hP⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0, S.zero⟩
      S.closed.isComplete S.convex (M 0)
    have h1 := (norm_eq_iInf_iff_real_inner_le_zero S.convex hPC).1 hP
    have h2 := (hM 0 (M 0 - P))
    have h3 : inner ℝ (M 0) (M 0 - P) ≤ inner ℝ P (M 0 - P) := by
      refine le_of_tendsto' h2 fun k => ?_
      rw [← V.av_const k (inner ℝ P (M 0 - P))]
      refine V.av_mono k fun j _ => ?_
      have := h1 (off x 0 j) (S.mem _)
      rw [real_inner_comm, inner_sub_left] at this
      linarith
    have h4 : ‖M 0 - P‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left]; linarith
    have h5 : M 0 - P = 0 := by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 (sq_nonneg _))
      exact norm_eq_zero.1 this
    rw [sub_eq_zero.1 h5]; exact hPC
  -- almost fixed
  have hfix : ‖T (M 0) - M 0‖ ^ 2 ≤ 2 * (inner ℝ (M 0) (M 0) - inner ℝ (M 0) (M (-1))) := by
    have h1 := ((hnormav 0).sub ((hM 0 (T (M 0))).const_mul 2)).add_const (‖T (M 0)‖ ^ 2)
    have h2 := (((hnormav (-1)).sub ((hM (-1) (M 0)).const_mul 2)).add_const (‖M 0‖ ^ 2)).add
      (((hlamav (-1)).mono_left hU).const_mul (12 * R ^ 2))
    have h3 := le_of_tendsto_of_tendsto' h1 h2 fun k => by
      have h4 : av a b al k (fun j => ‖off x 0 j - T (M 0)‖ ^ 2)
          ≤ av a b al k (fun j => ‖off x (-1) j - M 0‖ ^ 2 + 12 * R ^ 2 * off lam (-1) j) :=
        V.av_mono k fun j _ => by
          rw [off_zero, off_neg_one, off_neg_one]
          exact S.point_step hM0C (hMR 0) j
      have e1 : (fun j => ‖off x 0 j - T (M 0)‖ ^ 2)
          = fun j => (‖off x 0 j‖ ^ 2 - 2 * inner ℝ (off x 0 j) (T (M 0))) + ‖T (M 0)‖ ^ 2 := by
        funext j; rw [norm_sub_sq_real]
      have e2 : (fun j => ‖off x (-1) j - M 0‖ ^ 2 + 12 * R ^ 2 * off lam (-1) j)
          = fun j => ((‖off x (-1) j‖ ^ 2 - 2 * inner ℝ (off x (-1) j) (M 0)) + ‖M 0‖ ^ 2)
            + 12 * R ^ 2 * off lam (-1) j := by
        funext j; rw [norm_sub_sq_real]
      rw [e1, e2, av_add, av_add, av_add, av_sub, av_sub, av_const_mul, av_const_mul, av_const_mul,
        V.av_const, V.av_const] at h4
      exact h4
    rw [norm_sub_sq_real, real_inner_comm (M 0) (T (M 0)), real_inner_comm (M (-1)) (M 0),
      real_inner_self_eq_norm_sq]
    linarith
  -- monotone correlations
  have hmono1 : ∀ (p : ℕ) (s : ℤ), inner ℝ (x p) (M s) + 1 / 2 * (‖x (p + 1)‖ ^ 2 - ‖x p‖ ^ 2)
      - 8 * R ^ 2 * lam p ≤ inner ℝ (x (p + 1)) (M (s + 1)) := by
    intro p s
    have h1 := ((hnormav (s + 1)).sub ((hM (s + 1) (x (p + 1))).const_mul 2)).add_const
      (‖x (p + 1)‖ ^ 2)
    have h2 := (((hnormav s).sub ((hM s (x p)).const_mul 2)).add_const (‖x p‖ ^ 2)).add
      ((((hlamav s).mono_left hU).add_const (lam p)).const_mul (16 * R ^ 2))
    have h3 := le_of_tendsto_of_tendsto h1 h2 (by
      filter_upwards [hU (hoff s)] with k hk
      have h4 : av a b al k (fun j => ‖off x (s + 1) j - x (p + 1)‖ ^ 2)
          ≤ av a b al k (fun j => ‖off x s j - x p‖ ^ 2 + 16 * R ^ 2 * (off lam s j + lam p)) :=
        V.av_mono k fun j hj => by
          unfold off
          rw [hoffs (hk j hj)]
          exact S.pair_step _ p
      have e1 : (fun j => ‖off x (s + 1) j - x (p + 1)‖ ^ 2)
          = fun j => (‖off x (s + 1) j‖ ^ 2 - 2 * inner ℝ (off x (s + 1) j) (x (p + 1)))
            + ‖x (p + 1)‖ ^ 2 := by
        funext j; rw [norm_sub_sq_real]
      have e2 : (fun j => ‖off x s j - x p‖ ^ 2 + 16 * R ^ 2 * (off lam s j + lam p))
          = fun j => ((‖off x s j‖ ^ 2 - 2 * inner ℝ (off x s j) (x p)) + ‖x p‖ ^ 2)
            + 16 * R ^ 2 * (off lam s j + lam p) := by
        funext j; rw [norm_sub_sq_real]
      rw [e1, e2, av_add, av_add, av_add, av_sub, av_sub, av_const_mul, av_const_mul, av_const_mul,
        av_add, V.av_const, V.av_const, V.av_const] at h4
      exact h4)
    rw [real_inner_comm (M s) (x p), real_inner_comm (M (s + 1)) (x (p + 1))]
    linarith
  have hmono2 : ∀ (p n : ℕ) (s : ℤ), inner ℝ (x p) (M s) + 1 / 2 * (‖x (p + n)‖ ^ 2 - ‖x p‖ ^ 2)
      - 8 * R ^ 2 * ∑ i ∈ Ico p (p + n), lam i ≤ inner ℝ (x (p + n)) (M (s + n)) := by
    intro p n s
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hmono1 (p + n) (s + n)
      rw [← add_assoc, sum_Ico_succ_top (by omega)]
      push_cast
      rw [← add_assoc]
      linarith
  have hsqsum : ∀ p n : ℕ, ‖x (p + n)‖ ^ 2 ≤ ‖x p‖ ^ 2 + R ^ 2 * ∑ i ∈ Ico p (p + n), lam i := by
    intro p n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := S.sq_step (p + n)
      rw [← add_assoc, sum_Ico_succ_top (by omega)]
      linarith
  have hmono : ∀ k p p', a k ≤ p → p ≤ p' → p' ≤ b k → ∀ s : ℤ,
      inner ℝ (x p) (M s) - (17 * R ^ 2 * δ + e k) ≤ inner ℝ (x p') (M (s + ((p' : ℤ) - p))) := by
    intro k p p' h1 h2 h3 s
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le h3
    have h4 := hmono2 p n s
    have h5 := hsqsum (p + n) n'
    rw [← hn'] at h5
    have h6 := hlow k
    have h7 := hup k p h1
    have h8 : ∑ i ∈ Ico p (p + n), lam i ≤ 2 * δ :=
      (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico h1 h3) fun i _ _ => S.nonneg i).trans (hsum k)
    have h9 : ∑ i ∈ Ico (p + n) (b k), lam i ≤ 2 * δ :=
      (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (h1.trans h2) le_rfl)
        fun i _ _ => S.nonneg i).trans (hsum k)
    have h10 := mul_le_mul_of_nonneg_left h8 (sq_nonneg R)
    have h11 := mul_le_mul_of_nonneg_left h9 (sq_nonneg R)
    have e1 : (s + (((p + n : ℕ) : ℤ) - p)) = s + n := by push_cast; ring
    rw [e1]
    linarith
  -- cutting the blocks
  have hcut : ∀ (k : ℕ) (t : ℝ), ∃ c, (0 ≤ t → t ≤ 1 → a k ≤ c ∧ c ≤ b k ∧
      t ≤ ∑ j ∈ Ico (a k) c, al k j ∧ ∑ j ∈ Ico (a k) c, al k j ≤ t + ε k) := by
    intro k t
    by_cases ht : 0 ≤ t ∧ t ≤ 1
    · obtain ⟨c, hc⟩ := exists_cut (V.hab k) (V.eps_nonneg k) (V.sum_one k) (V.le k) ht.1 ht.2
      exact ⟨c, fun _ _ => hc⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
  choose c hc using hcut
  have hmassle : ∀ k c d, a k ≤ c → c ≤ d → d ≤ b k → ∀ s,
      |∑ j ∈ Ico c d, al k j * inner ℝ (x (j + 1)) (M s)| ≤ (∑ j ∈ Ico c d, al k j) * (R * R) := by
    intro k c d _ _ _ s
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_of_nonneg (V.nonneg k j)]
    exact mul_le_mul_of_nonneg_left (hinner _ _ (S.norm_le _) (hMR s)) (V.nonneg k j)
  have hPex : ∀ (s : ℤ) (t : ℝ), ∃ L, 0 ≤ t → t ≤ 1 →
      Tendsto (fun k => ∑ j ∈ Ico (a k) (c k t), al k j * inner ℝ (x (j + 1)) (M s)) U (𝓝 L) := by
    intro s t
    by_cases ht : 0 ≤ t ∧ t ≤ 1
    · obtain ⟨L, hL⟩ := exists_lim U (f := fun k =>
        ∑ j ∈ Ico (a k) (c k t), al k j * inner ℝ (x (j + 1)) (M s)) (B := 1 * (R * R)) (by
          intro k
          obtain ⟨h1, h2, -, -⟩ := hc k t ht.1 ht.2
          refine (hmassle k _ _ le_rfl h1 h2 s).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← V.sum_one k]
          exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl h2) fun j _ _ => V.nonneg k j)
      exact ⟨L, fun _ _ => hL⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
  choose P hP using hPex
  have hfex : ∀ t : ℝ, ∃ L, Tendsto (fun k => inner ℝ (x (c k t)) Q) U (𝓝 L) := fun t =>
    exists_lim U (B := R * ‖Q‖) fun k =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (S.norm_le _) (norm_nonneg _))
  choose f hf using hfex
  -- the sandwich on a sub-block
  have hsand : ∀ (s : ℤ) (t t' : ℝ), 0 ≤ t → t < t' → t' ≤ 1 →
      (t' - t) * (f t - 17 * R ^ 2 * δ) ≤ P s t' - P s t ∧
        P s t' - P s t ≤ (t' - t) * (f t' + 17 * R ^ 2 * δ) := by
    intro s t t' ht0 htt' ht1
    have hd : 0 < t' - t := sub_pos.2 htt'
    let ms : ℕ → ℝ := fun k => ∑ j ∈ Ico (c k t) (c k t'), al k j
    have hεs : ∀ᶠ k in atTop, ε k < (t' - t) / 2 := V.lim.eventually (gt_mem_nhds (half_pos hd))
    have hprop : ∀ᶠ k in atTop, a k ≤ c k t ∧ c k t ≤ c k t' ∧ c k t' ≤ b k ∧
        |ms k - (t' - t)| ≤ ε k ∧ (t' - t) / 2 ≤ ms k := by
      filter_upwards [hεs] with k hk
      obtain ⟨h1, h2, h3, h4⟩ := hc k t ht0 (htt'.le.trans ht1)
      obtain ⟨h1', h2', h3', h4'⟩ := hc k t' (ht0.trans htt'.le) ht1
      have h5 : c k t ≤ c k t' := by
        by_contra hcon
        have h6 : ∑ j ∈ Ico (a k) (c k t'), al k j ≤ ∑ j ∈ Ico (a k) (c k t), al k j :=
          sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (not_le.1 hcon).le)
            fun j _ _ => V.nonneg k j
        linarith
      have h6 : ms k = ∑ j ∈ Ico (a k) (c k t'), al k j - ∑ j ∈ Ico (a k) (c k t), al k j := by
        rw [← sum_Ico_consecutive _ h1 h5]; ring
      refine ⟨h1, h5, h2', ?_, ?_⟩
      · rw [abs_le]; constructor <;> linarith
      · linarith
    have hms : Tendsto ms atTop (𝓝 (t' - t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ V.lim
      filter_upwards [hprop] with k hk
      exact hk.2.2.2.1
    -- concentrating families
    have hconc : ∀ cc : ℕ → ℤ, Tendsto (fun k => Finsupp.linearCombination ℝ M
        (∑ j ∈ Ico (c k t) (c k t'), Finsupp.single (cc k - j) (al k j / ms k))) atTop (𝓝 Q) := by
      intro cc
      have hhat : ∀ k y, hat (∑ j ∈ Ico (c k t) (c k t'), Finsupp.single (cc k - j) (al k j / ms k)) y
          = ∑ j ∈ Ico (c k t) (c k t'), ((al k j / ms k : ℝ) : ℂ) * AddCircle.fourier (cc k - j) y := by
        intro k y
        unfold hat
        rw [map_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [Finsupp.linearCombination_single, Complex.real_smul]
      have hone : ∀ k, 0 < ms k → ∑ j ∈ Ico (c k t) (c k t'), al k j / ms k = 1 := by
        intro k hk
        rw [← sum_div]; exact div_self hk.ne'
      refine hQ _ ?_ ?_ ?_
      · filter_upwards [hprop] with k hk y
        have hk0 : 0 < ms k := by linarith [hk.2.2.2.2]
        rw [hhat, ← hone k hk0]
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_fourier_apply, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (V.nonneg k j) hk0.le)]
      · filter_upwards [hprop] with k hk
        have hk0 : 0 < ms k := by linarith [hk.2.2.2.2]
        rw [hhat]
        simp only [AddCircle.fourier_eval_zero, mul_one]
        rw [← Complex.ofReal_sum, hone k hk0, Complex.ofReal_one]
      · intro y hy
        have h1 := hcoef (fun k => c k t) (fun k => c k t') (hprop.mono fun k hk =>
          ⟨hk.1, hk.2.1, hk.2.2.1⟩) y hy
        have h2 := (tendsto_zero_iff_norm_tendsto_zero.1 h1).mul_const (2 / (t' - t))
        rw [zero_mul] at h2
        refine squeeze_zero_norm' ?_ h2
        filter_upwards [hprop] with k hk
        have hk0 : 0 < ms k := by linarith [hk.2.2.2.2]
        have e1 : ∑ j ∈ Ico (c k t) (c k t'), ((al k j / ms k : ℝ) : ℂ) * AddCircle.fourier (cc k - j) y
            = AddCircle.fourier (cc k) y * ((ms k : ℂ)⁻¹ *
              ∑ j ∈ Ico (c k t) (c k t'), (al k j : ℂ) * AddCircle.fourier (-(j : ℤ)) y) := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [sub_eq_add_neg, AddCircle.fourier_add]; push_cast; ring
        rw [hhat, e1, norm_mul, norm_fourier_apply, one_mul, norm_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hk0.le, inv_eq_one_div,
          div_le_div_iff₀ hk0 hd]
        linarith [hk.2.2.2.2]
    have hpair : ∀ (cc : ℕ → ℤ) (t₀ : ℝ), Tendsto (fun k => ms k * inner ℝ (x (c k t₀))
        (Finsupp.linearCombination ℝ M (∑ j ∈ Ico (c k t) (c k t'),
          Finsupp.single (cc k - j) (al k j / ms k)))) U (𝓝 ((t' - t) * f t₀)) := by
      intro cc t₀
      refine (hms.mono_left hU).mul ?_
      have h1 : Tendsto (fun k => inner ℝ (x (c k t₀)) (Finsupp.linearCombination ℝ M
          (∑ j ∈ Ico (c k t) (c k t'), Finsupp.single (cc k - j) (al k j / ms k)) - Q)) U (𝓝 0) := by
        have h2 := ((tendsto_iff_norm_sub_tendsto_zero.1 (hconc cc)).mono_left hU).const_mul R
        rw [mul_zero] at h2
        refine squeeze_zero_norm (fun k => ?_) h2
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (S.norm_le _) (norm_nonneg _))
      have h3 := h1.add (hf t₀)
      rw [zero_add] at h3
      refine h3.congr fun k => ?_
      rw [inner_sub_right]; ring
    have hexp : ∀ k, 0 < ms k → ∀ (cc : ℤ) (v : H), ms k * inner ℝ v
        (Finsupp.linearCombination ℝ M (∑ j ∈ Ico (c k t) (c k t'),
          Finsupp.single (cc - j) (al k j / ms k)))
        = ∑ j ∈ Ico (c k t) (c k t'), al k j * inner ℝ v (M (cc - j)) := by
      intro k hk cc v
      rw [map_sum, inner_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Finsupp.linearCombination_single, inner_smul_right]
      field_simp
    have hPdiff : Tendsto (fun k => ∑ j ∈ Ico (c k t) (c k t'), al k j * inner ℝ (x (j + 1)) (M s)) U
        (𝓝 (P s t' - P s t)) := by
      refine ((hP s t' (ht0.trans htt'.le) ht1).sub (hP s t ht0 (htt'.le.trans ht1))).congr' ?_
      filter_upwards [hU hprop] with k hk
      rw [← sum_Ico_consecutive _ hk.1 hk.2.1]; ring
    have hη : Tendsto (fun k => ms k * (17 * R ^ 2 * δ + e k)) U (𝓝 ((t' - t) * (17 * R ^ 2 * δ + 0))) :=
      (hms.mono_left hU).mul ((he.mono_left hU).const_add _)
    constructor
    · have h1 := (hpair (fun k => s + (c k t : ℤ) - 1) t).sub hη
      have h2 := le_of_tendsto_of_tendsto h1 hPdiff (by
        filter_upwards [hU hprop] with k hk
        have hk0 : 0 < ms k := by linarith [hk.2.2.2.2]
        rw [hexp k hk0]
        simp only [ms, sum_mul]
        rw [← sum_sub_distrib]
        refine sum_le_sum fun j hj => ?_
        rw [← mul_sub]
        refine mul_le_mul_of_nonneg_left ?_ (V.nonneg k j)
        obtain ⟨hj1, hj2⟩ := mem_Ico.1 hj
        have h3 := hmono k (c k t) (j + 1) hk.1 (by omega) (by omega) (s + (c k t : ℤ) - 1 - j)
        have e1 : s + (c k t : ℤ) - 1 - j + (((j + 1 : ℕ) : ℤ) - c k t) = s := by push_cast; ring
        rwa [e1] at h3)
      linarith
    · have h1 := (hpair (fun k => s + (c k t' : ℤ) - 1) t').add hη
      have h2 := le_of_tendsto_of_tendsto hPdiff h1 (by
        filter_upwards [hU hprop] with k hk
        have hk0 : 0 < ms k := by linarith [hk.2.2.2.2]
        rw [hexp k hk0]
        simp only [ms, sum_mul]
        rw [← sum_add_distrib]
        refine sum_le_sum fun j hj => ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (V.nonneg k j)
        obtain ⟨hj1, hj2⟩ := mem_Ico.1 hj
        have h3 := hmono k (j + 1) (c k t') (by omega) (by omega) hk.2.2.1 s
        have e1 : s + ((c k t' : ℤ) - ((j + 1 : ℕ) : ℤ)) = s + (c k t' : ℤ) - 1 - j := by push_cast; ring
        rw [e1] at h3
        linarith)
      linarith
  -- the end points
  have hP0 : ∀ s, P s 0 = 0 := by
    intro s
    refine tendsto_nhds_unique (hP s 0 le_rfl zero_le_one) ?_
    have h1 : Tendsto (fun k => ε k * (R * R)) U (𝓝 0) := by
      simpa using (V.lim.mono_left hU).mul_const (R * R)
    refine squeeze_zero_norm (fun k => ?_) h1
    obtain ⟨h2, h3, -, h4⟩ := hc k 0 le_rfl zero_le_one
    rw [Real.norm_eq_abs]
    refine (hmassle k _ _ le_rfl h2 h3 s).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith
  have hP1 : ∀ s, P s 1 = inner ℝ (M 0) (M s) := by
    intro s
    refine tendsto_nhds_unique (hP s 1 zero_le_one le_rfl) ((hM 0 (M s)).congr fun k => ?_)
    obtain ⟨h2, h3, h4, -⟩ := hc k 1 zero_le_one le_rfl
    have h5 := V.sum_one k
    rw [← sum_Ico_consecutive _ h2 h3] at h5
    have h6 : 0 ≤ ∑ j ∈ Ico (c k 1) (b k), al k j := sum_nonneg fun j _ => V.nonneg k j
    have h7 : ∑ j ∈ Ico (c k 1) (b k), al k j = 0 := by linarith
    have h8 := hmassle k _ _ h2 h3 le_rfl s
    rw [h7, zero_mul] at h8
    have h9 := abs_eq_zero.1 (le_antisymm h8 (abs_nonneg _))
    simp only [av, off_zero]
    rw [← sum_Ico_consecutive _ h2 h3, h9, add_zero]
  have hkey := telescope (hsand 0) (hsand (-1))
  rw [hP0, hP0, hP1, hP1] at hkey
  refine ⟨M 0, hM0C, hMR 0, by linarith, ?_⟩
  have h1 := hM 0 u
  rw [real_inner_comm]
  have h2 : Tendsto (fun k => A / 2 - e' k) U (𝓝 (A / 2 - 0)) :=
    tendsto_const_nhds.sub (he'.mono_left hU)
  rw [sub_zero] at h2
  refine le_of_tendsto_of_tendsto' h2 h1 fun k => (hanchor k).trans_eq ?_
  congr 1; funext j; rw [off_zero, real_inner_comm]

end

end

section

/-! ### Exponential sums and weights -/

/-- The exponential sum over the indices below `n`, as a function on the circle. -/
noncomputable def esum (lam : ℕ → ℝ) (n : ℕ) (y : Circ) : ℂ :=
  ∑ k ∈ range n, (wt lam n k : ℂ) * AddCircle.fourier (-(k : ℤ)) y

lemma wt_mul {lam : ℕ → ℝ} {j d b : ℕ} (h1 : j < d) (h2 : d ≤ b) :
    wt lam b j = (∏ i ∈ Ico d b, (1 - lam i)) * wt lam d j := by
  unfold wt
  rw [← prod_Ico_consecutive (fun i => 1 - lam i) (show j + 1 ≤ d by omega) h2]; ring

lemma sum_wt (lam : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Ico a b, wt lam b j = 1 - ∏ i ∈ Ico a b, (1 - lam i) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h1 : ∑ j ∈ Ico a b, wt lam (b + 1) j = (1 - lam b) * ∑ j ∈ Ico a b, wt lam b j := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [wt_mul (mem_Ico.1 hj).2 (Nat.le_succ b)]; simp
    rw [sum_Ico_succ_top hab, h1, ih, prod_Ico_succ_top hab]
    simp only [wt, Ico_self, prod_empty, mul_one]; ring

section Params

variable {lam : ℕ → ℝ} (h0 : ∀ n, 0 ≤ lam n) (h1 : ∀ n, lam n ≤ 1)

include h0 h1

lemma prod_mem (s : Finset ℕ) : 0 ≤ ∏ i ∈ s, (1 - lam i) ∧ ∏ i ∈ s, (1 - lam i) ≤ 1 :=
  ⟨prod_nonneg fun i _ => by linarith [h1 i],
    prod_le_one₀ (fun i _ => by linarith [h1 i]) fun i _ => by linarith [h0 i]⟩

lemma wt_nonneg (b j : ℕ) : 0 ≤ wt lam b j := mul_nonneg (h0 j) (prod_mem h0 h1 _).1

lemma wt_le (b j : ℕ) : wt lam b j ≤ lam j :=
  mul_le_of_le_one_right (h0 j) (prod_mem h0 h1 _).2

omit h0 in
lemma prod_le_exp (s : Finset ℕ) : ∏ i ∈ s, (1 - lam i) ≤ Real.exp (-∑ i ∈ s, lam i) := by
  rw [← sum_neg_distrib, Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => by linarith [h1 i]) fun i _ => by
    linarith [Real.add_one_le_exp (-lam i)]

lemma norm_sum_wt_le {c d b : ℕ} (hcd : c ≤ d) (hdb : d ≤ b) (y : Circ) :
    ‖∑ j ∈ Ico c d, (wt lam b j : ℂ) * AddCircle.fourier (-(j : ℤ)) y‖ ≤ ‖esum lam d y‖ + ‖esum lam c y‖ := by
  have key : ∀ n ≤ b, ∑ j ∈ range n, (wt lam b j : ℂ) * AddCircle.fourier (-(j : ℤ)) y
      = ((∏ i ∈ Ico n b, (1 - lam i) : ℝ) : ℂ) * esum lam n y := by
    intro n hn
    unfold esum
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [wt_mul (mem_range.1 hj) hn, Complex.ofReal_mul]; ring
  have hn : ∀ n, ‖((∏ i ∈ Ico n b, (1 - lam i) : ℝ) : ℂ) * esum lam n y‖ ≤ ‖esum lam n y‖ := by
    intro n
    have := prod_mem h0 h1 (Ico n b)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg this.1]
    exact mul_le_of_le_one_left (norm_nonneg _) this.2
  rw [sum_Ico_eq_sub _ hcd, key d hdb, key c (hcd.trans hdb)]
  exact (norm_sub_le _ _).trans (add_le_add (hn d) (hn c))

omit h0 h1 in
lemma esum_succ (n : ℕ) (y : Circ) :
    esum lam (n + 1) y = (1 - lam n : ℝ) * esum lam n y + lam n * AddCircle.fourier (-(n : ℤ)) y := by
  unfold esum
  rw [sum_range_succ, mul_sum]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [wt_mul (mem_range.1 hj) (Nat.le_succ n), Complex.ofReal_mul]
    simp [mul_assoc]
  · simp [wt]

lemma lam_tendsto {y : Circ} (hy : Tendsto (fun n => esum lam n y) atTop (𝓝 0)) :
    Tendsto lam atTop (𝓝 0) := by
  have h2 := (hy.comp (tendsto_add_atTop_nat 1)).norm.add hy.norm
  simp only [norm_zero, add_zero] at h2
  refine squeeze_zero h0 (fun n => ?_) h2
  have h3 : (lam n : ℂ) * AddCircle.fourier (-(n : ℤ)) y
      = esum lam (n + 1) y - (1 - lam n : ℝ) * esum lam n y := by rw [esum_succ]; ring
  have h4 := congrArg norm h3
  rw [norm_mul, norm_fourier_apply, mul_one, Complex.norm_real, Real.norm_of_nonneg (h0 n)] at h4
  rw [h4]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [h1 n])]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [h0 n])

end Params

/-- Trimming a block to mass between `δ` and `2δ`. -/
lemma exists_start {lam : ℕ → ℝ} {δ : ℝ} (n : ℕ) : ∀ N b, b = N + n → (∀ i, N ≤ i → lam i ≤ δ) →
    δ ≤ ∑ i ∈ Ico N b, lam i → 0 < δ →
    ∃ a, N ≤ a ∧ a ≤ b ∧ δ ≤ ∑ i ∈ Ico a b, lam i ∧ ∑ i ∈ Ico a b, lam i ≤ 2 * δ := by
  induction n with
  | zero => intro N b hb _ h hδ; subst hb; simp at h; linarith
  | succ n ih =>
    intro N b hb hl h hδ
    by_cases h2 : ∑ i ∈ Ico N b, lam i ≤ 2 * δ
    · exact ⟨N, le_rfl, by omega, h, h2⟩
    · rw [sum_eq_sum_Ico_succ_bot (by omega)] at h2
      obtain ⟨a, h3, h4, h5, h6⟩ := ih (N + 1) b (by omega) (fun i hi => hl i (by omega))
        (by linarith [hl N le_rfl]) hδ
      exact ⟨a, by omega, h4, h5, h6⟩

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {lam : ℕ → ℝ} {C : Set H} {T : H → H} {u : H} {x : ℕ → H} {R : ℝ}

lemma Setup.rec_iter (S : Setup lam C T u x R) {a b : ℕ} (hab : a ≤ b) :
    ‖x b‖ ^ 2 ≤ (∏ i ∈ Ico a b, (1 - lam i)) * ‖x a‖ ^ 2
      + 2 * ∑ j ∈ Ico a b, wt lam b j * inner ℝ u (x (j + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h1 := S.rec_step b
    have h2 := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 1 - lam b by linarith [S.le_one b])
    have h3 : ∑ j ∈ Ico a b, wt lam (b + 1) j * inner ℝ u (x (j + 1))
        = (1 - lam b) * ∑ j ∈ Ico a b, wt lam b j * inner ℝ u (x (j + 1)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [wt_mul (mem_Ico.1 hj).2 (Nat.le_succ b)]; simp [mul_assoc]
    rw [sum_Ico_succ_top hab, prod_Ico_succ_top hab, h3]
    have h4 : wt lam (b + 1) b = lam b := by simp [wt]
    rw [h4]
    linarith

variable [CompleteSpace H]

/-- Almost fixed points for one block length `δ`. -/
lemma Setup.exists_almost_fixed (S : Setup lam C T u x R) (hlam : Tendsto lam atTop (𝓝 0))
    (hs : ¬ Summable lam) (Z : Set Circ) (hZ : (∀ y, y ≠ 0 → y ∈ Z) ∨
      (Tendsto (fun n => x (n + 2) - x n) atTop (𝓝 0) ∧ ((Real.pi : ℝ) : Circ) ∈ Z))
    (hes : ∀ y ∈ Z, Tendsto (fun n => esum lam n y) atTop (𝓝 0)) {A : ℝ}
    (hA1 : ∀ r > 0, ∀ᶠ n in atTop, ‖x n‖ ^ 2 < A + r)
    (hA2 : ∀ r > 0, ∃ᶠ n in atTop, A - r < ‖x n‖ ^ 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m ∈ C, ‖m‖ ≤ R ∧ ‖T m - m‖ ^ 2 ≤ 68 * R ^ 2 * δ ∧ A / 2 ≤ inner ℝ u m := by
  have hblock : ∀ k : ℕ, ∃ a b, k ≤ a ∧ a ≤ b ∧ δ ≤ ∑ i ∈ Ico a b, lam i ∧
      ∑ i ∈ Ico a b, lam i ≤ 2 * δ ∧ (∀ n, a ≤ n → ‖x n‖ ^ 2 ≤ A + 1 / ((k : ℝ) + 1)) ∧
      (∀ n, a ≤ n → lam n ≤ 1 / ((k : ℝ) + 1)) ∧ A - 1 / ((k : ℝ) + 1) ≤ ‖x b‖ ^ 2 := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hA1 _ hk).and ((hlam.eventually (gt_mem_nhds hk)).and
      ((hlam.eventually (gt_mem_nhds hδ)).and (eventually_ge_atTop k))))
    have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg S.nonneg).1 hs
    obtain ⟨b, hb1, hb2, hb3⟩ := ((hA2 _ hk).and_eventually
      ((ht.eventually_ge_atTop (δ + ∑ i ∈ range N, lam i)).and (eventually_ge_atTop N))).exists
    have h1 : δ ≤ ∑ i ∈ Ico N b, lam i := by rw [sum_Ico_eq_sub _ hb3]; linarith
    obtain ⟨a, ha1, ha2, ha3, ha4⟩ := exists_start (b - N) N b (by omega)
      (fun i hi => (hN i hi).2.2.1.le) h1 hδ
    exact ⟨a, b, ((hN N le_rfl).2.2.2).trans ha1, ha2, ha3, ha4, fun n hn => (hN n (ha1.trans hn)).1.le,
      fun n hn => (hN n (ha1.trans hn)).2.1.le, hb1.le⟩
  choose a b hka hab hlo hhi hup hsm hlow using hblock
  set σ₀ := 1 - Real.exp (-δ) with hσ₀
  have hσ₀pos : 0 < σ₀ := by
    have : Real.exp (-δ) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  let σ : ℕ → ℝ := fun k => 1 - ∏ i ∈ Ico (a k) (b k), (1 - lam i)
  have hσ : ∀ k, σ₀ ≤ σ k := by
    intro k
    have h1 := prod_le_exp S.le_one (Ico (a k) (b k))
    have h2 : Real.exp (-∑ i ∈ Ico (a k) (b k), lam i) ≤ Real.exp (-δ) :=
      Real.exp_le_exp.2 (by linarith [hlo k])
    simp only [σ, hσ₀]; linarith
  have hσpos : ∀ k, 0 < σ k := fun k => hσ₀pos.trans_le (hσ k)
  have hone : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have honeσ : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) / σ₀) atTop (𝓝 0) := by
    simpa using hone.div_const σ₀
  have V : Avg a b (fun k j => wt lam (b k) j / σ k) (fun k => 1 / ((k : ℝ) + 1) / σ₀) :=
    { ha := hka
      hab := hab
      nonneg := fun k j => div_nonneg (wt_nonneg S.nonneg S.le_one _ _) (hσpos k).le
      sum_one := fun k => by
        rw [← sum_div, sum_wt lam (hab k)]; exact div_self (hσpos k).ne'
      le := fun k j hj => div_le_div₀ (by positivity)
        ((wt_le S.nonneg S.le_one _ _).trans (hsm k j (mem_Ico.1 hj).1)) hσ₀pos (hσ k)
      lim := honeσ }
  refine block_limit S V (e := fun k => 1 / ((k : ℝ) + 1)) (e' := fun k => 1 / ((k : ℝ) + 1) / σ₀)
    hlam hhi hone hup hlow honeσ ?_ Z hZ ?_
  · intro k
    have h1 := S.rec_iter (hab k)
    have h2 := hup k (a k) le_rfl
    have h3 := hlow k
    have h4 := prod_mem S.nonneg S.le_one (Ico (a k) (b k))
    have h5 : ∑ j ∈ Ico (a k) (b k), wt lam (b k) j * inner ℝ u (x (j + 1))
        = σ k * av a b (fun k j => wt lam (b k) j / σ k) k fun j => inner ℝ u (x (j + 1)) := by
      simp only [av, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have := (hσpos k).ne'
      field_simp
    rw [h5] at h1
    set v := av a b (fun k j => wt lam (b k) j / σ k) k fun j => inner ℝ u (x (j + 1))
    have h6 := mul_le_mul_of_nonneg_left h2 h4.1
    have h7 : ∏ i ∈ Ico (a k) (b k), (1 - lam i) = 1 - σ k := by simp only [σ]; ring
    rw [h7] at h1 h6
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h8 : σ k * (A / 2) - 1 / ((k : ℝ) + 1) ≤ σ k * v := by
      nlinarith [mul_pos (hσpos k) hk]
    have h9 : A / 2 - 1 / ((k : ℝ) + 1) / σ k ≤ v := by
      rw [← mul_le_mul_iff_right₀ (hσpos k), mul_sub, mul_div_cancel₀ _ (hσpos k).ne']
      exact h8
    have h10 : 1 / ((k : ℝ) + 1) / σ k ≤ 1 / ((k : ℝ) + 1) / σ₀ :=
      div_le_div_of_nonneg_left hk.le hσ₀pos (hσ k)
    show A / 2 - 1 / ((k : ℝ) + 1) / σ₀ ≤ v
    linarith
  · intro c d hcd y hy
    have hc : Tendsto c atTop atTop := tendsto_atTop_mono' _
      (hcd.mono fun k hk => (hka k).trans hk.1) tendsto_id
    have hd : Tendsto d atTop atTop := tendsto_atTop_mono' _
      (hcd.mono fun k hk => (hka k).trans (hk.1.trans hk.2.1)) tendsto_id
    have h1 := (((hes y hy).comp hd).norm.add ((hes y hy).comp hc).norm).div_const σ₀
    simp only [norm_zero, add_zero, zero_div] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hcd] with k hk
    have e1 : ∑ j ∈ Ico (c k) (d k), ((wt lam (b k) j / σ k : ℝ) : ℂ) * AddCircle.fourier (-(j : ℤ)) y
        = ((σ k : ℝ) : ℂ)⁻¹ * ∑ j ∈ Ico (c k) (d k), (wt lam (b k) j : ℂ) * AddCircle.fourier (-(j : ℤ)) y := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [e1, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hσpos k).le,
      ← div_eq_inv_mul]
    exact div_le_div₀ (by positivity) (norm_sum_wt_le S.nonneg S.le_one hk.2.1 hk.2.2 y) hσ₀pos (hσ k)

/-- Sufficiency when the fixed point nearest to the anchor is `0`. -/
theorem Setup.tendsto_zero (S : Setup lam C T u x R) (hVI : ∀ q ∈ C, T q = q → inner ℝ u q ≤ 0)
    (hlam : Tendsto lam atTop (𝓝 0)) (hs : ¬ Summable lam) (Z : Set Circ)
    (hZ : (∀ y, y ≠ 0 → y ∈ Z) ∨
      (Tendsto (fun n => x (n + 2) - x n) atTop (𝓝 0) ∧ ((Real.pi : ℝ) : Circ) ∈ Z))
    (hes : ∀ y ∈ Z, Tendsto (fun n => esum lam n y) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  have hb : ∀ n, ‖x n‖ ^ 2 ≤ R ^ 2 := fun n => pow_le_pow_left₀ (norm_nonneg _) (S.norm_le n) 2
  have hbdd : IsBoundedUnder (· ≤ ·) atTop fun n => ‖x n‖ ^ 2 := isBoundedUnder_of ⟨R ^ 2, hb⟩
  have hcob : IsCoboundedUnder (· ≤ ·) atTop fun n => ‖x n‖ ^ 2 :=
    (isBoundedUnder_of ⟨0, fun n => sq_nonneg _⟩ :
      IsBoundedUnder (· ≥ ·) atTop fun n => ‖x n‖ ^ 2).isCoboundedUnder_le
  set A := limsup (fun n => ‖x n‖ ^ 2) atTop with hA
  have hA1 : ∀ r > 0, ∀ᶠ n in atTop, ‖x n‖ ^ 2 < A + r := fun r hr =>
    eventually_lt_of_limsup_lt (by linarith) hbdd
  have hA2 : ∀ r > 0, ∃ᶠ n in atTop, A - r < ‖x n‖ ^ 2 := fun r hr =>
    frequently_lt_of_lt_limsup hcob (by linarith)
  have hA0 : A ≤ 0 := by
    by_contra hcon
    push Not at hcon
    choose m hmC hmR hmT hmu using fun n : ℕ =>
      S.exists_almost_fixed hlam hs Z hZ hes hA1 hA2 (δ := 1 / ((n : ℝ) + 1)) (by positivity)
    let U : Ultrafilter ℕ := Ultrafilter.of atTop
    have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
    obtain ⟨q, hqR, hq⟩ := exists_weak_lim U hmR
    have hqC : q ∈ C := by
      obtain ⟨P, hPC, hP⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0, S.zero⟩
        S.closed.isComplete S.convex q
      have h1 := (norm_eq_iInf_iff_real_inner_le_zero S.convex hPC).1 hP
      have h3 : inner ℝ q (q - P) ≤ inner ℝ P (q - P) := by
        refine le_of_tendsto' (hq (q - P)) fun k => ?_
        have := h1 (m k) (hmC k)
        rw [real_inner_comm, inner_sub_left] at this
        linarith
      have h4 : ‖q - P‖ ^ 2 ≤ 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left]; linarith
      have h5 : q - P = 0 :=
        norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h4 (sq_nonneg _)))
      rw [sub_eq_zero.1 h5]; exact hPC
    have hres : Tendsto (fun n => ‖T (m n) - m n‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.sqrt (68 * R ^ 2 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
        have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (68 * R ^ 2)).sqrt
        simpa using this
      exact squeeze_zero (fun n => norm_nonneg _) (fun n => Real.le_sqrt_of_sq_le (hmT n)) h1
    -- demiclosedness
    have hTq : T q = q := by
      have h1 : ∀ n, 2 * (inner ℝ (m n) (q - T q) - inner ℝ q (q - T q)) + ‖q - T q‖ ^ 2
          ≤ ‖T (m n) - m n‖ * (‖T (m n) - m n‖ + 4 * R) := by
        intro n
        have h2 : ‖m n - T q‖ ≤ ‖T (m n) - m n‖ + ‖m n - q‖ := by
          have := norm_add_le (m n - T (m n)) (T (m n) - T q)
          rw [sub_add_sub_cancel, norm_sub_rev (m n) (T (m n))] at this
          linarith [S.lip _ (hmC n) _ hqC]
        have h3 : ‖m n - q‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith [hmR n])
        have h4 : ‖m n - T q‖ ^ 2 = ‖m n - q‖ ^ 2
            + 2 * (inner ℝ (m n) (q - T q) - inner ℝ q (q - T q)) + ‖q - T q‖ ^ 2 := by
          have : m n - T q = (m n - q) + (q - T q) := by abel
          rw [this, norm_add_sq_real, inner_sub_left (𝕜 := ℝ) (m n) q]
        have h5 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        have h6 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (T (m n) - m n))
        nlinarith
      have h2 : Tendsto (fun n => 2 * (inner ℝ (m n) (q - T q) - inner ℝ q (q - T q))
          + ‖q - T q‖ ^ 2) U (𝓝 (2 * (inner ℝ q (q - T q) - inner ℝ q (q - T q)) + ‖q - T q‖ ^ 2)) :=
        (((hq _).sub_const _).const_mul 2).add_const _
      have h3 : Tendsto (fun n => ‖T (m n) - m n‖ * (‖T (m n) - m n‖ + 4 * R)) U (𝓝 0) := by
        have := (hres.mul (hres.add_const (4 * R))).mono_left hU
        simpa using this
      have h4 := le_of_tendsto_of_tendsto' h2 h3 h1
      rw [sub_self, mul_zero, zero_add] at h4
      have h5 : q - T q = 0 :=
        norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h4 (sq_nonneg _)))
      exact (sub_eq_zero.1 h5).symm
    have h1 := hVI q hqC hTq
    have h2 : A / 2 ≤ inner ℝ u q := by
      rw [real_inner_comm]
      exact ge_of_tendsto' (hq u) fun n => by rw [real_inner_comm]; exact hmu n
    linarith
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro r hr
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hA1 (r ^ 2) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact lt_of_pow_lt_pow_left₀ 2 hr.le (by linarith [hN n hn])

end

end

section

/-! ### Statements -/

/-- The recursion for the exponential sums. -/
theorem expSum_recursion (lam : ℕ → ℝ) (θ : ℝ) :
    expSum lam θ 0 = lam 0 ∧ ∀ n : ℕ, expSum lam θ (n + 1)
      = (1 - lam (n + 1)) * expSum lam θ n
        + lam (n + 1) * Complex.exp (-((n + 1 : ℕ) * θ * Complex.I)) := by
  refine ⟨by simp [expSum], fun n => ?_⟩
  unfold expSum
  rw [sum_range_succ, mul_sum]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := by have := mem_range.1 hk; omega
    have h : Ioc k (n + 1) = insert (n + 1) (Ioc k n) := by
      ext i; simp only [mem_Ioc, mem_insert]; omega
    rw [h, prod_insert (by simp)]
    ring
  · simp

lemma expSum_eq (lam : ℕ → ℝ) (θ : ℝ) (n : ℕ) : expSum lam θ n = esum lam (n + 1) (θ : Circ) := by
  unfold expSum esum
  refine sum_congr rfl fun k _ => ?_
  have h1 : (AddCircle.fourier (-(k : ℤ)) (θ : Circ) : ℂ) = Complex.exp (-(k * θ * Complex.I)) := by
    rw [AddCircle.fourier_coe_apply]
    congr 1
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp
  have h2 : Ioc k n = Ico (k + 1) (n + 1) := by ext i; simp only [mem_Ioc, mem_Ico]; omega
  rw [h1, h2, wt]
  push_cast; ring

lemma tendsto_expSum_iff {lam : ℕ → ℝ} {θ : ℝ} :
    Tendsto (expSum lam θ) atTop (𝓝 0) ↔ Tendsto (fun n => esum lam n (θ : Circ)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat (f := fun n => esum lam n (θ : Circ)) 1]
  exact tendsto_congr fun n => expSum_eq lam θ n

/-! ### The redundant conditions -/

/-- If the exponential sums tend to `0` for angles accumulating at `0`, then `∑ lam = ∞`. -/
lemma not_summable_of_expSum {lam : ℕ → ℝ} (h0 : ∀ n, 0 ≤ lam n) (h1 : ∀ n, lam n ≤ 1)
    (hne : ∃ n, lam n ≠ 0) {D : Set ℝ} (hD : ∀ ε > 0, ∃ θ ∈ D, 0 < θ ∧ θ < ε)
    (h : ∀ θ ∈ D, Tendsto (expSum lam θ) atTop (𝓝 0)) : ¬ Summable lam := by
  intro hs
  obtain ⟨n₀, hn₀⟩ := hne
  have hη : 0 < lam n₀ := lt_of_le_of_ne (h0 n₀) (Ne.symm hn₀)
  set η := lam n₀ with hηd
  -- a small tail
  obtain ⟨K, hK⟩ : ∃ K, ∀ n, K ≤ n → ∑ k ∈ Ico K n, lam k ≤ η / 8 := by
    have ht := hs.hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := (ht.eventually (lt_mem_nhds
      (show (∑' k, lam k) - η / 8 < ∑' k, lam k by linarith))).exists
    refine ⟨N, fun n hn => ?_⟩
    rw [sum_Ico_eq_sub _ hn]
    linarith [hs.sum_le_tsum (range n) fun k _ => h0 k]
  obtain ⟨θ, hθD, hθ0, hθ1⟩ := hD (η / (8 * (K + 1) ^ 2)) (by positivity)
  have hKθ : (K : ℝ) * (K * θ) ≤ η / 8 := by
    have h2 : (K + 1 : ℝ) ^ 2 * θ < η / 8 := by
      calc (K + 1 : ℝ) ^ 2 * θ < (K + 1 : ℝ) ^ 2 * (η / (8 * (K + 1) ^ 2)) := by gcongr
        _ = η / 8 := by field_simp
    have h3 : (0 : ℝ) ≤ K := by positivity
    nlinarith
  have hexp : ∀ t : ℝ, 0 ≤ t → ‖Complex.exp (-(t * Complex.I)) - 1‖ ≤ t := by
    intro t ht
    have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -t)
    have e1 : Complex.I * ((-t : ℝ) : ℂ) = -(t * Complex.I) := by push_cast; ring
    rw [e1, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht] at h2
    exact h2
  have hexp2 : ∀ t : ℝ, ‖Complex.exp (-(t * Complex.I)) - 1‖ ≤ 2 := by
    intro t
    have e1 : (-(t * Complex.I) : ℂ) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    refine (norm_sub_le _ _).trans ?_
    rw [e1, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  have hlow : ∀ n, max K n₀ ≤ n → η / 2 ≤ ‖expSum lam θ n‖ := by
    intro n hn
    have hKn : K ≤ n + 1 := by omega
    have hw : ∀ k, (lam k : ℂ) * (∏ j ∈ Ioc k n, (1 - lam j : ℂ)) = (wt lam (n + 1) k : ℂ) := by
      intro k
      have h2 : Ioc k n = Ico (k + 1) (n + 1) := by ext i; simp only [mem_Ioc, mem_Ico]; omega
      rw [h2, wt]; push_cast; rfl
    have hS0 : ∑ k ∈ range (n + 1), wt lam (n + 1) k = 1 - ∏ i ∈ range (n + 1), (1 - lam i) := by
      have := sum_wt lam (Nat.zero_le (n + 1))
      rwa [← range_eq_Ico] at this
    have hprod : ∏ i ∈ range (n + 1), (1 - lam i) ≤ 1 - η := by
      rw [← mul_prod_erase _ _ (mem_range.2 (show n₀ < n + 1 by omega))]
      exact mul_le_of_le_one_right (by linarith [h1 n₀]) (prod_mem h0 h1 _).2
    have hdiff : ‖expSum lam θ n - ((∑ k ∈ range (n + 1), wt lam (n + 1) k : ℝ) : ℂ)‖
        ≤ η / 8 + 2 * (η / 8) := by
      have e1 : expSum lam θ n - ((∑ k ∈ range (n + 1), wt lam (n + 1) k : ℝ) : ℂ)
          = ∑ k ∈ range (n + 1), (wt lam (n + 1) k : ℂ) *
            (Complex.exp (-(((k * θ : ℝ) : ℂ) * Complex.I)) - 1) := by
        unfold expSum
        push_cast
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [hw]; ring
      rw [e1]
      refine (norm_sum_le _ _).trans ?_
      rw [← sum_range_add_sum_Ico _ hKn]
      refine add_le_add ?_ ?_
      · refine le_trans (sum_le_sum (g := fun _ => (K : ℝ) * θ) fun k hk => ?_) ?_
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg h0 h1 _ _)]
          have h2 : wt lam (n + 1) k ≤ 1 := (wt_le h0 h1 _ _).trans (h1 k)
          have h3 := hexp (k * θ) (by positivity)
          have h4 : (k : ℝ) * θ ≤ K * θ := by
            have : (k : ℝ) ≤ K := by exact_mod_cast (mem_range.1 hk).le
            gcongr
          calc _ ≤ 1 * ((k : ℝ) * θ) := mul_le_mul h2 h3 (norm_nonneg _) zero_le_one
            _ ≤ _ := by rw [one_mul]; exact h4
        · rw [sum_const, card_range, nsmul_eq_mul]; exact hKθ
      · refine le_trans (sum_le_sum (g := fun k => 2 * lam k) fun k _ => ?_) ?_
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg h0 h1 _ _), mul_comm]
          exact mul_le_mul (hexp2 _) (wt_le h0 h1 _ _) (wt_nonneg h0 h1 _ _) (by norm_num)
        · rw [← mul_sum]; linarith [hK (n + 1) hKn]
    have h5 : η ≤ ‖((∑ k ∈ range (n + 1), wt lam (n + 1) k : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, hS0]
      exact le_trans (by linarith) (le_abs_self _)
    have h6 := norm_sub_norm_le ((∑ k ∈ range (n + 1), wt lam (n + 1) k : ℝ) : ℂ) (expSum lam θ n)
    rw [norm_sub_rev] at h6
    linarith
  have h2 := (h θ hθD).norm
  rw [norm_zero] at h2
  have h3 := ge_of_tendsto h2 (eventually_atTop.2 ⟨_, hlow⟩)
  linarith

lemma lam_tendsto_of_expSum {lam : ℕ → ℝ} (h0 : ∀ n, 0 ≤ lam n) (h1 : ∀ n, lam n ≤ 1) {θ : ℝ}
    (h : Tendsto (expSum lam θ) atTop (𝓝 0)) : Tendsto lam atTop (𝓝 0) :=
  lam_tendsto h0 h1 (tendsto_expSum_iff.1 h)

/-! ### Reduction to fixed point `0` -/

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {lam : ℕ → ℝ} {C : Set H} {T : H → H}

/-- The fixed point set of a nonexpansive map is closed and convex, so it has a nearest point. -/
lemma exists_nearest_fixed (hC : IsClosed C) (hconv : Convex ℝ C)
    (hlip : LipschitzOnWith 1 T C) (hfix : ∃ p ∈ C, T p = p) (u : H) :
    ∃ p ∈ C, T p = p ∧ (∀ q ∈ C, T q = q → inner ℝ (u - p) (q - p) ≤ 0) ∧
      ∀ q ∈ C, T q = q → ‖u - p‖ ≤ ‖u - q‖ := by
  let F : Set H := {q | q ∈ C ∧ T q = q}
  have hl : ∀ y ∈ C, ∀ z ∈ C, ‖T y - T z‖ ≤ ‖y - z‖ := fun y hy z hz => by
    simpa [dist_eq_norm] using hlip.dist_le_mul y hy z hz
  have hFne : F.Nonempty := by obtain ⟨p, h1, h2⟩ := hfix; exact ⟨p, h1, h2⟩
  have hFc : IsClosed F := by
    refine IsSeqClosed.isClosed fun y l hy hl' => ?_
    have hlC : l ∈ C := hC.mem_of_tendsto hl' (Eventually.of_forall fun n => (hy n).1)
    refine ⟨hlC, tendsto_nhds_unique (f := y) (l := atTop) ?_ hl'⟩
    rw [tendsto_iff_norm_sub_tendsto_zero] at hl' ⊢
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hl'
    have := hl _ (hy n).1 _ hlC
    rwa [(hy n).2] at this
  have hFconv : Convex ℝ F := by
    intro q hq q' hq' s t hs ht hst
    have hzC := hconv hq.1 hq'.1 hs ht hst
    refine ⟨hzC, ?_⟩
    set z := s • q + t • q' with hz
    have h1 := hl _ hzC _ hq.1
    have h2 := hl _ hzC _ hq'.1
    rw [hq.2] at h1
    rw [hq'.2] at h2
    have hs' : s = 1 - t := by linarith
    have e1 : z - q = t • (q' - q) := by rw [hz, hs']; module
    have e2 : z - q' = s • (q - q') := by rw [hz, hs']; module
    rw [e1, norm_smul, Real.norm_of_nonneg ht] at h1
    rw [e2, norm_smul, Real.norm_of_nonneg hs, norm_sub_rev q q'] at h2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h5 : ‖T z - z‖ ^ 2 = s * ‖T z - q‖ ^ 2 + t * ‖T z - q'‖ ^ 2 - s * t * ‖q' - q‖ ^ 2 := by
      have e3 : T z - z = s • (T z - q) + t • (T z - q') := by rw [hz, hs']; module
      have e4 : q' - q = (T z - q) - (T z - q') := by abel
      rw [e3, e4, norm_add_sq_real, norm_sub_sq_real (T z - q), norm_smul, norm_smul,
        inner_smul_left, inner_smul_right, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht, hs']
      simp only [conj_trivial]; ring
    have h6 : ‖T z - z‖ ^ 2 ≤ 0 := by
      rw [h5]
      have h7 := mul_le_mul_of_nonneg_left h3 hs
      have h8 := mul_le_mul_of_nonneg_left h4 ht
      have h9 : s * (t * ‖q' - q‖) ^ 2 + t * (s * ‖q' - q‖) ^ 2 - s * t * ‖q' - q‖ ^ 2 = 0 := by
        rw [hs']; ring
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      (le_antisymm h6 (sq_nonneg _))))
  obtain ⟨p, hp, hpn⟩ := exists_norm_eq_iInf_of_complete_convex hFne hFc.isComplete hFconv u
  refine ⟨p, hp.1, hp.2, fun q h1 h2 =>
    (norm_eq_iInf_iff_real_inner_le_zero hFconv hp).1 hpn q ⟨h1, h2⟩, fun q h1 h2 => ?_⟩
  rw [hpn]
  exact ciInf_le (f := fun w : F => ‖u - w‖) ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨q, h1, h2⟩

/-- Sufficiency, general form. -/
theorem halpern_converges (h0 : ∀ n, 0 ≤ lam n) (h1 : ∀ n, lam n ≤ 1)
    (hlam : Tendsto lam atTop (𝓝 0)) (hs : ¬ Summable lam) (Z : Set Circ)
    (hes : ∀ y ∈ Z, Tendsto (fun n => esum lam n y) atTop (𝓝 0))
    (hC : IsClosed C) (hconv : Convex ℝ C) (hmaps : Set.MapsTo T C C)
    (hlip : LipschitzOnWith 1 T C) (hfix : ∃ p ∈ C, T p = p) {u : H} (hu : u ∈ C) {x : ℕ → H}
    (hx0 : x 0 ∈ C) (hx : IsHalpern lam T u x)
    (hZ : (∀ y, y ≠ 0 → y ∈ Z) ∨
      (Tendsto (fun n => x (n + 2) - x n) atTop (𝓝 0) ∧ ((Real.pi : ℝ) : Circ) ∈ Z)) :
    ∃ l ∈ C, T l = l ∧ (∀ q ∈ C, T q = q → ‖u - l‖ ≤ ‖u - q‖) ∧ Tendsto x atTop (𝓝 l) := by
  obtain ⟨p, hpC, hpT, hpVI, hpn⟩ := exists_nearest_fixed hC hconv hlip hfix u
  refine ⟨p, hpC, hpT, hpn, ?_⟩
  have hl : ∀ y ∈ C, ∀ z ∈ C, ‖T y - T z‖ ≤ ‖y - z‖ := fun y hy z hz => by
    simpa [dist_eq_norm] using hlip.dist_le_mul y hy z hz
  have S : Setup lam ((fun v => v + p) ⁻¹' C) (fun v => T (v + p) - p) (u - p) (fun n => x n - p)
      (max ‖u - p‖ ‖x 0 - p‖) :=
    { nonneg := h0
      le_one := h1
      closed := hC.preimage (continuous_id.add continuous_const)
      convex := hconv.translate_preimage_left p
      maps := fun v hv => by simpa using hmaps hv
      lip := fun y hy z hz => by simpa using hl _ hy _ hz
      zero := by simpa using hpC
      T0 := by simp [hpT]
      uC := by simpa using hu
      x0 := by simpa using hx0
      hx := fun n => by simp only [sub_add_cancel]; rw [hx n]; module
      uR := le_max_left _ _
      xR := le_max_right _ _ }
  have h := S.tendsto_zero (fun q hq hTq => by
    have h2 : T (q + p) = q + p := sub_eq_iff_eq_add.1 hTq
    simpa using hpVI (q + p) hq h2) hlam hs Z (by simpa using hZ) hes
  simpa using h.add_const p

/-- **Theorem 1.1, sufficiency**, with the limit identified. -/
theorem halpern_converges_nearest (h0 : ∀ n, 0 ≤ lam n) (h1 : ∀ n, lam n ≤ 1)
    (hne : ∃ n, lam n ≠ 0)
    (hS : ∀ θ ∈ Set.Ioo 0 (2 * Real.pi), Tendsto (expSum lam θ) atTop (𝓝 0))
    (hC : IsClosed C) (hconv : Convex ℝ C) (hmaps : Set.MapsTo T C C)
    (hlip : LipschitzOnWith 1 T C) (hfix : ∃ p ∈ C, T p = p) {u : H} (hu : u ∈ C) {x : ℕ → H}
    (hx0 : x 0 ∈ C) (hx : IsHalpern lam T u x) :
    ∃ l ∈ C, T l = l ∧ (∀ q ∈ C, T q = q → ‖u - l‖ ≤ ‖u - q‖) ∧ Tendsto x atTop (𝓝 l) := by
  have hpi := Real.pi_pos
  refine halpern_converges h0 h1 (lam_tendsto_of_expSum h0 h1 (hS Real.pi ⟨hpi, by linarith⟩))
    (not_summable_of_expSum h0 h1 hne (D := Set.Ioo 0 (2 * Real.pi)) (fun ε hε =>
      ⟨min (ε / 2) Real.pi, ⟨by positivity, (min_le_right _ _).trans_lt (by linarith)⟩,
        by positivity, (min_le_left _ _).trans_lt (by linarith)⟩) hS)
    {y | y ≠ 0} ?_ hC hconv hmaps hlip hfix hu hx0 hx (Or.inl fun y hy => hy)
  intro y hy
  have h2 : y ∈ ((↑) : ℝ → Circ) '' Set.Ico 0 (0 + 2 * Real.pi) := by
    rw [AddCircle.coe_image_Ico_eq]; trivial
  obtain ⟨θ, ⟨h3, h4⟩, rfl⟩ := h2
  refine tendsto_expSum_iff.1 (hS θ ⟨lt_of_le_of_ne h3 ?_, by linarith⟩)
  rintro rfl
  exact hy (by simp)

end

/-! ### Necessity: rotations of a plane -/

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {lam : ℕ → ℝ}

variable {e₁ e₂ : H} (h11 : ‖e₁‖ = 1) (h22 : ‖e₂‖ = 1) (h12 : inner ℝ e₁ e₂ = (0 : ℝ))

include h11 h22 h12

lemma norm_comb (a b : ℝ) : ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, h11, h22, inner_smul_left, inner_smul_right, h12]
  simp

omit h22 in
lemma inner_comb₁ (a b : ℝ) : inner ℝ e₁ (a • e₁ + b • e₂) = a := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, h12, real_inner_self_eq_norm_sq, h11]; simp

omit h11 in
lemma inner_comb₂ (a b : ℝ) : inner ℝ e₂ (a • e₁ + b • e₂) = b := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm, h12,
    real_inner_self_eq_norm_sq, h22]; simp

lemma bessel_two (v : H) : (inner ℝ e₁ v) ^ 2 + (inner ℝ e₂ v) ^ 2 ≤ ‖v‖ ^ 2 := by
  have h1 := sq_nonneg ‖v - ((inner ℝ e₁ v) • e₁ + (inner ℝ e₂ v) • e₂)‖
  rw [norm_sub_sq_real, norm_comb h11 h22 h12, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_comm e₁ v, real_inner_comm e₂ v] at h1
  nlinarith

lemma rotMap_lip (θ : ℝ) : LipschitzWith 1 (rotMap e₁ e₂ θ) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have e : rotMap e₁ e₂ θ v - rotMap e₁ e₂ θ w = rotMap e₁ e₂ θ (v - w) := by
    unfold rotMap; rw [inner_sub_right, inner_sub_right]; module
  rw [e, rotMap, norm_comb h11 h22 h12]
  refine le_trans (le_of_eq ?_) (bessel_two h11 h22 h12 (v - w))
  nlinarith [Real.sin_sq_add_cos_sq θ]

lemma rotMap_fixed {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) {v : H} (hv : rotMap e₁ e₂ θ v = v) :
    v = 0 := by
  set a : ℝ := inner ℝ e₁ v with ha
  set b : ℝ := inner ℝ e₂ v with hb
  have h1 : Real.cos θ * a - Real.sin θ * b = a := by
    have := congrArg (inner ℝ e₁) hv
    rwa [rotMap, inner_comb₁ h11 h12] at this
  have h2 : Real.sin θ * a + Real.cos θ * b = b := by
    have := congrArg (inner ℝ e₂) hv
    rwa [rotMap, inner_comb₂ h22 h12] at this
  have hcos : Real.cos θ < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one θ) fun h => ?_
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff θ).1 h
    have hpi := Real.two_pi_pos
    rw [← hn] at hθ
    have h3 : (0 : ℝ) < n := by
      by_contra hcon; push Not at hcon; nlinarith [hθ.1]
    have h4 : (n : ℝ) < 1 := by
      by_contra hcon; push Not at hcon; nlinarith [hθ.2]
    have h5 : 0 < n := by exact_mod_cast h3
    have h6 : n < 1 := by exact_mod_cast h4
    omega
  have hsc := Real.sin_sq_add_cos_sq θ
  have h3 : (2 - 2 * Real.cos θ) * (a ^ 2 + b ^ 2) = 0 := by
    have e1 : (Real.cos θ - 1) * a - Real.sin θ * b = 0 := by linarith
    have e2 : Real.sin θ * a + (Real.cos θ - 1) * b = 0 := by linarith
    have : ((Real.cos θ - 1) * a - Real.sin θ * b) ^ 2
        + (Real.sin θ * a + (Real.cos θ - 1) * b) ^ 2 = 0 := by rw [e1, e2]; ring
    have e3 : ((Real.cos θ - 1) * a - Real.sin θ * b) ^ 2
        + (Real.sin θ * a + (Real.cos θ - 1) * b) ^ 2
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1 - 2 * Real.cos θ) * (a ^ 2 + b ^ 2) := by ring
    rw [e3, hsc] at this; linarith
  have h4 : a ^ 2 + b ^ 2 = 0 := (mul_eq_zero.1 h3).resolve_left (by linarith)
  have h5 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have h6 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  rw [← hv, rotMap, ← ha, ← hb, h5, h6]; simp

/-- The rotation computes the exponential sum. -/
lemma expSum_of_rotation {θ : ℝ} {x : ℕ → H} (hx0 : x 0 = 0) (hx : IsHalpern lam (rotMap e₁ e₂ θ) e₁ x)
    (n : ℕ) : ‖x (n + 1)‖ = ‖expSum lam θ n‖ := by
  have hrec : ∀ n, expSum lam θ (n + 1) = (1 - lam (n + 1)) * expSum lam θ n
      + lam (n + 1) * Complex.exp (-((n + 1 : ℕ) * θ * Complex.I)) := by
    intro n
    rw [expSum_eq, expSum_eq, esum_succ]
    have := expSum_eq lam θ
    have h1 : (AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) (θ : Circ) : ℂ)
        = Complex.exp (-((n + 1 : ℕ) * θ * Complex.I)) := by
      rw [AddCircle.fourier_coe_apply]
      congr 1
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast; field_simp
    rw [h1]; push_cast; ring
  have key : ∀ n, x (n + 1) = ((expSum lam θ n * Complex.exp (n * θ * Complex.I)).re) • e₁
      + ((expSum lam θ n * Complex.exp (n * θ * Complex.I)).im) • e₂ := by
    intro n
    induction n with
    | zero =>
      rw [hx 0, hx0]
      simp [rotMap, expSum]
    | succ n ih =>
      set z := expSum lam θ n * Complex.exp (n * θ * Complex.I) with hz
      have h1 : expSum lam θ (n + 1) * Complex.exp ((n + 1 : ℕ) * θ * Complex.I)
          = (1 - lam (n + 1)) * (z * Complex.exp (θ * Complex.I)) + lam (n + 1) := by
        rw [hrec, add_mul, hz]
        have e1 : Complex.exp ((n + 1 : ℕ) * θ * Complex.I)
            = Complex.exp (n * θ * Complex.I) * Complex.exp (θ * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have e2 : Complex.exp (-((n + 1 : ℕ) * θ * Complex.I)) * Complex.exp ((n + 1 : ℕ) * θ * Complex.I)
            = 1 := by rw [← Complex.exp_add]; simp
        rw [mul_assoc (lam (n + 1) : ℂ), e2, e1]; ring
      have h2 : (Complex.exp (θ * Complex.I)).re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
      have h3 : (Complex.exp (θ * Complex.I)).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ
      have h4 : ((1 : ℂ) - lam (n + 1)) = ((1 - lam (n + 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [hx (n + 1), ih, rotMap, inner_comb₁ h11 h12, inner_comb₂ h22 h12, h1, h4]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, h2, h3, Complex.ofReal_re, Complex.ofReal_im]
      module
  have h1 : ‖x (n + 1)‖ ^ 2 = ‖expSum lam θ n‖ ^ 2 := by
    rw [key n, norm_comb h11 h22 h12]
    have h2 : ‖expSum lam θ n * Complex.exp (n * θ * Complex.I)‖ = ‖expSum lam θ n‖ := by
      have e1 : (n * θ * Complex.I : ℂ) = ((n * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, e1, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [← h2, Complex.sq_norm, Complex.normSq_apply]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

omit h11 h22 h12 in
lemma exists_halpern (lam : ℕ → ℝ) (T : H → H) (u x₀ : H) : ∃ x : ℕ → H, x 0 = x₀ ∧ IsHalpern lam T u x :=
  ⟨fun n => Nat.rec x₀ (fun n y => lam n • u + (1 - lam n) • T y) n, rfl, fun _ => rfl⟩

/-- **Corollary 1.2.** The rotations of one plane decide acceptability. -/
theorem acceptable_iff_rotations [CompleteSpace H] (h0 : ∀ n, 0 ≤ lam n) (h1 : ∀ n, lam n ≤ 1) :
    Acceptable H lam ↔ ∀ θ ∈ Set.Ioo 0 (2 * Real.pi), ∀ (u : H) (x : ℕ → H),
      IsHalpern lam (rotMap e₁ e₂ θ) u x → Tendsto x atTop (𝓝 0) := by
  constructor
  · intro h θ hθ u x hx
    obtain ⟨l, -, hl, hxl⟩ := h Set.univ (rotMap e₁ e₂ θ) u x isClosed_univ convex_univ
      (Set.mapsTo_univ _ _) (rotMap_lip h11 h22 h12 θ).lipschitzOnWith ⟨0, trivial, by simp [rotMap]⟩
      trivial trivial hx
    rwa [rotMap_fixed h11 h22 h12 hθ hl] at hxl
  · intro h C T u x hC hconv hmaps hlip hfix hu hx0 hx
    have hS : ∀ θ ∈ Set.Ioo 0 (2 * Real.pi), Tendsto (expSum lam θ) atTop (𝓝 0) := by
      intro θ hθ
      obtain ⟨y, hy0, hy⟩ := exists_halpern lam (rotMap e₁ e₂ θ) e₁ 0
      have h2 := (h θ hθ e₁ y hy).comp (tendsto_add_atTop_nat 1)
      rw [tendsto_zero_iff_norm_tendsto_zero] at h2 ⊢
      exact h2.congr fun n => expSum_of_rotation h11 h22 h12 hy0 hy n
    have hne : ∃ n, lam n ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hpi := Real.pi_pos
      obtain ⟨y, hy0, hy⟩ := exists_halpern lam (rotMap e₁ e₂ Real.pi) (0 : H) e₁
      have h2 := h Real.pi ⟨hpi, by linarith⟩ 0 y hy
      have h3 : ∀ n, ‖y n‖ = 1 := by
        intro n
        have h4 : y n = ((-1 : ℝ) ^ n) • e₁ + (0 : ℝ) • e₂ := by
          induction n with
          | zero => simp [hy0]
          | succ n ih =>
            rw [hy n, hcon n, ih, rotMap, inner_comb₁ h11 h12, inner_comb₂ h22 h12,
              Real.cos_pi, Real.sin_pi]
            rw [pow_succ]; module
        have h5 := norm_comb h11 h22 h12 ((-1 : ℝ) ^ n) 0
        rw [← h4, ← pow_mul, mul_comm, pow_mul] at h5
        have h6 : ‖y n‖ ^ 2 = 1 ^ 2 := by rw [h5]; simp
        exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h6
      have h4 := h2.norm
      simp only [h3, norm_zero] at h4
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h4)
    obtain ⟨l, h2, h3, -, h4⟩ :=
      halpern_converges_nearest h0 h1 hne hS hC hconv hmaps hlip hfix hu hx0 hx
    exact ⟨l, h2, h3, h4⟩

end

/-- Two orthonormal vectors in a space of dimension at least two. -/
lemma exists_orthonormal_pair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h2 : 2 ≤ Module.rank ℝ H) : ∃ e₁ e₂ : H, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = (0 : ℝ) := by
  have hnt : Nontrivial H := by
    rw [← rank_pos_iff_nontrivial (R := ℝ)]
    exact lt_of_lt_of_le (by norm_num) h2
  obtain ⟨v, hv⟩ := exists_norm_eq H (zero_le_one (α := ℝ))
  obtain ⟨w, hw⟩ : ∃ w : H, w ∉ Submodule.span ℝ {v} := by
    by_contra hcon
    push Not at hcon
    have h3 : Module.rank ℝ H ≤ 1 := by
      rw [rank_le_one_iff]
      exact ⟨v, fun w => Submodule.mem_span_singleton.1 (hcon w)⟩
    exact absurd (h2.trans h3) (by norm_num)
  set z := w - (inner ℝ v w : ℝ) • v with hz
  have hz0 : z ≠ 0 := by
    intro h
    exact hw (Submodule.mem_span_singleton.2 ⟨inner ℝ v w, (sub_eq_zero.1 h).symm⟩)
  have hvz : inner ℝ v z = (0 : ℝ) := by
    rw [hz, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv]; simp
  exact ⟨v, ‖z‖⁻¹ • z, hv, norm_smul_inv_norm (𝕜 := ℝ) hz0, by rw [inner_smul_right, hvz, mul_zero]⟩

/-- **Theorem 1.1** in dimension at least two. -/
theorem acceptable_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hdim : 2 ≤ Module.rank ℝ H) {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Set.Icc 0 1)
    (hne : ∃ n, lam n ≠ 0) :
    Acceptable H lam ↔ ∀ θ ∈ Set.Ioo 0 (2 * Real.pi), Tendsto (expSum lam θ) atTop (𝓝 0) := by
  have h0 := fun n => (hlam n).1
  have h1 := fun n => (hlam n).2
  constructor
  · intro h θ hθ
    obtain ⟨e₁, e₂, h11, h22, h12⟩ := exists_orthonormal_pair hdim
    obtain ⟨y, hy0, hy⟩ := exists_halpern lam (rotMap e₁ e₂ θ) e₁ 0
    have h2 := ((acceptable_iff_rotations h11 h22 h12 h0 h1).1 h θ hθ e₁ y hy).comp
      (tendsto_add_atTop_nat 1)
    rw [tendsto_zero_iff_norm_tendsto_zero] at h2 ⊢
    exact h2.congr fun n => expSum_of_rotation h11 h22 h12 hy0 hy n
  · intro hS C T u x hC hconv hmaps hlip hfix hu hx0 hx
    obtain ⟨l, h2, h3, -, h4⟩ :=
      halpern_converges_nearest h0 h1 hne hS hC hconv hmaps hlip hfix hu hx0 hx
    exact ⟨l, h2, h3, h4⟩

end

/-! ### The real line -/

/-- On the line, a nonexpansive map acts on the limit points as the identity or a reflection. -/
lemma real_two_step {C : Set ℝ} {T : ℝ → ℝ} (hC : IsClosed C) (hlip : LipschitzOnWith 1 T C)
    {x : ℕ → ℝ} (hx : ∀ n, x n ∈ C) {R : ℝ} (hR : ∀ n, |x n| ≤ R)
    (hT : Tendsto (fun n => x (n + 1) - T (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => x (n + 2) - x n) atTop (𝓝 0) := by
  have hl : ∀ y ∈ C, ∀ z ∈ C, |T y - T z| ≤ |y - z| := fun y hy z hz => by
    simpa [Real.dist_eq] using hlip.dist_le_mul y hy z hz
  have hcont : ContinuousOn T C := hlip.continuousOn
  let Ω : Set ℝ := {w | MapClusterPt w atTop x}
  have hΩC : ∀ w ∈ Ω, w ∈ C := by
    intro w hw
    obtain ⟨W, hW, hxW⟩ := mapClusterPt_iff_ultrafilter.1 hw
    exact hC.mem_of_tendsto hxW (Eventually.of_forall hx)
  have hΩb : ∀ w ∈ Ω, w ∈ Set.Icc (-R) R := by
    intro w hw
    obtain ⟨W, hW, hxW⟩ := mapClusterPt_iff_ultrafilter.1 hw
    exact isClosed_Icc.mem_of_tendsto hxW (Eventually.of_forall fun n => abs_le.1 (hR n))
  have hΩcl : IsClosed Ω := isClosed_setOfPred_clusterPt
  have hΩcp : IsCompact Ω := isCompact_Icc.of_isClosed_subset hΩcl hΩb
  -- limits along ultrafilters
  have hlimT : ∀ (W : Ultrafilter ℕ), (W : Filter ℕ) ≤ atTop → ∀ w, Tendsto x W (𝓝 w) →
      Tendsto (fun n => x (n + 1)) W (𝓝 (T w)) := by
    intro W hW w hw
    have hwC := hC.mem_of_tendsto hw (Eventually.of_forall hx)
    have h1 : Tendsto (fun n => T (x n)) W (𝓝 (T w)) :=
      (hcont w hwC).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hw, Eventually.of_forall hx⟩)
    simpa using (hT.mono_left hW).add h1
  have hlimex : ∀ (W : Ultrafilter ℕ) (g : ℕ → ℕ), ∃ w, Tendsto (fun n => x (g n)) W (𝓝 w) :=
    fun W g => exists_lim W fun n => hR (g n)
  have hΩne : Ω.Nonempty := by
    obtain ⟨w, hw⟩ := hlimex (Ultrafilter.of atTop) id
    exact ⟨w, mapClusterPt_iff_ultrafilter.2 ⟨_, Ultrafilter.of_le _, hw⟩⟩
  have hTΩ : ∀ w ∈ Ω, T w ∈ Ω := by
    intro w hw
    obtain ⟨W, hW, hxW⟩ := mapClusterPt_iff_ultrafilter.1 hw
    refine mapClusterPt_iff_ultrafilter.2 ⟨W.map (· + 1), ?_, ?_⟩
    · exact (tendsto_add_atTop_nat 1).mono_left hW
    · exact hlimT W hW w hxW
  have hsurj : ∀ w ∈ Ω, ∃ p ∈ Ω, T p = w := by
    intro w hw
    obtain ⟨W, hW, hxW⟩ := mapClusterPt_iff_ultrafilter.1 hw
    obtain ⟨p, hp⟩ := hlimex W (fun n => n - 1)
    have hW' : ((W.map fun n => n - 1 : Ultrafilter ℕ) : Filter ℕ) ≤ atTop :=
      (tendsto_sub_atTop_nat 1).mono_left hW
    refine ⟨p, mapClusterPt_iff_ultrafilter.2 ⟨W.map fun n => n - 1, hW', hp⟩, ?_⟩
    have h1 := hlimT _ hW' p hp
    have h2 : Tendsto (fun n => x (n - 1 + 1)) W (𝓝 (T p)) := h1
    refine tendsto_nhds_unique (h2.congr' ?_) hxW
    filter_upwards [hW (eventually_ge_atTop 1)] with n hn
    rw [Nat.sub_add_cancel hn]
  obtain ⟨a, ha, hamin⟩ := hΩcp.exists_isLeast hΩne
  obtain ⟨b, hb, hbmax⟩ := hΩcp.exists_isGreatest hΩne
  obtain ⟨p, hp, hpa⟩ := hsurj a ha
  obtain ⟨q, hq, hqb⟩ := hsurj b hb
  have hTT : ∀ w ∈ Ω, T (T w) = w := by
    have h1 := hl p (hΩC p hp) q (hΩC q hq)
    rw [hpa, hqb] at h1
    have hab : a ≤ b := hamin hb
    have hp1 := hamin hp
    have hp2 := hbmax hp
    have hq1 := hamin hq
    have hq2 := hbmax hq
    rw [abs_sub_comm a b, abs_of_nonneg (by linarith : 0 ≤ b - a)] at h1
    rcases le_total p q with hpq | hpq
    · rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ q - p)] at h1
      have e1 : p = a := by linarith
      have e2 : q = b := by linarith
      have hid : ∀ w ∈ Ω, T w = w := by
        intro w hw
        have h2 := hl w (hΩC w hw) p (hΩC p hp)
        have h3 := hl q (hΩC q hq) w (hΩC w hw)
        rw [hpa, e1, abs_of_nonneg (by linarith [hamin hw] : 0 ≤ w - a)] at h2
        rw [hqb, e2, abs_of_nonneg (by linarith [hbmax hw] : 0 ≤ b - w)] at h3
        linarith [(abs_le.1 h2).2, (abs_le.1 h3).2]
      intro w hw
      rw [hid w hw, hid w hw]
    · rw [abs_of_nonneg (by linarith : 0 ≤ p - q)] at h1
      have e1 : p = b := by linarith
      have e2 : q = a := by linarith
      have hid : ∀ w ∈ Ω, T w = a + b - w := by
        intro w hw
        have h2 := hl p (hΩC p hp) w (hΩC w hw)
        have h3 := hl w (hΩC w hw) q (hΩC q hq)
        rw [hpa, e1, abs_of_nonneg (by linarith [hbmax hw] : 0 ≤ b - w)] at h2
        rw [hqb, e2, abs_of_nonneg (by linarith [hamin hw] : 0 ≤ w - a)] at h3
        linarith [(abs_le.1 h2).1, (abs_le.1 h3).1]
      intro w hw
      rw [hid (T w) (hTΩ w hw), hid w hw]; ring
  rw [tendsto_iff_ultrafilter]
  intro W hW
  obtain ⟨w, hw⟩ := hlimex W id
  have hw' : Tendsto x W (𝓝 w) := hw
  have h1 := hlimT W hW w hw'
  have h2 := hlimT (W.map (· + 1)) ((tendsto_add_atTop_nat 1).mono_left hW) (T w) h1
  have h3 : Tendsto (fun n => x (n + 2)) W (𝓝 (T (T w))) := h2
  rw [hTT w (mapClusterPt_iff_ultrafilter.2 ⟨W, hW, hw'⟩)] at h3
  simpa using h3.sub hw'

/-- A summable sequence in `[0,1)` has a positive infinite product. -/
lemma prod_lower {lam : ℕ → ℝ} (h0 : ∀ n, 0 ≤ lam n) (h1 : ∀ n, lam n < 1) (hs : Summable lam) :
    ∃ P : ℝ, 0 < P ∧ ∀ n, P ≤ ∏ k ∈ range n, (1 - lam k) := by
  have hpos : ∀ n, 0 < ∏ k ∈ range n, (1 - lam k) := fun n =>
    prod_pos fun k _ => by linarith [h1 k]
  obtain ⟨N, hN⟩ : ∃ N, ∀ n, N ≤ n → ∑ k ∈ Ico N n, lam k ≤ 1 / 2 := by
    have ht := hs.hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := (ht.eventually (lt_mem_nhds
      (show (∑' k, lam k) - 1 / 2 < ∑' k, lam k by linarith))).exists
    refine ⟨N, fun n hn => ?_⟩
    rw [sum_Ico_eq_sub _ hn]
    linarith [hs.sum_le_tsum (range n) fun k _ => h0 k]
  have hge : ∀ n, N ≤ n → (∏ k ∈ range N, (1 - lam k)) * (1 - ∑ k ∈ Ico N n, lam k)
      ≤ ∏ k ∈ range n, (1 - lam k) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [prod_range_succ, sum_Ico_succ_top hn]
      have h3 : 0 ≤ ∑ k ∈ Ico N n, lam k := sum_nonneg fun k _ => h0 k
      have h4 := mul_le_mul_of_nonneg_right ih (by linarith [h1 n] : (0 : ℝ) ≤ 1 - lam n)
      have h5 : 0 ≤ (∏ k ∈ range N, (1 - lam k)) * ((∑ k ∈ Ico N n, lam k) * lam n) :=
        mul_nonneg (hpos N).le (mul_nonneg h3 (h0 n))
      nlinarith
  refine ⟨(∏ k ∈ range N, (1 - lam k)) / 2, by linarith [hpos N], fun n => ?_⟩
  rcases le_total N n with hn | hn
  · nlinarith [hpos N, hge n hn, hN n hn]
  · have h2 : ∏ k ∈ range N, (1 - lam k) ≤ ∏ k ∈ range n, (1 - lam k) := by
      rw [← prod_range_mul_prod_Ico _ hn]
      exact mul_le_of_le_one_right (hpos n).le (prod_mem h0 (fun n => (h1 n).le) _).2
    linarith [hpos N]

/-- **Theorem 1.1** on the real line. -/
theorem acceptable_real_iff {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Set.Ioo 0 1) :
    Acceptable ℝ lam ↔ ¬ Summable lam ∧ Tendsto (expSum lam Real.pi) atTop (𝓝 0) := by
  have h0 := fun n => (hlam n).1.le
  have h1 := fun n => (hlam n).2.le
  constructor
  · intro h
    have hneg : ∀ x : ℕ → ℝ, IsHalpern lam (fun v : ℝ => -v) 1 x → Tendsto x atTop (𝓝 0) := by
      intro x hx
      obtain ⟨l, -, hl, hxl⟩ := h Set.univ (fun v : ℝ => -v) 1 x isClosed_univ convex_univ
        (Set.mapsTo_univ _ _) (LipschitzWith.id.neg.lipschitzOnWith) ⟨0, trivial, neg_zero⟩
        trivial trivial hx
      have hl' : -l = l := hl
      have : l = 0 := by linarith
      rwa [this] at hxl
    constructor
    · intro hs
      obtain ⟨P, hP, hPle⟩ := prod_lower h0 (fun n => (hlam n).2) hs
      obtain ⟨y, hy0, hy⟩ := exists_halpern lam (fun v : ℝ => -v) 1 1
      obtain ⟨z, hz0, hz⟩ := exists_halpern lam (fun v : ℝ => -v) 1 0
      have hd : ∀ n, |y n - z n| = ∏ k ∈ range n, (1 - lam k) := by
        intro n
        induction n with
        | zero => simp [hy0, hz0]
        | succ n ih =>
          have e : y (n + 1) - z (n + 1) = (1 - lam n) * -(y n - z n) := by
            rw [hy n, hz n]; simp only [smul_eq_mul]; ring
          rw [e, abs_mul, abs_neg, ih, abs_of_nonneg (by linarith [h1 n]), prod_range_succ]; ring
      have h2 := ((hneg y hy).sub (hneg z hz)).abs
      simp only [sub_zero, abs_zero, hd] at h2
      linarith [ge_of_tendsto' h2 hPle]
    · obtain ⟨y, hy0, hy⟩ := exists_halpern lam (fun v : ℝ => -v) 1 0
      have h2 := ((hneg y hy).comp (tendsto_add_atTop_nat 1)).norm
      rw [norm_zero] at h2
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine h2.congr fun n => ?_
      -- compare with the rotation by `π` of the complex plane
      have h11 : ‖(1 : ℂ)‖ = 1 := norm_one
      have h22 : ‖Complex.I‖ = 1 := Complex.norm_I
      have h12 : inner ℝ (1 : ℂ) Complex.I = (0 : ℝ) := by simp [Complex.inner]
      have h3 : IsHalpern lam (rotMap (1 : ℂ) Complex.I Real.pi) 1 fun n => ((y n : ℝ) : ℂ) := by
        intro n
        show ((y (n + 1) : ℝ) : ℂ) = lam n • 1 + (1 - lam n) • rotMap 1 Complex.I Real.pi ((y n : ℝ) : ℂ)
        rw [hy n]
        simp only [rotMap, Real.cos_pi, Real.sin_pi, Complex.inner]
        apply Complex.ext <;> simp
      rw [← expSum_of_rotation h11 h22 h12 (by simp [hy0]) h3 n]
      simp
  · rintro ⟨hs, hS⟩ C T u x hC hconv hmaps hlip hfix hu hx0 hx
    have hlam0 := lam_tendsto_of_expSum h0 h1 hS
    have hxC : ∀ n, x n ∈ C := by
      intro n
      induction n with
      | zero => exact hx0
      | succ n ih =>
        rw [hx n]
        exact hconv hu (hmaps ih) (h0 n) (by linarith [h1 n]) (by ring)
    obtain ⟨p, hpC, hpT⟩ := hfix
    have hl : ∀ y ∈ C, ∀ z ∈ C, |T y - T z| ≤ |y - z| := fun y hy z hz => by
      simpa [Real.dist_eq] using hlip.dist_le_mul y hy z hz
    set R₀ := max |u - p| |x 0 - p| with hR₀
    have hb : ∀ n, |x n - p| ≤ R₀ := by
      intro n
      induction n with
      | zero => exact le_max_right _ _
      | succ n ih =>
        have e : x (n + 1) - p = lam n * (u - p) + (1 - lam n) * (T (x n) - T p) := by
          rw [hx n, hpT]; simp only [smul_eq_mul]; ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (h0 n), abs_of_nonneg (by linarith [h1 n] : 0 ≤ 1 - lam n)]
        have h2 := mul_le_mul_of_nonneg_left (le_max_left |u - p| |x 0 - p|) (h0 n)
        have h3 := mul_le_mul_of_nonneg_left ((hl _ (hxC n) _ hpC).trans ih)
          (by linarith [h1 n] : 0 ≤ 1 - lam n)
        linarith
    have hR : ∀ n, |x n| ≤ R₀ + |p| := by
      intro n
      have := abs_add_le (x n - p) p
      rw [sub_add_cancel] at this
      linarith [hb n]
    have hT : Tendsto (fun n => x (n + 1) - T (x n)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => lam n * (2 * R₀)) atTop (𝓝 0) := by
        simpa using hlam0.mul_const (2 * R₀)
      refine squeeze_zero_norm (fun n => ?_) h2
      have e : x (n + 1) - T (x n) = lam n * ((u - p) - (T (x n) - T p)) := by
        rw [hx n, hpT]; simp only [smul_eq_mul]; ring
      rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 n)]
      refine mul_le_mul_of_nonneg_left ?_ (h0 n)
      have := abs_sub (u - p) (T (x n) - T p)
      linarith [le_max_left |u - p| |x 0 - p|, (hl _ (hxC n) _ hpC).trans (hb n)]
    obtain ⟨l, h2, h3, -, h4⟩ := halpern_converges h0 h1 hlam0 hs {((Real.pi : ℝ) : Circ)}
      (by rintro y rfl; exact tendsto_expSum_iff.1 hS) hC hconv hmaps hlip ⟨p, hpC, hpT⟩ hu hx0 hx
      (Or.inr ⟨real_two_step hC hlip hxC hR hT, rfl⟩)
    exact ⟨l, h2, h3, h4⟩

/-! ### Comparison with Suzuki's necessary condition -/

lemma expSum_wt (lam : ℕ → ℝ) (θ : ℝ) (n : ℕ) : expSum lam θ n
    = ∑ k ∈ range (n + 1), (wt lam (n + 1) k : ℂ) * Complex.exp (-(k * θ * Complex.I)) := by
  unfold expSum
  refine sum_congr rfl fun k _ => ?_
  have h2 : Ioc k n = Ico (k + 1) (n + 1) := by ext i; simp only [mem_Ioc, mem_Ico]; omega
  rw [h2, wt]; push_cast; ring

/-- The primitive root of unity `e^{-2πi/m}`. -/
noncomputable def om (m : ℕ) : ℂ := Complex.exp (-(2 * Real.pi / m * Complex.I))

lemma exp_om {m : ℕ} (p k : ℕ) :
    Complex.exp (-(k * ((2 * Real.pi * (p / m) : ℝ) : ℂ) * Complex.I)) = om m ^ (p * k) := by
  rw [om, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring

lemma om_pow {m : ℕ} (hm : 0 < m) : om m ^ m = 1 := by
  rw [om, ← Complex.exp_natCast_mul]
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have e : (m : ℂ) * -(2 * Real.pi / m * Complex.I) = -(2 * Real.pi * Complex.I) := by field_simp
  rw [e, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

lemma om_prim {m : ℕ} (hm : 0 < m) : IsPrimitiveRoot (om m) m := by
  have h := (Complex.isPrimitiveRoot_exp m hm.ne').inv
  have e : om m = (Complex.exp (2 * Real.pi * Complex.I / m))⁻¹ := by
    unfold om; rw [← Complex.exp_neg]; congr 1; ring
  rw [e]; exact h

lemma om_mod {m : ℕ} (hm : 0 < m) (p k : ℕ) : om m ^ (p * k) = om m ^ (p * (k % m)) := by
  conv_lhs => rw [← Nat.div_add_mod k m]
  have e : p * (m * (k / m) + k % m) = m * (p * (k / m)) + p * (k % m) := by ring
  rw [e, pow_add, pow_mul, om_pow hm, one_pow, one_mul]

lemma expSum_residue (lam : ℕ → ℝ) {m : ℕ} (hm : 0 < m) (p n : ℕ) :
    expSum lam (2 * Real.pi * (p / m)) n
      = ∑ r ∈ range m, (residue lam m r n : ℂ) * om m ^ (p * r) := by
  rw [expSum_wt]
  have h1 : ∀ r, (residue lam m r n : ℂ) * om m ^ (p * r)
      = ∑ k ∈ range (n + 1), if k % m = r then (wt lam (n + 1) k : ℂ) * om m ^ (p * r) else 0 := by
    intro r
    unfold residue
    rw [Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_range.2 (Nat.mod_lt k hm)), exp_om, om_mod hm]

lemma sum_om {m : ℕ} (hm : 0 < m) {p : ℕ} (hp : ¬ m ∣ p) : ∑ r ∈ range m, om m ^ (p * r) = 0 := by
  have h1 : om m ^ p ≠ 1 := fun h => hp ((om_prim hm).dvd_of_pow_eq_one p h)
  simp only [pow_mul]
  rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, om_pow hm, one_pow, sub_self, zero_div]

/-- **Proposition 4.2.** Suzuki's necessary condition is the condition of the main theorem at the
rational multiples of `2π`. -/
theorem suzuki_iff_rational {lam : ℕ → ℝ} (h0 : ∀ n, 0 ≤ lam n) (h1 : ∀ n, lam n ≤ 1)
    (hne : ∃ n, lam n ≠ 0) :
    (∀ m, 2 ≤ m → ∀ r < m, Tendsto (residue lam m r) atTop (𝓝 (1 / m))) ↔
      ∀ q : ℚ, 0 < q → q < 1 → Tendsto (expSum lam (2 * Real.pi * q)) atTop (𝓝 0) := by
  constructor
  · intro h q hq0 hq1
    obtain ⟨p, hp⟩ : ∃ p : ℕ, q.num = p := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 hq0).le
    have hm : 0 < q.den := q.den_pos
    have hqe : (q : ℝ) = (p : ℝ) / q.den := by
      have h2 : (q : ℝ) = (q.num : ℝ) / q.den := by exact_mod_cast (Rat.num_div_den q).symm
      rw [h2, hp]; simp
    have hp0 : 0 < p := by have := Rat.num_pos.2 hq0; omega
    have hpm : p < q.den := by
      have h2 : (p : ℝ) / q.den < 1 := by rw [← hqe]; exact_mod_cast hq1
      rw [div_lt_one (by exact_mod_cast hm)] at h2
      exact_mod_cast h2
    have hdvd : ¬ q.den ∣ p := fun h2 => absurd (Nat.le_of_dvd hp0 h2) (not_le.2 hpm)
    rw [hqe]
    have h3 : Tendsto (fun n => ∑ r ∈ range q.den, (residue lam q.den r n : ℂ) * om q.den ^ (p * r))
        atTop (𝓝 (∑ r ∈ range q.den, ((1 / q.den : ℝ) : ℂ) * om q.den ^ (p * r))) :=
      tendsto_finsetSum _ fun r hr => ((Complex.continuous_ofReal.tendsto _).comp
        (h q.den (by omega) r (mem_range.1 hr))).mul_const _
    rw [← mul_sum, sum_om hm hdvd, mul_zero] at h3
    exact h3.congr fun n => (expSum_residue lam hm p n).symm
  · intro h m hm r hr
    have hm0 : 0 < m := by omega
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    have hpi := Real.pi_pos
    -- `S_n(0) → 1`
    have hns : ¬ Summable lam := by
      refine not_summable_of_expSum h0 h1 hne
        (D := {θ | ∃ q : ℚ, 0 < q ∧ q < 1 ∧ θ = 2 * Real.pi * q}) (fun ε hε => ?_) ?_
      · obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (show (0 : ℝ) < min 1 (ε / (2 * Real.pi)) by positivity)
        refine ⟨_, ⟨q, by exact_mod_cast hq0, by exact_mod_cast hq1.trans_le (min_le_left _ _), rfl⟩,
          by positivity, ?_⟩
        have h2 := hq1.trans_le (min_le_right _ _)
        rw [lt_div_iff₀ (by positivity)] at h2
        linarith
      · rintro θ ⟨q, hq0, hq1, rfl⟩
        exact h q hq0 hq1
    have hS0 : Tendsto (expSum lam (2 * Real.pi * ((0 : ℕ) / m))) atTop (𝓝 1) := by
      have h2 : ∀ n, expSum lam (2 * Real.pi * ((0 : ℕ) / m)) n
          = ((1 - ∏ i ∈ range (n + 1), (1 - lam i) : ℝ) : ℂ) := by
        intro n
        have h3 := sum_wt lam (Nat.zero_le (n + 1))
        rw [← range_eq_Ico] at h3
        rw [expSum_wt, ← h3]; simp
      have h3 : Tendsto (fun n => ∏ i ∈ range (n + 1), (1 - lam i)) atTop (𝓝 0) := by
        have h4 := ((not_summable_iff_tendsto_nat_atTop_of_nonneg h0).1 hns).comp (tendsto_add_atTop_nat 1)
        exact squeeze_zero (fun n => (prod_mem h0 h1 _).1) (fun n => prod_le_exp h1 _)
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp h4)
      have h4 : Tendsto (fun n => ((1 - ∏ i ∈ range (n + 1), (1 - lam i) : ℝ) : ℂ)) atTop
          (𝓝 ((1 - 0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp (h3.const_sub 1)
      rw [sub_zero, Complex.ofReal_one] at h4
      exact h4.congr fun n => (h2 n).symm
    -- inversion
    have hinv : ∀ n, (residue lam m r n : ℂ)
        = (m : ℂ)⁻¹ * ∑ p ∈ range m, expSum lam (2 * Real.pi * (((p : ℕ) : ℝ) / m)) n * om m ^ (p * (m - r)) := by
      intro n
      have h2 : ∀ p : ℕ, expSum lam (2 * Real.pi * ((p : ℝ) / m)) n * om m ^ (p * (m - r))
          = ∑ s ∈ range m, (residue lam m s n : ℂ) * om m ^ ((s + (m - r)) * p) := by
        intro p
        rw [expSum_residue lam hm0, sum_mul]
        refine sum_congr rfl fun s _ => ?_
        rw [mul_assoc, ← pow_add]; congr 2; ring
      simp only [h2]
      rw [sum_comm]
      simp only [← mul_sum]
      rw [sum_eq_single_of_mem r (mem_range.2 hr)]
      · have e : r + (m - r) = m := by omega
        rw [e]
        simp only [pow_mul, om_pow hm0, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
        field_simp
      · intro s hs hsr
        have hs' := mem_range.1 hs
        rw [sum_om hm0, mul_zero]
        rintro ⟨c, hc⟩
        have hc1 : 0 < c := by
          rcases Nat.eq_zero_or_pos c with rfl | h
          · rw [mul_zero] at hc; omega
          · exact h
        have hc2 : c < 2 := by
          by_contra hcon
          have : m * 2 ≤ m * c := Nat.mul_le_mul_left m (not_lt.1 hcon)
          omega
        have : c = 1 := by omega
        rw [this, mul_one] at hc; omega
    have hlim : Tendsto (fun n => (residue lam m r n : ℂ)) atTop (𝓝 ((m : ℂ)⁻¹ * 1)) := by
      simp only [hinv]
      refine Tendsto.const_mul _ ?_
      have h2 : Tendsto (fun n => ∑ p ∈ range m, expSum lam (2 * Real.pi * (((p : ℕ) : ℝ) / m)) n
          * om m ^ (p * (m - r))) atTop
          (𝓝 (∑ p ∈ range m, (if p = 0 then (1 : ℂ) else 0) * om m ^ (p * (m - r)))) := by
        refine tendsto_finsetSum _ fun p hp => Tendsto.mul_const _ ?_
        by_cases hp0 : p = 0
        · subst hp0; simpa using hS0
        · rw [ite_eq_right hp0]
          have hp' := mem_range.1 hp
          have hmR : (0 : ℚ) < m := by exact_mod_cast hm0
          have h3 := h ((p : ℚ) / m) (div_pos (by exact_mod_cast Nat.pos_of_ne_zero hp0) hmR)
            ((div_lt_one hmR).2 (by exact_mod_cast hp'))
          push_cast at h3
          exact h3
      have e : ∑ p ∈ range m, (if p = 0 then (1 : ℂ) else 0) * om m ^ (p * (m - r)) = 1 := by
        rw [sum_eq_single_of_mem 0 (mem_range.2 hm0) (fun p _ hp => by simp [hp])]
        simp
      rwa [e] at h2
    have h5 := (Complex.continuous_re.tendsto _).comp hlim
    have e : ((m : ℂ)⁻¹ * 1).re = 1 / m := by
      rw [mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    rw [e] at h5
    exact h5.congr fun n => Complex.ofReal_re _

/-! ### Known sufficient conditions (Proposition 4.1) -/

/-- A recursive inequality. -/
lemma recursive_zero {a γ b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hγ0 : ∀ n, 0 ≤ γ n) (hγ1 : ∀ n, γ n ≤ 1)
    (hs : ¬ Summable γ) (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ n, a (n + 1) ≤ (1 - γ n) * a n + γ n * b n) : Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hb.eventually (gt_mem_nhds (half_pos hε)))
  have h1 : ∀ n, N ≤ n → a n ≤ ε / 2 + a N * Real.exp (-∑ i ∈ Ico N n, γ i) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp; linarith
    | succ n hn ih =>
      rw [sum_Ico_succ_top hn, neg_add, Real.exp_add]
      have h2 := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - γ n by linarith [hγ1 n])
      have h3 := mul_le_mul_of_nonneg_left (hN n hn).le (hγ0 n)
      have h4 : 1 - γ n ≤ Real.exp (-γ n) := by linarith [Real.add_one_le_exp (-γ n)]
      have h5 : 0 ≤ a N * Real.exp (-∑ i ∈ Ico N n, γ i) := mul_nonneg (ha N) (Real.exp_pos _).le
      have h6 := mul_le_mul_of_nonneg_right h4 h5
      linarith [h n]
  have h2 : Tendsto (fun n => a N * Real.exp (-∑ i ∈ Ico N n, γ i)) atTop (𝓝 0) := by
    have h3 := (not_summable_iff_tendsto_nat_atTop_of_nonneg hγ0).1 hs
    have h4 : Tendsto (fun n => ∑ i ∈ Ico N n, γ i) atTop atTop := by
      refine (tendsto_atTop_add_const_right _ (-∑ i ∈ range N, γ i) h3).congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [sum_Ico_eq_sub _ hn]; ring
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h4).const_mul (a N)
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((h2.eventually (gt_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop N))
  refine ⟨M, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha n)]
  linarith [h1 n (hM n hn).2, (hM n hn).1]

lemma paramVar_succ (lam : ℕ → ℝ) (n : ℕ) :
    paramVar lam (n + 1) = (1 - lam (n + 1)) * paramVar lam n + |lam (n + 1) - lam n| := by
  unfold paramVar
  rw [sum_range_succ, mul_sum]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [prod_Ico_succ_top (by omega)]; ring
  · simp

/-- Weighted averages of a null sequence. -/
lemma sum_wt_null {lam : ℕ → ℝ} (h0 : ∀ n, 0 ≤ lam n) (h1 : ∀ n, lam n ≤ 1) (hs : ¬ Summable lam)
    {b : ℕ → ℝ} (hb0 : ∀ n, 0 ≤ b n) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => ∑ k ∈ range n, wt lam n k * b k) atTop (𝓝 0) := by
  refine recursive_zero (fun n => sum_nonneg fun k _ => mul_nonneg (wt_nonneg h0 h1 _ _) (hb0 k))
    h0 h1 hs hb fun n => le_of_eq ?_
  rw [sum_range_succ, mul_sum]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [wt_mul (mem_range.1 hj) (Nat.le_succ n)]; simp [mul_assoc]
  · simp [wt]

lemma abel_identity (W : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    (1 - z) * ∑ k ∈ range (n + 1), W k * z ^ k
      = W 0 - W n * z ^ (n + 1) + ∑ k ∈ range n, (W (k + 1) - W k) * z ^ (k + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih => rw [sum_range_succ, mul_add, ih, sum_range_succ (n := n)]; ring

lemma exp_pow (θ : ℝ) (k : ℕ) :
    Complex.exp (-(k * θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) ^ k := by
  rw [← Complex.exp_natCast_mul]; congr 1; ring

lemma norm_exp_neg (θ : ℝ) : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
  have e1 : (-(θ * Complex.I) : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e1, Complex.norm_exp_ofReal_mul_I]

lemma exp_ne_one {θ : ℝ} (hθ : ¬ ∃ n : ℤ, θ = n * (2 * Real.pi)) :
    Complex.exp (-(θ * Complex.I)) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine hθ ⟨-n, ?_⟩
  have h1 := congrArg Complex.im hn
  simp at h1
  push_cast; linarith

lemma not_int_mul {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) : ¬ ∃ n : ℤ, θ = n * (2 * Real.pi) := by
  rintro ⟨n, hn⟩
  have hpi := Real.two_pi_pos
  have h1 : (0 : ℝ) < n := by by_contra hcon; push Not at hcon; nlinarith [hθ.1]
  have h2 : (n : ℝ) < 1 := by by_contra hcon; push Not at hcon; nlinarith [hθ.2]
  have h3 : 0 < n := by exact_mod_cast h1
  have h4 : n < 1 := by exact_mod_cast h2
  omega

/-- **Proposition 4.1.** -/
theorem known_conditions {lam : ℕ → ℝ} (h0 : ∀ n, 0 ≤ lam n) (h1 : ∀ n, lam n ≤ 1)
    (hlam : Tendsto lam atTop (𝓝 0)) (hs : ¬ Summable lam) :
    (Tendsto (weightVar lam) atTop (𝓝 0) ↔ Tendsto (paramVar lam) atTop (𝓝 0)) ∧
    (Tendsto (weightVar lam) atTop (𝓝 0) →
      ∀ θ ∈ Set.Ioo 0 (2 * Real.pi), Tendsto (expSum lam θ) atTop (𝓝 0)) ∧
    (Summable (fun n => |lam (n + 1) - lam n|) → Tendsto (paramVar lam) atTop (𝓝 0)) ∧
    ((∀ n, 0 < lam n) → Tendsto (fun n => lam n / lam (n + 1)) atTop (𝓝 1) →
      Tendsto (paramVar lam) atTop (𝓝 0)) := by
  have hs1 : ¬ Summable fun n => lam (n + 1) := by rwa [summable_nat_add_iff 1]
  have hpv0 : ∀ n, 0 ≤ paramVar lam n := fun n =>
    sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (prod_mem h0 h1 _).1
  have hdiff : Tendsto (fun n => weightVar lam n - paramVar lam n) atTop (𝓝 0) := by
    have h2 := (sum_wt_null h0 h1 hs (b := fun k => lam (k - 1)) (fun n => h0 _)
      (hlam.comp (tendsto_sub_atTop_nat 1))).comp (tendsto_add_atTop_nat 1)
    refine squeeze_zero_norm (fun n => ?_) h2
    have h3 : |weightVar lam n - paramVar lam n| ≤ ∑ k ∈ range n, wt lam (n + 1) (k + 1) * lam k := by
      unfold weightVar paramVar
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
      have hk' := mem_range.1 hk
      set P := ∏ j ∈ Ico (k + 2) (n + 1), (1 - lam j) with hP
      have hP0 : 0 ≤ P := (prod_mem h0 h1 _).1
      have e1 : wt lam (n + 1) (k + 1) = lam (k + 1) * P := rfl
      have e2 : wt lam (n + 1) k = lam k * ((1 - lam (k + 1)) * P) := by
        rw [wt, prod_eq_prod_Ico_succ_bot (by omega)]
      rw [e1, e2, ← abs_of_nonneg hP0, ← abs_mul, abs_of_nonneg hP0]
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq ?_)
      have e3 : lam (k + 1) * P - lam k * ((1 - lam (k + 1)) * P) - (lam (k + 1) - lam k) * P
          = lam (k + 1) * P * lam k := by ring
      rw [e3, abs_of_nonneg (mul_nonneg (mul_nonneg (h0 _) hP0) (h0 _))]
    rw [Real.norm_eq_abs]
    refine h3.trans ?_
    show _ ≤ ∑ k ∈ range (n + 1), wt lam (n + 1) k * lam (k - 1)
    rw [sum_range_succ']
    simp only [Nat.add_sub_cancel]
    linarith [mul_nonneg (wt_nonneg h0 h1 (n + 1) 0) (h0 (0 - 1))]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_, ?_, ?_⟩
  · simpa using h.sub hdiff
  · simpa using hdiff.add h
  · intro h θ hθ
    set z := Complex.exp (-(θ * Complex.I)) with hz
    have hz1 : ‖z‖ = 1 := norm_exp_neg θ
    have hz2 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm (exp_ne_one (not_int_mul hθ)))
    have hW0 : Tendsto (fun n => wt lam (n + 1) 0) atTop (𝓝 0) := by
      have h2 := ((not_summable_iff_tendsto_nat_atTop_of_nonneg h0).1 hs).comp (tendsto_add_atTop_nat 1)
      have h3 : Tendsto (fun n => Real.exp (1 - ∑ i ∈ range (n + 1), lam i)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp h2))
      refine squeeze_zero (fun n => wt_nonneg h0 h1 _ _) (fun n => ?_) h3
      have h4 := prod_le_exp h1 (Ico (0 + 1) (n + 1))
      have h5 : ∑ i ∈ range (n + 1), lam i = lam 0 + ∑ i ∈ Ico (0 + 1) (n + 1), lam i := by
        rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
      refine (mul_le_of_le_one_left (prod_mem h0 h1 _).1 (h1 0)).trans (h4.trans ?_)
      exact Real.exp_le_exp.2 (by linarith [h1 0])
    have hb : Tendsto (fun n => (wt lam (n + 1) 0 + lam n + weightVar lam n) / ‖1 - z‖) atTop (𝓝 0) := by
      simpa using ((hW0.add hlam).add h).div_const ‖1 - z‖
    refine squeeze_zero_norm (fun n => ?_) hb
    rw [le_div_iff₀ (norm_pos_iff.2 hz2), mul_comm, ← norm_mul, expSum_wt]
    simp only [exp_pow]
    rw [abel_identity fun k => (wt lam (n + 1) k : ℂ)]
    have e1 : wt lam (n + 1) n = lam n := by simp [wt]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [Complex.norm_real, Real.norm_of_nonneg (wt_nonneg h0 h1 _ _)]
    · rw [norm_mul, norm_pow, hz1, one_pow, mul_one, e1, Complex.norm_real, Real.norm_of_nonneg (h0 n)]
    · refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      rw [norm_mul, norm_pow, hz1, one_pow, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
  · intro hsum
    -- split off a summable tail
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ : ∃ N, ∀ n, N ≤ n → ∑ k ∈ Ico N n, |lam (k + 1) - lam k| ≤ ε / 2 := by
      have ht := hsum.hasSum.tendsto_sum_nat
      obtain ⟨N, hN⟩ := (ht.eventually (lt_mem_nhds
        (show (∑' k, |lam (k + 1) - lam k|) - ε / 2 < ∑' k, |lam (k + 1) - lam k| by linarith))).exists
      refine ⟨N, fun n hn => ?_⟩
      rw [sum_Ico_eq_sub _ hn]
      linarith [hsum.sum_le_tsum (range n) fun k _ => abs_nonneg _]
    have h2 : ∀ n, N ≤ n → paramVar lam n ≤ paramVar lam N * ∏ j ∈ Ico N n, (1 - lam (j + 1))
        + ∑ k ∈ Ico N n, |lam (k + 1) - lam k| := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [paramVar_succ, prod_Ico_succ_top hn, sum_Ico_succ_top hn]
        have h3 := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - lam (n + 1) by linarith [h1 (n + 1)])
        have h4 : (1 - lam (n + 1)) * ∑ k ∈ Ico N n, |lam (k + 1) - lam k|
            ≤ ∑ k ∈ Ico N n, |lam (k + 1) - lam k| :=
          mul_le_of_le_one_left (sum_nonneg fun k _ => abs_nonneg _) (by linarith [h0 (n + 1)])
        linarith
    have h3 : Tendsto (fun n => paramVar lam N * ∏ j ∈ Ico N n, (1 - lam (j + 1))) atTop (𝓝 0) := by
      have h4 : Tendsto (fun n => ∑ i ∈ Ico N n, lam (i + 1)) atTop atTop := by
        refine (tendsto_atTop_add_const_right _ (-∑ i ∈ range N, lam (i + 1))
          ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => h0 (n + 1)).1 hs1)).congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [sum_Ico_eq_sub _ hn]; ring
      have h5 : Tendsto (fun n => ∏ j ∈ Ico N n, (1 - lam (j + 1))) atTop (𝓝 0) :=
        squeeze_zero (fun n => (prod_mem (fun n => h0 (n + 1)) (fun n => h1 (n + 1)) _).1)
          (fun n => prod_le_exp (fun n => h1 (n + 1)) _) (Real.tendsto_exp_neg_atTop_nhds_zero.comp h4)
      simpa using h5.const_mul (paramVar lam N)
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((h3.eventually (gt_mem_nhds (half_pos hε))).and
      (eventually_ge_atTop N))
    refine ⟨M, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpv0 n)]
    linarith [h2 n (hM n hn).2, hN n (hM n hn).2, (hM n hn).1]
  · intro hpos hratio
    have hb : Tendsto (fun n => |1 - lam n / lam (n + 1)|) atTop (𝓝 0) := by
      simpa using (hratio.const_sub 1).abs
    refine recursive_zero (γ := fun n => lam (n + 1)) hpv0 (fun n => h0 _) (fun n => h1 _) hs1 hb
      fun n => ?_
    rw [paramVar_succ]
    have hl := hpos (n + 1)
    have e : |lam (n + 1) - lam n| = lam (n + 1) * |1 - lam n / lam (n + 1)| := by
      nth_rewrite 2 [← abs_of_pos hl]
      rw [← abs_mul]; congr 1; field_simp
    rw [e]

/-! ### Perturbations of `1/(n+2)` (Proposition 4.3) -/

/-- Averages of the powers of a unimodular number different from `1`. -/
lemma mean_pow {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ * ∑ k ∈ range (n + 1), z ^ k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹ * (2 / ‖z - 1‖)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 / ‖z - 1‖)
    simpa using this
  refine squeeze_zero_norm (fun N => ?_) h1
  rw [geom_sum_eq hz1, norm_mul, norm_inv, norm_div]
  have h2 : ‖(N + 1 : ℂ)‖ = N + 1 := by
    have := Complex.norm_natCast (N + 1); push_cast at this; exact this
  rw [h2]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, hz]; norm_num

lemma perturb_bounds {c : ℝ} (hc1 : c < 1) {e : ℕ → ℝ} (he : ∀ n, |e n| ≤ c) (n : ℕ) :
    0 < (1 + e n) / ((n : ℝ) + 2) ∧ (1 + e n) / ((n : ℝ) + 2) < 1 ∧
      (1 + e n) / ((n : ℝ) + 2) ≤ 2 / ((n : ℝ) + 2) ∧ (1 - c) / ((n : ℝ) + 2) ≤ (1 + e n) / ((n : ℝ) + 2) := by
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨h1, h2⟩ := abs_le.1 (he n)
  refine ⟨div_pos (by linarith) hn, by rw [div_lt_one hn]; linarith, ?_, ?_⟩ <;> gcongr <;> linarith

lemma perturb_not_summable {c : ℝ} (hc1 : c < 1) {e : ℕ → ℝ} (he : ∀ n, |e n| ≤ c) :
    ¬ Summable fun n : ℕ => (1 + e n) / ((n : ℝ) + 2) := by
  intro h
  have h1 : Summable fun n : ℕ => (1 - c) / ((n : ℝ) + 2) :=
    h.of_nonneg_of_le (fun n => div_nonneg (by linarith) (by positivity))
      fun n => (perturb_bounds hc1 he n).2.2.2
  have h2 : Summable fun n : ℕ => 1 / ((n : ℝ) + 2) := by
    refine (h1.mul_left (1 - c)⁻¹).congr fun n => ?_
    have : (1 - c) ≠ 0 := by linarith
    field_simp
  exact (summable_nat_add_iff 2).not.2 Real.not_summable_one_div_natCast
    (h2.congr fun n => by push_cast; rfl)

/-- **Proposition 4.3**, first part. -/
theorem perturb_expSum {c : ℝ} (hc1 : c < 1) {e : ℕ → ℝ} (he : ∀ n, |e n| ≤ c)
    (hmean : Tendsto (expMean e 0) atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Tendsto (fun n => expSum (fun n => (1 + e n) / ((n : ℝ) + 2)) θ n - expMean e θ n) atTop (𝓝 0) := by
  set lam : ℕ → ℝ := fun n => (1 + e n) / ((n : ℝ) + 2) with hlam
  have hb := perturb_bounds hc1 he
  have h0 : ∀ n, 0 ≤ lam n := fun n => (hb n).1.le
  have h1 : ∀ n, lam n ≤ 1 := fun n => (hb n).2.1.le
  set z := Complex.exp (-(θ * Complex.I)) with hz
  have hz1 : ‖z‖ = 1 := norm_exp_neg θ
  have hzne : z ≠ 1 := exp_ne_one (not_int_mul hθ)
  let s : ℕ → ℂ := fun n => esum lam n (θ : Circ)
  have hfou : ∀ n : ℕ, (AddCircle.fourier (-(n : ℤ)) (θ : Circ) : ℂ) = z ^ n := by
    intro n
    rw [AddCircle.fourier_coe_apply, hz, ← exp_pow]
    congr 1
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp
  have hs : ∀ n, s (n + 1) = (1 - lam n) * s n + lam n * z ^ n := by
    intro n
    simp only [s]
    rw [esum_succ, hfou]; push_cast; ring
  have hs0 : s 0 = 0 := by simp [s, esum]
  have hsb : ∀ n, ‖s n‖ ≤ 1 := by
    intro n
    induction n with
    | zero => rw [hs0]; simp
    | succ n ih =>
      rw [hs n]
      refine (norm_add_le _ _).trans ?_
      have e1 : ((1 : ℂ) - lam n) = ((1 - lam n : ℝ) : ℂ) := by push_cast; rfl
      rw [norm_mul, norm_mul, norm_pow, hz1, one_pow, mul_one, e1, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (h0 n), Real.norm_of_nonneg (by linarith [h1 n])]
      nlinarith [h1 n, h0 n]
  have hnC : ∀ n : ℕ, ((n : ℂ) + 2) ≠ 0 := fun n => by exact_mod_cast (by omega : n + 2 ≠ 0)
  -- summed recursion
  have hsum : ∀ n : ℕ, ((n : ℂ) + 1) * s n
      = ∑ k ∈ range n, (1 + e k : ℂ) * z ^ k - ∑ k ∈ range n, (e k : ℂ) * s k := by
    intro n
    induction n with
    | zero => simp [hs0]
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, hs n]
      have e1 : (lam n : ℂ) = (1 + e n) / ((n : ℂ) + 2) := by simp only [lam]; push_cast; rfl
      have e2 : (((n + 1 : ℕ) : ℂ) + 1) * ((1 - lam n) * s n + lam n * z ^ n)
          = ((n : ℂ) + 1) * s n - e n * s n + (1 + e n) * z ^ n := by
        rw [e1]; have := hnC n; push_cast; field_simp; ring
      rw [e2, ih]; ring
  -- partial summation
  let Es : ℕ → ℂ := fun n => ∑ k ∈ range n, (e k : ℂ)
  have habel : ∀ n, ∑ k ∈ range n, (e k : ℂ) * s k
      = Es n * s n - ∑ k ∈ range n, Es (k + 1) * (s (k + 1) - s k) := by
    intro n
    induction n with
    | zero => simp [Es]
    | succ n ih =>
      rw [sum_range_succ, ih, sum_range_succ (n := n)]
      have : Es (n + 1) = Es n + e n := by simp only [Es]; rw [sum_range_succ]
      rw [this]; ring
  have hEs : Tendsto (fun n : ℕ => ‖Es (n + 1)‖ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h2 := hmean.norm
    rw [norm_zero] at h2
    refine h2.congr fun n => ?_
    have h3 : ‖(n + 1 : ℂ)‖ = n + 1 := by
      have := Complex.norm_natCast (n + 1); push_cast at this; exact this
    simp only [expMean, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
    rw [norm_mul, norm_inv, h3, div_eq_inv_mul]
  have hstep : ∀ k, ‖s (k + 1) - s k‖ ≤ 4 / ((k : ℝ) + 2) := by
    intro k
    have e1 : s (k + 1) - s k = lam k * (z ^ k - s k) := by rw [hs k]; ring
    rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 k)]
    have h2 : ‖z ^ k - s k‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, hz1, one_pow]; linarith [hsb k]
    calc lam k * ‖z ^ k - s k‖ ≤ 2 / ((k : ℝ) + 2) * 2 :=
          mul_le_mul (hb k).2.2.1 h2 (norm_nonneg _) (by positivity)
      _ = 4 / ((k : ℝ) + 2) := by ring
  have hterm : Tendsto (fun k => ‖Es (k + 1) * (s (k + 1) - s k)‖) atTop (𝓝 0) := by
    have h2 := hEs.mul_const 4
    rw [zero_mul] at h2
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h2
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hstep k) (norm_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc']
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hces := (hterm.cesaro).comp (tendsto_add_atTop_nat 1)
  -- assemble
  have hmain : ∀ n : ℕ, expSum lam θ n - expMean e θ n
      = ((n : ℂ) + 1)⁻¹ * ∑ k ∈ range (n + 1), z ^ k - ((n : ℂ) + 1)⁻¹ * s (n + 1)
        - (((n : ℂ) + 1)⁻¹ * Es (n + 1) * s (n + 1)
          - ((n : ℂ) + 1)⁻¹ * ∑ k ∈ range (n + 1), Es (k + 1) * (s (k + 1) - s k)) := by
    intro n
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h2 := hsum (n + 1)
    rw [habel (n + 1)] at h2
    have h3 : ∑ k ∈ range (n + 1), (1 + e k : ℂ) * z ^ k
        = ∑ k ∈ range (n + 1), z ^ k + ∑ k ∈ range (n + 1), (e k : ℂ) * z ^ k := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
    rw [h3] at h2
    have h4 : expMean e θ n = ((n : ℂ) + 1)⁻¹ * ∑ k ∈ range (n + 1), (e k : ℂ) * z ^ k := by
      unfold expMean; simp only [exp_pow]; rfl
    rw [expSum_eq, h4]
    have h5 : s (n + 1) = ((n : ℂ) + 1)⁻¹ * (((n + 1 : ℕ) : ℂ) + 1) * s (n + 1)
        - ((n : ℂ) + 1)⁻¹ * s (n + 1) := by push_cast; field_simp; ring
    rw [mul_assoc, h2] at h5
    show s (n + 1) - _ = _
    linear_combination h5
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hnorm : ∀ n : ℕ, ‖((n : ℂ) + 1)⁻¹‖ = ((n : ℝ) + 1)⁻¹ := fun n => by
    have := Complex.norm_natCast (n + 1); push_cast at this; rw [norm_inv, this]
  have t1 := mean_pow hz1 hzne
  have t2 : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ * s (n + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hinv
    rw [norm_mul, hnorm]
    exact mul_le_of_le_one_right (by positivity) (hsb _)
  have t3 : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ * Es (n + 1) * s (n + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hEs
    rw [norm_mul, norm_mul, hnorm, div_eq_inv_mul]
    exact mul_le_of_le_one_right (by positivity) (hsb _)
  have t4 : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ *
      ∑ k ∈ range (n + 1), Es (k + 1) * (s (k + 1) - s k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hces
    rw [norm_mul, hnorm]
    show _ ≤ (((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i ∈ range (n + 1), ‖Es (i + 1) * (s (i + 1) - s i)‖
    push_cast
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have t := (t1.sub t2).sub (t3.sub t4)
  simp only [sub_zero] at t
  exact t.congr fun n => (hmain n).symm

/-- **Proposition 4.3**, second part. -/
theorem perturb_acceptable_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hdim : 2 ≤ Module.rank ℝ H) {c : ℝ} (hc1 : c < 1) {e : ℕ → ℝ}
    (he : ∀ n, |e n| ≤ c) (hmean : Tendsto (expMean e 0) atTop (𝓝 0)) :
    Acceptable H (fun n => (1 + e n) / ((n : ℝ) + 2)) ↔
      ∀ θ ∈ Set.Ioo 0 (2 * Real.pi), Tendsto (expMean e θ) atTop (𝓝 0) := by
  have hb := perturb_bounds hc1 he
  rw [acceptable_iff hdim (fun n => ⟨(hb n).1.le, (hb n).2.1.le⟩) ⟨0, (hb 0).1.ne'⟩]
  refine forall₂_congr fun θ hθ => ?_
  have h := perturb_expSum hc1 he hmean hθ
  constructor
  · intro h2; simpa using h2.sub h
  · intro h2; simpa using h.add h2

/-! ### Examples (Corollary 4.4) -/

section Cosine

variable {c φ : ℝ}

lemma expMean_cos (c φ θ : ℝ) (n : ℕ) : expMean (fun k => c * Real.cos (k * φ)) θ n
    = (c / 2 : ℂ) * (((n : ℂ) + 1)⁻¹ * ∑ k ∈ range (n + 1), Complex.exp (-((θ - φ : ℝ) * Complex.I)) ^ k
      + ((n : ℂ) + 1)⁻¹ * ∑ k ∈ range (n + 1), Complex.exp (-((θ + φ : ℝ) * Complex.I)) ^ k) := by
  unfold expMean
  rw [← mul_add, ← sum_add_distrib, mul_left_comm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← exp_pow, ← exp_pow]
  push_cast
  rw [Complex.cos]
  have e1 : Complex.exp (-(k * (θ - φ) * Complex.I))
      = Complex.exp (k * φ * Complex.I) * Complex.exp (-(k * θ * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : Complex.exp (-(k * (θ + φ) * Complex.I))
      = Complex.exp (-(k * φ) * Complex.I) * Complex.exp (-(k * θ * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [e1, e2]; ring

lemma expMean_cos_tendsto (c : ℝ) {θ : ℝ} (h1 : ¬ ∃ n : ℤ, θ - φ = n * (2 * Real.pi))
    (h2 : ¬ ∃ n : ℤ, θ + φ = n * (2 * Real.pi)) :
    Tendsto (expMean (fun k => c * Real.cos (k * φ)) θ) atTop (𝓝 0) := by
  have h3 := ((mean_pow (norm_exp_neg _) (exp_ne_one h1)).add
    (mean_pow (norm_exp_neg _) (exp_ne_one h2))).const_mul (c / 2 : ℂ)
  rw [add_zero, mul_zero] at h3
  exact h3.congr fun n => (expMean_cos c φ θ n).symm

lemma cos_bound (hc0 : 0 < c) (n : ℕ) : |c * Real.cos (n * φ)| ≤ c := by
  rw [abs_mul, abs_of_pos hc0]
  exact mul_le_of_le_one_right hc0.le (Real.abs_cos_le_one _)

lemma cos_mean (hφ : φ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Tendsto (expMean (fun k => c * Real.cos (k * φ)) 0) atTop (𝓝 0) := by
  refine expMean_cos_tendsto c ?_ (by rw [zero_add]; exact not_int_mul hφ)
  rintro ⟨n, hn⟩
  exact not_int_mul hφ ⟨-n, by push_cast; linarith⟩

/-- **Corollary 4.4 (iii)**: the sequence `(1 + c cos (n φ)) / (n + 2)` is not acceptable, and the
iteration diverges for the rotation by `φ`. -/
theorem cosine_not_acceptable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hdim : 2 ≤ Module.rank ℝ H) (hc0 : 0 < c) (hc1 : c < 1)
    (hφ : φ ∈ Set.Ioo 0 (2 * Real.pi)) :
    ¬ Acceptable H (fun n => (1 + c * Real.cos (n * φ)) / ((n : ℝ) + 2)) ∧
    ∀ e₁ e₂ : H, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = (0 : ℝ) → ∀ x : ℕ → H, x 0 = 0 →
      IsHalpern (fun n => (1 + c * Real.cos (n * φ)) / ((n : ℝ) + 2)) (rotMap e₁ e₂ φ) e₁ x →
      ¬ ∃ l, Tendsto x atTop (𝓝 l) := by
  have hb := cos_bound (φ := φ) hc0
  have hnot : ¬ Tendsto (expMean (fun k => c * Real.cos (k * φ)) φ) atTop (𝓝 0) := by
    intro h
    have h1 : ∀ n : ℕ, ((n : ℂ) + 1)⁻¹ * ∑ k ∈ range (n + 1),
        Complex.exp (-((φ - φ : ℝ) * Complex.I)) ^ k = 1 := by
      intro n
      have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      simp [this]
    have hcC : (c / 2 : ℂ) ≠ 0 := by
      have : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
      simpa using this
    have h2 : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ * ∑ k ∈ range (n + 1),
        Complex.exp (-((φ + φ : ℝ) * Complex.I)) ^ k) atTop (𝓝 (-1)) := by
      have h3 := (h.const_mul (c / 2 : ℂ)⁻¹).sub_const 1
      rw [mul_zero, zero_sub] at h3
      refine h3.congr fun n => ?_
      rw [expMean_cos, h1, inv_mul_cancel_left₀ hcC]; ring
    by_cases hw : Complex.exp (-((φ + φ : ℝ) * Complex.I)) = 1
    · have h3 : ∀ n : ℕ, ((n : ℂ) + 1)⁻¹ * ∑ k ∈ range (n + 1),
          Complex.exp (-((φ + φ : ℝ) * Complex.I)) ^ k = 1 := by
        intro n
        have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        rw [hw]; simp [this]
      simp only [h3] at h2
      have := tendsto_nhds_unique h2 tendsto_const_nhds
      norm_num at this
    · have := tendsto_nhds_unique h2 (mean_pow (norm_exp_neg _) hw)
      norm_num at this
  have hexp : ¬ Tendsto (expSum (fun n => (1 + c * Real.cos (n * φ)) / ((n : ℝ) + 2)) φ) atTop (𝓝 0) := by
    intro h
    have h1 := perturb_expSum hc1 hb (cos_mean hφ) hφ
    apply hnot
    simpa using h.sub h1
  have hp := perturb_bounds hc1 hb
  constructor
  · intro h
    exact hexp ((acceptable_iff hdim (fun n => ⟨(hp n).1.le, (hp n).2.1.le⟩) ⟨0, (hp 0).1.ne'⟩).1 h φ hφ)
  · rintro e₁ e₂ h11 h22 h12 x hx0 hx ⟨l, hl⟩
    have hlam0 : Tendsto (fun n : ℕ => (1 + c * Real.cos (n * φ)) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      exact squeeze_zero (fun n => (hp n).1.le) (fun n => (hp n).2.2.1) h1
    have h1 : Tendsto (fun n => x (n + 1)) atTop (𝓝 ((0 : ℝ) • e₁ + (1 - 0 : ℝ) • rotMap e₁ e₂ φ l)) := by
      refine ((hlam0.smul_const e₁).add ((hlam0.const_sub 1).smul
        (((rotMap_lip h11 h22 h12 φ).continuous.tendsto l).comp hl))).congr fun n => (hx n).symm
    rw [zero_smul, zero_add, sub_zero, one_smul] at h1
    have h2 := tendsto_nhds_unique h1 (hl.comp (tendsto_add_atTop_nat 1))
    rw [rotMap_fixed h11 h22 h12 hφ h2] at hl
    apply hexp
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 := (hl.comp (tendsto_add_atTop_nat 1)).norm
    rw [norm_zero] at h3
    exact h3.congr fun n => expSum_of_rotation h11 h22 h12 hx0 hx n

/-- Suzuki's condition is not sufficient: for irrational `φ / 2π` it holds for the cosine sequence. -/
theorem cosine_suzuki (hc0 : 0 < c) (hc1 : c < 1) (hφ : φ ∈ Set.Ioo 0 (2 * Real.pi))
    (hirr : Irrational (φ / (2 * Real.pi))) : ∀ m, 2 ≤ m → ∀ r < m,
      Tendsto (residue (fun n => (1 + c * Real.cos (n * φ)) / ((n : ℝ) + 2)) m r) atTop (𝓝 (1 / m)) := by
  have hb := cos_bound (φ := φ) hc0
  have hp := perturb_bounds hc1 hb
  have hpi := Real.two_pi_pos
  refine (suzuki_iff_rational (fun n => (hp n).1.le) (fun n => (hp n).2.1.le) ⟨0, (hp 0).1.ne'⟩).2 ?_
  intro q hq0 hq1
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hq1' : (q : ℝ) < 1 := by exact_mod_cast hq1
  have hθ : 2 * Real.pi * (q : ℝ) ∈ Set.Ioo 0 (2 * Real.pi) := ⟨by positivity, by nlinarith⟩
  have h1 := perturb_expSum hc1 hb (cos_mean hφ) hθ
  have h2 : Tendsto (expMean (fun k => c * Real.cos (k * φ)) (2 * Real.pi * q)) atTop (𝓝 0) := by
    refine expMean_cos_tendsto c ?_ ?_
    · rintro ⟨n, hn⟩
      refine hirr ⟨q - n, ?_⟩
      rw [eq_div_iff hpi.ne']; push_cast; linarith
    · rintro ⟨n, hn⟩
      refine hirr ⟨n - q, ?_⟩
      rw [eq_div_iff hpi.ne']; push_cast; linarith
  simpa using h1.add h2

end Cosine

/-! ### The Thue-Morse sequence -/

lemma tm_even (n : ℕ) : tm (2 * n) = tm n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · rfl
  · unfold tm; rw [Nat.digits_def' (by norm_num) (by omega)]; simp

lemma tm_odd (n : ℕ) : tm (2 * n + 1) = -tm n := by
  unfold tm
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2, List.sum_cons, pow_add]; ring

lemma abs_tm (n : ℕ) : |tm n| = 1 := by unfold tm; rw [abs_pow]; simp

/-- The Thue-Morse polynomials. -/
noncomputable def tmPoly (n : ℕ) (z : ℂ) : ℂ := ∑ k ∈ range n, (tm k : ℂ) * z ^ k

lemma tmPoly_two (n : ℕ) (z : ℂ) : tmPoly (2 * n) z = (1 - z) * tmPoly n (z ^ 2) := by
  unfold tmPoly
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ,
      tm_odd, tm_even, ← pow_mul]
    push_cast; ring

lemma quartic_bound {z : ℂ} (hz : ‖z‖ = 1) : ‖(1 - z) * (1 - z ^ 2)‖ ≤ 3.1 := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.sq_norm z; rw [hz, Complex.normSq_apply] at this; linarith
  have e : (1 - z) * (1 - z ^ 2) = (1 - z) * (1 - z) * (1 + z) := by ring
  have h2 : ‖(1 : ℂ) - z‖ ^ 2 = 2 - 2 * z.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; linarith
  have h3 : ‖(1 : ℂ) + z‖ ^ 2 = 2 + 2 * z.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; linarith
  have h4 : z.re ≤ 1 := by nlinarith [mul_self_nonneg z.im]
  refine le_of_sq_le_sq ?_ (by norm_num)
  have h5 : ‖(1 - z) * (1 - z ^ 2)‖ ^ 2 = (2 - 2 * z.re) ^ 2 * (2 + 2 * z.re) := by
    rw [e, norm_mul, norm_mul, mul_pow, mul_pow, h2, h3]; ring
  rw [h5]
  nlinarith [mul_nonneg (sq_nonneg (z.re + 1 / 3)) (show (0 : ℝ) ≤ 5 / 3 - z.re by linarith)]

/-- The Thue-Morse polynomials are `o(n)`, uniformly on the circle. -/
lemma tmPoly_bound (m : ℕ) : ∃ K : ℝ, ∀ (n : ℕ) (z : ℂ), ‖z‖ = 1 →
    ‖tmPoly n z‖ ≤ (3.1 / 4) ^ m * n + K := by
  induction m with
  | zero =>
    refine ⟨0, fun n z hz => ?_⟩
    refine (norm_sum_le _ _).trans ?_
    have : ∀ k ∈ range n, ‖(tm k : ℂ) * z ^ k‖ = 1 := fun k _ => by
      rw [norm_mul, norm_pow, hz, Complex.norm_real, Real.norm_eq_abs, abs_tm]; simp
    rw [sum_congr rfl this]; simp
  | succ m ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨3.1 * K + 3, fun n z hz => ?_⟩
    have h1 : tmPoly (4 * (n / 4)) z = (1 - z) * (1 - z ^ 2) * tmPoly (n / 4) (z ^ 4) := by
      rw [show 4 * (n / 4) = 2 * (2 * (n / 4)) by ring, tmPoly_two, tmPoly_two, ← pow_mul]; ring
    have h2 : ‖tmPoly (4 * (n / 4)) z‖ ≤ 3.1 * ((3.1 / 4) ^ m * (n / 4 : ℕ) + K) := by
      rw [h1, norm_mul]
      exact mul_le_mul (quartic_bound hz) (hK _ _ (by rw [norm_pow, hz, one_pow])) (norm_nonneg _)
        (by norm_num)
    have h3 : tmPoly n z = tmPoly (4 * (n / 4)) z + ∑ k ∈ Ico (4 * (n / 4)) n, (tm k : ℂ) * z ^ k := by
      unfold tmPoly; rw [sum_range_add_sum_Ico _ (by omega)]
    have h4 : ‖∑ k ∈ Ico (4 * (n / 4)) n, (tm k : ℂ) * z ^ k‖ ≤ 3 := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ k ∈ Ico (4 * (n / 4)) n, ‖(tm k : ℂ) * z ^ k‖ = 1 := fun k _ => by
        rw [norm_mul, norm_pow, hz, Complex.norm_real, Real.norm_eq_abs, abs_tm]; simp
      rw [sum_congr rfl this]
      simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      exact_mod_cast (by omega : n - 4 * (n / 4) ≤ 3)
    have h5 : ((n / 4 : ℕ) : ℝ) ≤ n / 4 := Nat.cast_div_le
    have h6 : (3.1 : ℝ) * ((3.1 / 4) ^ m * (n / 4 : ℕ)) ≤ (3.1 / 4) ^ (m + 1) * n := by
      calc (3.1 : ℝ) * ((3.1 / 4) ^ m * (n / 4 : ℕ)) ≤ 3.1 * ((3.1 / 4) ^ m * (n / 4)) := by gcongr
        _ = _ := by rw [pow_succ]; ring
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    linarith

lemma tm_mean (c θ : ℝ) : Tendsto (expMean (fun k => c * tm k) θ) atTop (𝓝 0) := by
  have key : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ *
      ‖tmPoly (n + 1) (Complex.exp (-(θ * Complex.I)))‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (3.1 / 4 : ℝ) < 1 by norm_num)
    obtain ⟨K, hK⟩ := tmPoly_bound m
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * |K|) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const |K|
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have h2 := hK (n + 1) _ (norm_exp_neg θ)
    have h3 := hN n hn
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc _ ≤ ((n : ℝ) + 1)⁻¹ * ((3.1 / 4) ^ m * ((n + 1 : ℕ) : ℝ) + |K|) :=
          mul_le_mul_of_nonneg_left (h2.trans (by linarith [le_abs_self K])) (by positivity)
      _ = (3.1 / 4) ^ m + 1 / ((n : ℝ) + 1) * |K| := by push_cast; field_simp
      _ < ε := by linarith
  have h2 := key.const_mul |c|
  rw [mul_zero] at h2
  refine squeeze_zero_norm (fun n => le_of_eq ?_) h2
  have h3 : ‖((n : ℂ) + 1)⁻¹‖ = ((n : ℝ) + 1)⁻¹ := by
    have := Complex.norm_natCast (n + 1); push_cast at this; rw [norm_inv, this]
  have h4 : expMean (fun k => c * tm k) θ n
      = c * (((n : ℂ) + 1)⁻¹ * tmPoly (n + 1) (Complex.exp (-(θ * Complex.I)))) := by
    unfold expMean tmPoly
    simp only [exp_pow, mul_sum]
    exact sum_congr rfl fun k _ => by push_cast; ring
  rw [h4, norm_mul, norm_mul, h3, Complex.norm_real, Real.norm_eq_abs]

/-- **Corollary 4.4 (i)**: the sequence `(1 + c t_n) / (n + 2)` is acceptable, and Wittmann's condition
fails for it. -/
theorem thueMorse_acceptable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hdim : 2 ≤ Module.rank ℝ H) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Acceptable H (fun n => (1 + c * tm n) / ((n : ℝ) + 2)) ∧
    ¬ Tendsto (weightVar fun n => (1 + c * tm n) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  have hb : ∀ n, |c * tm n| ≤ c := fun n => by rw [abs_mul, abs_tm, mul_one, abs_of_pos hc0]
  have hp := perturb_bounds hc1 hb
  refine ⟨(perturb_acceptable_iff hdim hc1 hb (tm_mean c 0)).2 fun θ _ => tm_mean c θ, ?_⟩
  set lam : ℕ → ℝ := fun n => (1 + c * tm n) / ((n : ℝ) + 2) with hlam
  have h0 : ∀ n, 0 ≤ lam n := fun n => (hp n).1.le
  have h1 : ∀ n, lam n ≤ 1 := fun n => (hp n).2.1.le
  have hlam0 : Tendsto lam atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact squeeze_zero h0 (fun n => (hp n).2.2.1) h2
  intro h
  have hv := (known_conditions h0 h1 hlam0 (perturb_not_summable hc1 hb)).1.1 h
  -- the variation at odd steps
  have hodd : ∀ j : ℕ, 2 * c / (2 * (j : ℝ) + 3) - 2 / ((2 * (j : ℝ) + 2) * (2 * j + 3))
      ≤ |lam (2 * j + 1) - lam (2 * j)| := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e1 : lam (2 * j + 1) - lam (2 * j) = -(2 * c * tm j / (2 * (j : ℝ) + 3)
        + (1 + c * tm j) / ((2 * (j : ℝ) + 2) * (2 * j + 3))) := by
      simp only [hlam]; rw [tm_odd, tm_even]; push_cast; field_simp; ring
    rw [e1, abs_neg]
    have h3 : |2 * c * tm j / (2 * (j : ℝ) + 3)| = 2 * c / (2 * (j : ℝ) + 3) := by
      rw [abs_div, abs_mul, abs_tm, mul_one, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have h4 : |(1 + c * tm j) / ((2 * (j : ℝ) + 2) * (2 * j + 3))|
        ≤ 2 / ((2 * (j : ℝ) + 2) * (2 * j + 3)) := by
      rw [abs_div, abs_of_pos (show 0 < (2 * (j : ℝ) + 2) * (2 * j + 3) by positivity)]
      gcongr
      obtain ⟨h5, h6⟩ := abs_le.1 (hb j)
      rw [abs_le]; constructor <;> linarith
    have h5 := abs_sub_abs_le_abs_sub (2 * c * tm j / (2 * (j : ℝ) + 3))
      (-((1 + c * tm j) / ((2 * (j : ℝ) + 2) * (2 * j + 3))))
    rw [abs_neg, sub_neg_eq_add, h3] at h5
    linarith
  -- growth of `v` along odd indices
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hv.eventually (gt_mem_nhds (show 0 < c / 16 by positivity)))
  obtain ⟨N', hN'⟩ := exists_nat_gt (2 / c)
  let M := N + N' + 1
  have hpv0 : ∀ n, 0 ≤ paramVar lam n := fun n =>
    sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (prod_mem h0 h1 _).1
  have hgrow : ∀ j, M ≤ j → paramVar lam (2 * j - 1) + c / 4 * (1 / ((j : ℝ) + 2))
      ≤ paramVar lam (2 * (j + 1) - 1) := by
    intro j hj
    have hj1 : 1 ≤ j := by omega
    have e1 : 2 * (j + 1) - 1 = (2 * j - 1) + 1 + 1 := by omega
    have e2 : 2 * j - 1 + 1 = 2 * j := by omega
    have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hjc : 2 / c < (j : ℝ) := hN'.trans_le (by exact_mod_cast (by omega : N' ≤ j))
    rw [div_lt_iff₀ hc0] at hjc
    rw [e1, paramVar_succ, paramVar_succ, e2]
    have h3 := hodd j
    have h4 := (hN (2 * j - 1) (by omega)).le
    have h5 := hpv0 (2 * j - 1)
    have h6 : lam (2 * j) ≤ 2 / (2 * (j : ℝ) + 2) := by
      refine (hp (2 * j)).2.2.1.trans (le_of_eq ?_)
      rw [Nat.cast_mul, Nat.cast_two]
    have h7 : lam (2 * j + 1) ≤ 2 / (2 * (j : ℝ) + 2) := by
      refine (hp (2 * j + 1)).2.2.1.trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
      push_cast; linarith
    have h8 := h0 (2 * j)
    have h9 := h0 (2 * j + 1)
    have h10 := abs_nonneg (lam (2 * j) - lam (2 * j - 1))
    have h11 := h1 (2 * j + 1)
    set v := paramVar lam (2 * j - 1)
    set a := 2 / (2 * (j : ℝ) + 2) with ha
    have h12 : (1 - 2 * a) * v ≤ (1 - lam (2 * j + 1)) * ((1 - lam (2 * j)) * v
        + |lam (2 * j) - lam (2 * j - 1)|) := by
      have h13 : 0 ≤ (1 - lam (2 * j + 1)) * |lam (2 * j) - lam (2 * j - 1)| :=
        mul_nonneg (by linarith) h10
      have h14 : 1 - 2 * a ≤ (1 - lam (2 * j + 1)) * (1 - lam (2 * j)) := by nlinarith
      have h15 := mul_le_mul_of_nonneg_right h14 h5
      linarith
    have ha0 : 0 ≤ a := by positivity
    have h13 : 2 * a * v ≤ 2 * a * (c / 16) := mul_le_mul_of_nonneg_left h4 (by linarith)
    have h14 : c / 4 * (1 / ((j : ℝ) + 2)) + 2 * a * (c / 16)
        ≤ 2 * c / (2 * (j : ℝ) + 3) - 2 / ((2 * (j : ℝ) + 2) * (2 * j + 3)) := by
      have h15 : 2 / ((2 * (j : ℝ) + 2) * (2 * j + 3)) ≤ c / (2 * (j : ℝ) + 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hc0 (show (0 : ℝ) < 2 * j + 3 by positivity)]
      have h16 : c / 4 * (1 / ((j : ℝ) + 2)) + 2 * a * (c / 16) ≤ c / (2 * (j : ℝ) + 3) := by
        rw [ha]
        have e3 : c / 4 * (1 / ((j : ℝ) + 2)) + 2 * (2 / (2 * (j : ℝ) + 2)) * (c / 16)
            = c * (1 / (4 * ((j : ℝ) + 2)) + 1 / (8 * ((j : ℝ) + 1))) := by field_simp; ring
        rw [e3, div_eq_mul_one_div c]
        refine mul_le_mul_of_nonneg_left ?_ hc0.le
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h17 : 2 * c / (2 * (j : ℝ) + 3) = c / (2 * (j : ℝ) + 3) + c / (2 * (j : ℝ) + 3) := by ring
      linarith
    linarith
  have hsum : ∀ n, c / 4 * ∑ i ∈ range n, 1 / (((M + i : ℕ) : ℝ) + 2) ≤ paramVar lam (2 * (M + n) - 1) := by
    intro n
    induction n with
    | zero => simpa using hpv0 _
    | succ n ih =>
      have h3 := hgrow (M + n) (by omega)
      rw [sum_range_succ, mul_add]
      have e1 : 2 * (M + (n + 1)) - 1 = 2 * (M + n + 1) - 1 := by omega
      rw [e1]; linarith
  have hns : ¬ Summable fun i : ℕ => 1 / (((M + i : ℕ) : ℝ) + 2) := by
    intro hsm
    refine (summable_nat_add_iff (M + 2)).not.2 Real.not_summable_one_div_natCast (hsm.congr fun n => ?_)
    push_cast; congr 1; ring
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun i => by positivity).1 hns
  obtain ⟨n, hn⟩ := (ht.eventually_ge_atTop 1).exists
  have h3 := hsum n
  have h4 := hN (2 * (M + n) - 1) (by omega)
  nlinarith

end HalpernHilbert
