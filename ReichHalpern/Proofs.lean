module

public import ReichHalpern.Defs

@[expose] public section

/-!
# Reich's problem on the Halpern iteration

Formalization of B. Dumitru, *A negative answer to a problem of Reich on the Halpern iteration*.

| Paper | Lean |
|---|---|
| Theorem 1.1 | `halpern_not_smooth`, `halpern_not_smooth_divergent` |
| Corollary 1.2 | `not_reichSequence`, `reich_problem_negative` |
| Corollary 1.2, listed spaces | `not_smooth_max_plane`, `not_smooth_c0`, `not_smooth_l1`, `not_smooth_linfty`, `not_smooth_L1`, `not_smooth_continuousMap` |
| Corollary 1.3, in every normed space | `smooth_tfae` |
| Proposition 1.4 | `explicitMap_prop` |
| Proposition 3.1 | `sinMap_path`, `sinMap_path_diverges`, `sinMap_cluster` |
| Proposition 5.1 | `exists_renorm` |
| Proposition 5.2 | `exists_good_parameters` |

The statements that no sequence works are proved for parameters in `[0, 1]`, which includes Remark 4.4.
-/

open Filter Topology Finset

namespace ReichHalpern

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The compact convex set used in all constructions: the unit ball of `span {e, u}`. -/
def planeBall (e u : E) : Set E :=
  Metric.closedBall 0 1 ∩ (Submodule.span ℝ {e, u} : Submodule ℝ E)

lemma isCompact_planeBall (e u : E) : IsCompact (planeBall e u) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ ({e, u} : Set E)) :=
    FiniteDimensional.span_of_finite ℝ (by simp)
  have : ProperSpace (Submodule.span ℝ ({e, u} : Set E)) := FiniteDimensional.proper ℝ _
  have h := (isCompact_closedBall (0 : Submodule.span ℝ ({e, u} : Set E)) 1).image
    continuous_subtypeVal
  convert h using 1
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨z, h2⟩, by simpa using h1, rfl⟩
  · rintro ⟨w, h1, rfl⟩
    exact ⟨by simpa using h1, w.2⟩

lemma convex_planeBall (e u : E) : Convex ℝ (planeBall e u) :=
  (convex_closedBall 0 1).inter (Submodule.convex _)

lemma planeBall_dim (e u : E) :
    ∃ V : Submodule ℝ E, Module.Finite ℝ V ∧ Module.finrank ℝ V ≤ 2 ∧ planeBall e u ⊆ V := by
  classical
  refine ⟨Submodule.span ℝ {e, u}, FiniteDimensional.span_of_finite ℝ (by simp), ?_,
    fun z hz => hz.2⟩
  have h := finrank_span_finset_le_card (R := ℝ) ({e, u} : Finset E)
  rw [coe_insert, coe_singleton] at h
  exact h.trans card_le_two

lemma smul_mem_planeBall {e u : E} (he : ‖e‖ = 1) {c : ℝ} (hc : |c| ≤ 1) :
    c • e ∈ planeBall e u := by
  refine ⟨?_, Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩
  simp [norm_smul, he, hc]

/-! ### The profile function -/

lemma exists_profile {ι : Type*} [Nonempty ι] (s a : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (ha : ∀ i, 1 / 4 ≤ a i ∧ a i ≤ 3 / 4) (h0 : ∃ i, s i = 0)
    (hsep : ∀ i k, a i = a k ∨ 3 * s i ≤ s k ∨ 3 * s k ≤ s i) :
    ∃ h : ℝ → ℝ, h 0 = 0 ∧ (∀ x y, x ≤ y → 0 ≤ h y - h x ∧ h y - h x ≤ y - x) ∧
      ∀ i, h (s i) = a i * s i := by
  have hbdd : ∀ t, BddBelow (Set.range fun i => a i * s i + max (t - s i) 0) := by
    intro t
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    have := mul_nonneg (by linarith [(ha i).1] : (0 : ℝ) ≤ a i) (hs i)
    have := le_max_right (t - s i) 0
    dsimp only
    linarith
  have hval : ∀ k, (⨅ i, (a i * s i + max (s k - s i) 0)) = a k * s k := by
    intro k
    apply le_antisymm
    · refine (ciInf_le (hbdd (s k)) k).trans ?_
      simp
    · refine le_ciInf fun i => ?_
      have h1 := le_max_left (s k - s i) 0
      have h2 := le_max_right (s k - s i) 0
      have hi := ha i
      have hk := ha k
      have si := hs i
      have sk := hs k
      rcases hsep i k with h | h | h
      · rw [h]
        rcases le_total (s i) (s k) with h' | h'
        · nlinarith
        · nlinarith
      · nlinarith
      · nlinarith
  refine ⟨fun t => ⨅ i, (a i * s i + max (t - s i) 0), ?_, ?_, hval⟩
  · obtain ⟨i, hi⟩ := h0
    have := hval i
    rw [hi] at this
    simpa using this
  · intro x y hxy
    constructor
    · have : (⨅ i, (a i * s i + max (x - s i) 0)) ≤ ⨅ i, (a i * s i + max (y - s i) 0) :=
        ciInf_mono (hbdd x) fun i => by gcongr
      dsimp only
      linarith
    · have : (⨅ i, (a i * s i + max (y - s i) 0)) - (y - x)
          ≤ ⨅ i, (a i * s i + max (x - s i) 0) := by
        refine le_ciInf fun i => ?_
        have h1 := ciInf_le (hbdd y) i
        have h2 : max (y - s i) 0 ≤ max (x - s i) 0 + (y - x) := by
          apply max_le
          · linarith [le_max_left (x - s i) 0]
          · linarith [le_max_right (x - s i) 0]
        linarith
      dsimp only
      linarith

/-! ### The map `z ↦ φ z • e` -/

/-- The scalar function defining the map. -/
noncomputable def phi (p q : E →L[ℝ] ℝ) (r : ℝ) (h : ℝ → ℝ) (z : E) : ℝ :=
  p z - r * h ((p z - q z) / r)

lemma abs_apply_le {p : E →L[ℝ] ℝ} (hp : ‖p‖ ≤ 1) (z : E) : |p z| ≤ ‖z‖ := by
  have := p.le_opNorm z
  rw [Real.norm_eq_abs] at this
  nlinarith [norm_nonneg z]

lemma phi_sub_le {p q : E →L[ℝ] ℝ} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) {r : ℝ} (hr : 0 < r)
    {h : ℝ → ℝ} (hh : ∀ x y, x ≤ y → 0 ≤ h y - h x ∧ h y - h x ≤ y - x) (z w : E) :
    |phi p q r h z - phi p q r h w| ≤ ‖z - w‖ := by
  have ha := abs_le.1 (abs_apply_le hp (z - w))
  have hb := abs_le.1 (abs_apply_le hq (z - w))
  rw [map_sub] at ha hb
  have key : ∀ g : ℝ, r * (g / r) = g := fun g => by field_simp
  have k1 := key (p z - q z)
  have k2 := key (p w - q w)
  unfold phi
  rw [abs_le]
  rcases le_total ((p z - q z) / r) ((p w - q w) / r) with hle | hle
  · obtain ⟨h1, h2⟩ := hh _ _ hle
    have h3 := mul_nonneg hr.le h1
    have h4 := mul_le_mul_of_nonneg_left h2 hr.le
    constructor <;> nlinarith
  · obtain ⟨h1, h2⟩ := hh _ _ hle
    have h3 := mul_nonneg hr.le h1
    have h4 := mul_le_mul_of_nonneg_left h2 hr.le
    constructor <;> nlinarith

/-! ### Choice of the blocks -/

lemma exists_blocks {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n ∧ lam n < 1)
    (h0 : Tendsto lam atTop (𝓝 0)) (hs : ¬ Summable lam) :
    ∃ a b : ℕ → ℕ, (∀ j, a j < b j) ∧ (∀ j, b j ≤ a (j + 1)) ∧
      (∀ j : ℕ, (j : ℝ) ≤ ∑ n ∈ Ico (a j) (b j), lam n) ∧
      ∀ i j, i < j → ∀ m n, m < b i → a j ≤ n → 3 * lam n ≤ lam m := by
  have hA : ∀ b : ℕ, ∃ a, b ≤ a ∧ ∀ n, a ≤ n → ∀ m, m < b → 3 * lam n ≤ lam m := by
    intro b
    have : ∀ᶠ n in atTop, ∀ m ∈ range b, 3 * lam n ≤ lam m := by
      rw [Filter.eventually_all_finset]
      intro m _
      have h1 : Tendsto (fun n => 3 * lam n) atTop (𝓝 (3 * 0)) := h0.const_mul 3
      rw [mul_zero] at h1
      exact (h1.eventually (gt_mem_nhds (hlam m).1)).mono fun n hn => hn.le
    obtain ⟨N, hN⟩ := eventually_atTop.1 this
    exact ⟨max b N, le_max_left _ _, fun n hn m hm =>
      hN n (le_trans (le_max_right _ _) hn) m (mem_range.2 hm)⟩
  have hB : ∀ N K : ℕ, ∃ b, N < b ∧ (K : ℝ) ≤ ∑ n ∈ Ico N b, lam n := by
    intro N K
    have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => (hlam n).1.le).1 hs
    obtain ⟨b, hb1, hb2⟩ :=
      ((ht.eventually_ge_atTop ((K : ℝ) + ∑ i ∈ range N, lam i)).and
        (eventually_gt_atTop N)).exists
    refine ⟨b, hb2, ?_⟩
    rw [Finset.sum_Ico_eq_sub _ hb2.le]
    linarith
  choose A hA1 hA2 using hA
  choose B hB1 hB2 using hB
  let F : ℕ → ℕ := fun j => Nat.rec 0 (fun j Fj => B (A Fj) j) j
  have hF : ∀ j, F (j + 1) = B (A (F j)) j := fun j => rfl
  have hFlt : ∀ j, A (F j) < F (j + 1) := fun j => by rw [hF]; exact hB1 _ _
  have hmono : StrictMono F := strictMono_nat_of_lt_succ fun j => (hA1 (F j)).trans_lt (hFlt j)
  refine ⟨fun j => A (F j), fun j => F (j + 1), hFlt, fun j => hA1 _, fun j => ?_, ?_⟩
  · have := hB2 (A (F j)) j
    rwa [← hF] at this
  · intro i j hij m n hm hn
    exact hA2 (F j) n hn m (hm.trans_le (hmono.monotone hij))

/-! ### Divergence when `lam → 0` and `∑ lam = ∞` -/

theorem exists_divergent {p q : E →L[ℝ] ℝ} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) {e u : E}
    (he : ‖e‖ = 1) (hpe : p e = 1) (hqe : q e = 1) (hu : ‖u‖ ≤ 1) (hpq : q u < p u)
    {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n ∧ lam n < 1)
    (h0 : Tendsto lam atTop (𝓝 0)) (hs : ¬ Summable lam) :
    ∃ T : E → E, Set.MapsTo T (planeBall e u) (planeBall e u) ∧ LipschitzWith 1 T ∧
      (∀ z, T (T z) = T z) ∧ ∀ x : ℕ → E, x 0 ∈ planeBall e u → IsHalpern lam T u x →
        (¬ ∃ l, Tendsto x atTop (𝓝 l)) ∧ Tendsto (fun n => ‖x n - T (x n)‖) atTop (𝓝 0) := by
  obtain ⟨a, b, hab, hba, hsum, hsep⟩ := exists_blocks hlam h0 hs
  set r := p u - q u with hr
  have hrpos : 0 < r := by linarith
  let al : ℕ → ℝ := fun j => if Even j then 1 / 4 else 3 / 4
  have hal : ∀ j, 1 / 4 ≤ al j ∧ al j ≤ 3 / 4 := by
    intro j
    by_cases hj : Even j <;> simp only [al, hj, ite_true, ite_false] <;> norm_num
  classical
  let inb : ℕ × ℕ → Prop := fun i => a i.1 ≤ i.2 ∧ i.2 < b i.1
  let s : ℕ × ℕ → ℝ := fun i => if inb i then lam i.2 else 0
  have hs0 : ∀ i, 0 ≤ s i := by
    intro i
    by_cases hi : inb i
    · simp only [s, hi, ite_true]; exact (hlam _).1.le
    · simp only [s, hi, ite_false]; exact le_rfl
  obtain ⟨h, hh0, hh, hhs⟩ := exists_profile s (fun i => al i.1) hs0 (fun i => hal i.1)
    ⟨(0, b 0), by simp [s, inb]⟩ (by
      intro i k
      by_cases hi : inb i
      swap
      · right; left; simp only [s, hi, ite_false]; linarith [hs0 k]
      by_cases hk : inb k
      swap
      · right; right; simp only [s, hk, ite_false]; linarith [hs0 i]
      rcases lt_trichotomy i.1 k.1 with hik | hik | hik
      · right; right; simp only [s, hi, hk, ite_true]; exact hsep _ _ hik _ _ hi.2 hk.1
      · left; simp only [hik]
      · right; left; simp only [s, hi, hk, ite_true]; exact hsep _ _ hik _ _ hk.2 hi.1)
  have hhlam : ∀ j n, a j ≤ n → n < b j → h (lam n) = al j * lam n := by
    intro j n h1 h2
    have := hhs (j, n)
    have hin : inb (j, n) := ⟨h1, h2⟩
    simpa only [s, hin, ite_true] using this
  let φ : E → ℝ := phi p q r h
  have hφlip : ∀ z w, |φ z - φ w| ≤ ‖z - w‖ := phi_sub_le hp hq hrpos hh
  have hφ0 : φ 0 = 0 := by simp [φ, phi, hh0]
  have hφle : ∀ z, |φ z| ≤ ‖z‖ := fun z => by simpa [hφ0] using hφlip z 0
  have hφball : ∀ z ∈ planeBall e u, |φ z| ≤ 1 := fun z hz =>
    (hφle z).trans (by simpa using hz.1)
  have hmaps : Set.MapsTo (fun z => φ z • e) (planeBall e u) (planeBall e u) := fun z hz =>
    smul_mem_planeBall he (hφball z hz)
  have hucon : u ∈ planeBall e u := ⟨by simpa using hu, Submodule.subset_span (by simp)⟩
  refine ⟨fun z => φ z • e, hmaps, ?_, fun z => by simp [φ, phi, hpe, hqe, hh0], ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun z w => ?_
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, he, Real.norm_eq_abs]
    simpa using hφlip z w
  intro x hx0 hx
  have hxC : ∀ n, x n ∈ planeBall e u := by
    intro n
    induction n with
    | zero => exact hx0
    | succ n ih =>
      rw [hx n]
      exact convex_planeBall e u hucon (hmaps ih) (hlam n).1.le (by linarith [(hlam n).2]) (by ring)
  have hrec : ∀ n, φ (x (n + 1)) = lam n * p u + (1 - lam n) * φ (x n) - r * h (lam n) := by
    intro n
    have h1 : p (x (n + 1)) = lam n * p u + (1 - lam n) * φ (x n) := by
      rw [hx n]; simp [hpe]
    have h2 : q (x (n + 1)) = lam n * q u + (1 - lam n) * φ (x n) := by
      rw [hx n]; simp [hqe]
    have h3 : (p (x (n + 1)) - q (x (n + 1))) / r = lam n := by
      rw [h1, h2, div_eq_iff hrpos.ne']; rw [hr]; ring
    change p (x (n + 1)) - r * h ((p (x (n + 1)) - q (x (n + 1))) / r) = _
    rw [h3, h1]
  constructor
  swap
  · rw [← tendsto_add_atTop_iff_nat 1]
    have h1 : Tendsto (fun n => lam n * 4) atTop (𝓝 0) := by simpa using h0.mul_const 4
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h1
    have e1 : x (n + 1) - φ (x (n + 1)) • e = lam n • u - (lam n * p u) • e + (r * h (lam n)) • e := by
      rw [hrec n, hx n]; module
    have h2 := (hh 0 (lam n) (hlam n).1.le)
    rw [hh0, sub_zero, sub_zero] at h2
    have h3 := abs_le.1 ((abs_apply_le hp u).trans hu)
    have h4 := abs_le.1 ((abs_apply_le hq u).trans hu)
    have hl0 := (hlam n).1
    show ‖x (n + 1) - φ (x (n + 1)) • e‖ ≤ lam n * 4
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    rw [norm_smul, norm_smul, norm_smul, he, Real.norm_of_nonneg hl0.le,
      Real.norm_of_nonneg (mul_nonneg hrpos.le h2.1), Real.norm_eq_abs, abs_mul, abs_of_pos hl0]
    have h5 : |p u| ≤ 1 := (abs_apply_le hp u).trans hu
    have h6 : r * h (lam n) ≤ 2 * lam n := by
      calc r * h (lam n) ≤ 2 * h (lam n) := mul_le_mul_of_nonneg_right (by linarith) h2.1
        _ ≤ 2 * lam n := by linarith [h2.2]
    nlinarith [mul_le_mul_of_nonneg_left hu hl0.le, mul_le_mul_of_nonneg_left h5 hl0.le]
  rintro ⟨l, hl⟩
  let c : ℕ → ℝ := fun j => p u - r * al j
  have hc : ∀ j, |c j| ≤ 1 := by
    intro j
    have h1 := abs_le.1 ((abs_apply_le hp u).trans hu)
    have h2 := abs_le.1 ((abs_apply_le hq u).trans hu)
    obtain ⟨h3, h4⟩ := hal j
    simp only [c, hr]
    rw [abs_le]
    constructor <;> nlinarith
  have hblock : ∀ j n, a j ≤ n → n ≤ b j →
      |φ (x n) - c j| ≤ 2 * Real.exp (-∑ k ∈ Ico (a j) n, lam k) := by
    intro j n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _
      have := abs_sub (φ (x (a j))) (c j)
      simp only [Ico_self, sum_empty, neg_zero, Real.exp_zero, mul_one]
      linarith [hφball _ (hxC (a j)), hc j]
    | succ n hn ih =>
      intro hnb
      have ih := ih (by omega)
      have h1 : φ (x (n + 1)) - c j = (1 - lam n) * (φ (x n) - c j) := by
        rw [hrec n, hhlam j n hn (by omega)]; simp only [c]; ring
      have h2 : 0 < 1 - lam n := by linarith [(hlam n).2]
      rw [h1, abs_mul, abs_of_pos h2, Finset.sum_Ico_succ_top hn, neg_add, Real.exp_add]
      have h3 : 1 - lam n ≤ Real.exp (-lam n) := by linarith [Real.add_one_le_exp (-lam n)]
      calc (1 - lam n) * |φ (x n) - c j|
          ≤ Real.exp (-lam n) * (2 * Real.exp (-∑ k ∈ Ico (a j) n, lam k)) := by gcongr
        _ = _ := by ring
  have hend : Tendsto (fun j => φ (x (b j)) - c j) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => 2 * Real.exp (-(j : ℝ))) atTop (𝓝 (2 * 0)) :=
      ((Real.tendsto_exp_neg_atTop_nhds_zero).comp tendsto_natCast_atTop_atTop).const_mul 2
    rw [mul_zero] at h1
    refine squeeze_zero_norm (fun j => ?_) h1
    rw [Real.norm_eq_abs]
    refine (hblock j (b j) (hab j).le le_rfl).trans ?_
    have := hsum j
    gcongr
  have hφc : Continuous φ :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun z w => by
      rw [Real.dist_eq, dist_eq_norm]; simpa using hφlip z w).continuous
  have hbmono : StrictMono b := strictMono_nat_of_lt_succ fun j => (hba j).trans_lt (hab (j + 1))
  have hlim : Tendsto (fun j => φ (x (b j))) atTop (𝓝 (φ l)) :=
    ((hφc.tendsto l).comp hl).comp hbmono.tendsto_atTop
  have hclim : Tendsto c atTop (𝓝 (φ l)) := by
    have := hlim.sub hend
    simpa using this
  have hev : Tendsto (fun j : ℕ => c (2 * j)) atTop (𝓝 (φ l)) :=
    hclim.comp (strictMono_nat_of_lt_succ fun j => by omega).tendsto_atTop
  have hod : Tendsto (fun j : ℕ => c (2 * j + 1)) atTop (𝓝 (φ l)) :=
    hclim.comp (strictMono_nat_of_lt_succ fun j => by omega).tendsto_atTop
  have e1 : (fun j : ℕ => c (2 * j)) = fun _ => p u - r * (1 / 4) := by
    funext j; simp [c, al]
  have e2 : (fun j : ℕ => c (2 * j + 1)) = fun _ => p u - r * (3 / 4) := by
    funext j; simp [c, al]
  rw [e1] at hev
  rw [e2] at hod
  have g1 := tendsto_nhds_unique hev tendsto_const_nhds
  have g2 := tendsto_nhds_unique hod tendsto_const_nhds
  nlinarith

/-! ### Necessity of `lam → 0` and `∑ lam = ∞` -/

lemma prod_lower {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n ∧ lam n < 1) (hs : Summable lam) :
    ∃ P : ℝ, 0 < P ∧ ∀ n, P ≤ ∏ k ∈ range n, (1 - lam k) := by
  have hpos : ∀ n, 0 < ∏ k ∈ range n, (1 - lam k) := fun n =>
    prod_pos fun k _ => by linarith [(hlam k).2]
  have hanti : ∀ n, ∏ k ∈ range (n + 1), (1 - lam k) ≤ ∏ k ∈ range n, (1 - lam k) := by
    intro n
    rw [prod_range_succ]
    nlinarith [mul_nonneg (hpos n).le (hlam n).1]
  have hanti' : Antitone fun n => ∏ k ∈ range n, (1 - lam k) := antitone_nat_of_succ_le hanti
  obtain ⟨N, hN⟩ : ∃ N, ∀ n, N ≤ n → ∑ k ∈ Ico N n, lam k ≤ 1 / 2 := by
    have ht := hs.hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := (ht.eventually (lt_mem_nhds
      (show (∑' k, lam k) - 1 / 2 < ∑' k, lam k by linarith))).exists
    refine ⟨N, fun n hn => ?_⟩
    rw [Finset.sum_Ico_eq_sub _ hn]
    have := hs.sum_le_tsum (range n) fun k _ => (hlam k).1
    linarith
  have hge : ∀ n, N ≤ n → (∏ k ∈ range N, (1 - lam k)) * (1 - ∑ k ∈ Ico N n, lam k)
      ≤ ∏ k ∈ range n, (1 - lam k) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [prod_range_succ, Finset.sum_Ico_succ_top hn]
      have h1 := hlam n
      have h2 := hpos N
      have h3 : 0 ≤ ∑ k ∈ Ico N n, lam k := sum_nonneg fun k _ => (hlam k).1
      have h4 := mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 1 - lam n)
      have h5 : 0 ≤ (∏ k ∈ range N, (1 - lam k)) * ((∑ k ∈ Ico N n, lam k) * lam n) := by
        exact mul_nonneg h2.le (mul_nonneg h3 h1.1)
      nlinarith
  refine ⟨(∏ k ∈ range N, (1 - lam k)) / 2, by linarith [hpos N], fun n => ?_⟩
  rcases le_total N n with hn | hn
  · have h1 := hge n hn
    have h2 := hN n hn
    nlinarith [hpos N]
  · have := hanti' hn
    dsimp only at this
    linarith [hpos N]

/-- Truncation to `[-r, r]`. -/
noncomputable def clip (r t : ℝ) : ℝ := max (-r) (min r t)

lemma clip_eq {r t : ℝ} (h : |t| ≤ r) : clip r t = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold clip
  rw [min_eq_right h2, max_eq_right h1]

lemma abs_clip_le {r t : ℝ} (hr : 0 ≤ r) : |clip r t| ≤ r := by
  unfold clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clip_sub_le (r s t : ℝ) : |clip r s - clip r t| ≤ |s - t| := by
  unfold clip
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

/-- If `∑ lam < ∞` and `lam 0 > 0`, the scalar iterations for two truncated reflections cannot both
converge to `0`. -/
lemma scalar_aux {lam : ℕ → ℝ} (hl0 : 0 < lam 0) (hlam : ∀ n, 0 ≤ lam n ∧ lam n < 1)
    (hs : Summable lam) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ s t : ℕ → ℝ, s 0 = 1 → r ≤ t 0 →
      (∀ n, s (n + 1) = lam n + (1 - lam n) * (-clip 1 (s n))) →
      (∀ n, t (n + 1) = lam n + (1 - lam n) * (-clip r (t n))) →
      Tendsto s atTop (𝓝 0) → Tendsto t atTop (𝓝 0) → False := by
  obtain ⟨P, hP, hPle⟩ := prod_lower hlam hs
  have hP1 : P ≤ 1 := by simpa using hPle 0
  have hl1 := (hlam 0).2
  set κ := min (lam 0) (1 - lam 0) with hκ
  have hκ0 : 0 < κ := lt_min hl0 (by linarith)
  have hκ1 : κ ≤ lam 0 := min_le_left _ _
  have hκ2 : κ ≤ 1 - lam 0 := min_le_right _ _
  set η := κ * P with hη
  have hη0 : 0 < η := mul_pos hκ0 hP
  have hη1 : η < 1 := by nlinarith
  refine ⟨1 - η, by linarith, by linarith, fun s t hs0 ht0 hsr htr hst htt => ?_⟩
  -- the first sequence stays away from the endpoints
  have hQ : ∀ n, 0 < ∏ k ∈ range n, (1 - lam k) := fun n =>
    prod_pos fun k _ => by linarith [(hlam k).2]
  have hs1 : ∀ n, |s (n + 1)| ≤ 1 - 2 * κ * ∏ k ∈ range (n + 1), (1 - lam k) := by
    intro n
    induction n with
    | zero =>
      rw [hsr 0, hs0, clip_eq (by simp)]
      simp only [zero_add, range_one, prod_singleton]
      rw [abs_le]
      constructor <;> nlinarith
    | succ n ih =>
      have hle : |s (n + 1)| ≤ 1 := ih.trans (by nlinarith [hQ (n + 1)])
      rw [hsr (n + 1), clip_eq hle, prod_range_succ]
      obtain ⟨h1, h2⟩ := hlam (n + 1)
      obtain ⟨h3, h4⟩ := abs_le.1 ih
      rw [abs_le]
      constructor <;> nlinarith
  have hs2 : ∀ n, |s (n + 1)| ≤ 1 - 2 * η := by
    intro n
    have := hPle (n + 1)
    refine (hs1 n).trans ?_
    rw [hη]
    nlinarith
  have hQ1 : ∀ n, ∏ k ∈ range n, (1 - lam k) ≤ 1 := fun n =>
    prod_le_one₀ (fun k _ => by linarith [(hlam k).2]) fun k _ => by linarith [(hlam k).1]
  have hdiff : ∀ n, |t (n + 1) - s (n + 1)| = η * ∏ k ∈ range (n + 1), (1 - lam k) := by
    intro n
    induction n with
    | zero =>
      have hc : clip (1 - η) (t 0) = 1 - η := by
        unfold clip
        rw [min_eq_left ht0, max_eq_right (by linarith)]
      rw [hsr 0, htr 0, hs0, clip_eq (r := 1) (t := 1) (by simp), hc]
      simp only [zero_add, range_one, prod_singleton]
      have : lam 0 + (1 - lam 0) * -(1 - η) - (lam 0 + (1 - lam 0) * -1) = η * (1 - lam 0) := by
        ring
      rw [this, abs_of_pos (mul_pos hη0 (by linarith))]
    | succ n ih =>
      have h1 : |s (n + 1)| ≤ 1 := (hs2 n).trans (by linarith)
      have h2 : |t (n + 1)| ≤ 1 - η := by
        have h3 : |t (n + 1)| ≤ |t (n + 1) - s (n + 1)| + |s (n + 1)| := by
          simpa using abs_add_le (t (n + 1) - s (n + 1)) (s (n + 1))
        have h4 := hs2 n
        have h5 := hQ1 (n + 1)
        rw [ih] at h3
        nlinarith
      rw [hsr (n + 1), htr (n + 1), clip_eq h1, clip_eq h2, prod_range_succ]
      have : lam (n + 1) + (1 - lam (n + 1)) * -t (n + 1)
          - (lam (n + 1) + (1 - lam (n + 1)) * -s (n + 1))
          = -((1 - lam (n + 1)) * (t (n + 1) - s (n + 1))) := by ring
      rw [this, abs_neg, abs_mul, ih, abs_of_pos (by linarith [(hlam (n + 1)).2])]
      ring
  have hlim : Tendsto (fun n => |t (n + 1) - s (n + 1)|) atTop (𝓝 0) := by
    have := ((htt.sub hst).comp (tendsto_add_atTop_nat 1)).abs
    simpa using this
  have : η * P ≤ 0 := by
    refine ge_of_tendsto' hlim fun n => ?_
    rw [hdiff n]
    exact mul_le_mul_of_nonneg_left (hPle (n + 1)) hη0.le
  nlinarith

lemma clip_of_le {r t : ℝ} (hr : 0 ≤ r) (h : r ≤ t) : clip r t = r := by
  unfold clip
  rw [min_eq_left h, max_eq_right (by linarith)]

lemma scalar_lt_one {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n ∧ lam n < 1) (hs : Summable lam) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ s : ℕ → ℝ, s 0 = 1 →
      (∀ n, s (n + 1) = lam n + (1 - lam n) * (-clip r (s n))) → ¬ Tendsto s atTop (𝓝 0) := by
  classical
  -- before the first even index with a positive parameter, the even iterates stay in `[r, 1]`
  have hev : ∀ K : ℕ, (∀ k < K, lam (2 * k) = 0) → ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ s : ℕ → ℝ, s 0 = 1 →
      (∀ n, s (n + 1) = lam n + (1 - lam n) * (-clip r (s n))) → r ≤ s (2 * K) ∧ s (2 * K) ≤ 1 := by
    intro K hK r hr0 hr1 s hs0 hsr
    induction K with
    | zero => simp [hs0, hr1]
    | succ K ih =>
      obtain ⟨h1, h2⟩ := ih fun k hk => hK k (by omega)
      have h3 : s (2 * K + 1) = -r := by
        rw [hsr, hK K (by omega), clip_of_le hr0.le h1]; ring
      have h4 : clip r (-r) = -r := clip_eq (by rw [abs_neg, abs_of_pos hr0])
      have h5 : s (2 * (K + 1)) = lam (2 * K + 1) + (1 - lam (2 * K + 1)) * r := by
        rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, hsr, h3, h4, neg_neg]
      obtain ⟨h6, h7⟩ := hlam (2 * K + 1)
      rw [h5]
      constructor <;> nlinarith
  by_cases h : ∃ k, lam (2 * k) ≠ 0
  · have hN := Nat.find_spec h
    have hmin : ∀ k < Nat.find h, lam (2 * k) = 0 := fun k hk => by
      simpa using Nat.find_min h hk
    set N := Nat.find h with hNdef
    have hshift : Summable fun n => lam (n + 2 * N) := (summable_nat_add_iff (2 * N)).2 hs
    obtain ⟨r, hr0, hr1, hr⟩ := scalar_aux (lam := fun n => lam (n + 2 * N))
      (by simpa using lt_of_le_of_ne (hlam _).1 (Ne.symm hN)) (fun n => hlam _) hshift
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs0, hsr, hst⟩ := hcon 1 one_pos le_rfl
    obtain ⟨t, ht0, htr, htt⟩ := hcon r hr0 hr1.le
    have h1 := hev N hmin 1 one_pos le_rfl s hs0 hsr
    have h2 := hev N hmin r hr0 hr1.le t ht0 htr
    refine hr (fun n => s (n + 2 * N)) (fun n => t (n + 2 * N)) (by simpa using le_antisymm h1.2 h1.1)
      (by simpa using h2.1) (fun n => ?_) (fun n => ?_)
      (hst.comp (tendsto_add_atTop_nat _)) (htt.comp (tendsto_add_atTop_nat _))
    · simpa [add_right_comm] using hsr (n + 2 * N)
    · simpa [add_right_comm] using htr (n + 2 * N)
  · push Not at h
    refine ⟨1, one_pos, le_rfl, fun s hs0 hsr hst => ?_⟩
    have h1 : Tendsto (fun k : ℕ => s (2 * k)) atTop (𝓝 0) :=
      hst.comp (strictMono_nat_of_lt_succ fun j => by omega).tendsto_atTop
    have h2 : ∀ k : ℕ, s (2 * k) = 1 := fun k =>
      le_antisymm (hev k (fun j _ => h j) 1 one_pos le_rfl s hs0 hsr).2
        (hev k (fun j _ => h j) 1 one_pos le_rfl s hs0 hsr).1
    simp only [h2] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- After the last index with `lam n = 1`, all parameters are smaller than `1`. -/
lemma exists_restart {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n ∧ lam n ≤ 1) (h0 : Tendsto lam atTop (𝓝 0)) :
    ∃ M : ℕ, (∀ n, lam (n + M) < 1) ∧ (M = 0 ∨ ∃ m, M = m + 1 ∧ lam m = 1) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h0.eventually (gt_mem_nhds one_pos))
  have hex : ∃ M : ℕ, ∀ n, lam (n + M) < 1 := ⟨N, fun n => hN _ (by omega)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · exact Or.inl h
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    refine Or.inr ⟨m, hm, ?_⟩
    have h1 := Nat.find_min hex (show m < Nat.find hex by omega)
    push Not at h1
    obtain ⟨n, hn⟩ := h1
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact le_antisymm (hlam m).2 (by simpa using hn)
    · have h2 := Nat.find_spec hex (n - 1)
      rw [hm, show n - 1 + (m + 1) = n + m by omega] at h2
      exact absurd h2 (not_lt.2 hn)

/-- If `∑ lam < ∞`, some truncated reflection defeats the scalar iteration from the anchor. -/
lemma scalar_summable {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n ∧ lam n ≤ 1) (hs : Summable lam) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ s : ℕ → ℝ, s 0 = 1 →
      (∀ n, s (n + 1) = lam n + (1 - lam n) * (-clip r (s n))) → ¬ Tendsto s atTop (𝓝 0) := by
  obtain ⟨M, hM1, hM⟩ := exists_restart hlam hs.tendsto_atTop_zero
  obtain ⟨r, hr0, hr1, hr⟩ := scalar_lt_one (lam := fun n => lam (n + M))
    (fun n => ⟨(hlam _).1, hM1 n⟩) ((summable_nat_add_iff M).2 hs)
  refine ⟨r, hr0, hr1, fun s hs0 hsr hst => ?_⟩
  refine hr (fun n => s (n + M)) ?_ (fun n => ?_) (hst.comp (tendsto_add_atTop_nat _))
  · rcases hM with rfl | ⟨m, rfl, hm⟩
    · simpa using hs0
    · simp only [zero_add]; rw [hsr m, hm]; ring
  · simpa [add_right_comm] using hsr (n + M)

/-- The construction for parameters in `[0, 1]`: indices with parameter `0` do not matter, because the
map satisfies `T ∘ T = T`. -/
theorem exists_divergent_Icc {p q : E →L[ℝ] ℝ} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) {e u : E}
    (he : ‖e‖ = 1) (hpe : p e = 1) (hqe : q e = 1) (hu : ‖u‖ ≤ 1) (hpq : q u < p u)
    {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n ∧ lam n ≤ 1)
    (h0 : Tendsto lam atTop (𝓝 0)) (hs : ¬ Summable lam) :
    ∃ T : E → E, Set.MapsTo T (planeBall e u) (planeBall e u) ∧ LipschitzWith 1 T ∧
      ∀ x : ℕ → E, x 0 ∈ planeBall e u → IsHalpern lam T u x →
        (¬ ∃ l, Tendsto x atTop (𝓝 l)) ∧ Tendsto (fun n => ‖x n - T (x n)‖) atTop (𝓝 0) := by
  classical
  obtain ⟨M, hM1, -⟩ := exists_restart hlam h0
  let P : ℕ → Prop := fun n => lam (n + M) ≠ 0
  have hsM : ¬ Summable fun n => lam (n + M) := by rwa [summable_nat_add_iff M]
  have hinf : (Set.ofPred P).Infinite := fun hfin =>
    hsM (summable_of_hasFiniteSupport hfin)
  let k : ℕ → ℕ := Nat.nth P
  have hk : StrictMono k := Nat.nth_strictMono hinf
  have hkP : ∀ j, P (k j) := Nat.nth_mem_of_infinite hinf
  have hgap : ∀ j n, k j < n → n < k (j + 1) → lam (n + M) = 0 := by
    intro j n h1 h2
    by_contra h3
    exact absurd (Nat.le_nth_of_lt_nth_succ h2 h3) (not_le.2 h1)
  let ν : ℕ → ℝ := fun j => lam (k j + M)
  have hν : ∀ j, 0 < ν j ∧ ν j < 1 := fun j =>
    ⟨lt_of_le_of_ne (hlam _).1 (Ne.symm (hkP j)), hM1 _⟩
  have hν0 : Tendsto ν atTop (𝓝 0) :=
    (h0.comp (tendsto_add_atTop_nat M)).comp hk.tendsto_atTop
  have hνs : ¬ Summable ν := by
    intro h
    refine hsM ((hk.injective.summable_iff (f := fun n => lam (n + M)) fun n hn => ?_).1 h)
    by_contra h3
    exact hn ⟨Nat.count P n, Nat.nth_count h3⟩
  obtain ⟨T, h1, h2, h3, h4⟩ := exists_divergent hp hq he hpe hqe hu hpq hν hν0 hνs
  refine ⟨T, h1, h2, fun x hx0 hx => ?_⟩
  have huC : u ∈ planeBall e u := ⟨by simpa using hu, Submodule.subset_span (by simp)⟩
  have hxC : ∀ n, x n ∈ planeBall e u := by
    intro n
    induction n with
    | zero => exact hx0
    | succ n ih =>
      rw [hx n]
      exact convex_planeBall e u huC (h1 ih) (hlam n).1 (by linarith [(hlam n).2]) (by ring)
  -- `T (x n)` does not change at indices with parameter `0`
  have hz : ∀ j n, k j + 1 ≤ n → n ≤ k (j + 1) → T (x (n + M)) = T (x (k j + 1 + M)) := by
    intro j n hn
    induction n, hn using Nat.le_induction with
    | base => intro _; rfl
    | succ n hn ih =>
      intro hn2
      have h5 : x (n + 1 + M) = T (x (n + M)) := by
        rw [show n + 1 + M = n + M + 1 by ring, hx, hgap j n (by omega) (by omega)]; simp
      rw [h5, h3, ih (by omega)]
  let y : ℕ → E := fun j => Nat.rec (x (k 0 + M)) (fun j y => ν j • u + (1 - ν j) • T y) j
  have hyrec : ∀ j, y (j + 1) = ν j • u + (1 - ν j) • T (y j) := fun j => rfl
  have hstep : ∀ j, T (y j) = T (x (k j + M)) → y (j + 1) = x (k j + 1 + M) := by
    intro j h5
    rw [hyrec, h5, show k j + 1 + M = k j + M + 1 by ring, hx]
  have hy : ∀ j, T (y j) = T (x (k j + M)) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [hstep j ih, hz j (k (j + 1)) (hk (Nat.lt_succ_self j)) le_rfl]
  constructor
  · rintro ⟨l, hl⟩
    refine (h4 y (hxC _) hyrec).1 ⟨l, (tendsto_add_atTop_iff_nat 1).1 ?_⟩
    have h5 : Tendsto (fun j => k j + 1 + M) atTop atTop :=
      tendsto_atTop_mono (fun j => (hk.le_apply (x := j)).trans (by omega)) tendsto_id
    exact (hl.comp h5).congr fun j => (hstep j (hy j)).symm
  · refine (tendsto_add_atTop_iff_nat 1).1 (squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa using h0.mul_const (4 : ℝ)))
    have h5 : ‖u - T (x n)‖ ≤ 2 := by
      have h6 : ‖T (x n)‖ ≤ 1 := by simpa using (h1 (hxC n)).1
      linarith [norm_sub_le u (T (x n))]
    have h7 : x (n + 1) - T (x n) = lam n • (u - T (x n)) := by rw [hx n]; module
    have h8 : ‖x (n + 1) - T (x n)‖ ≤ lam n * 2 := by
      rw [h7, norm_smul, Real.norm_of_nonneg (hlam n).1]
      exact mul_le_mul_of_nonneg_left h5 (hlam n).1
    have h9 : ‖T (x n) - T (x (n + 1))‖ ≤ ‖x (n + 1) - T (x n)‖ := by
      have := h2.dist_le_mul (T (x n)) (x (n + 1))
      rw [h3, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, norm_sub_rev (T (x n)) (x _)] at this
      exact this
    calc ‖x (n + 1) - T (x (n + 1))‖
        = ‖(x (n + 1) - T (x n)) + (T (x n) - T (x (n + 1)))‖ := by rw [sub_add_sub_cancel]
      _ ≤ lam n * 4 := (norm_add_le _ _).trans (by linarith)

/-- One-dimensional maps `z ↦ g (p z) • e`. -/
lemma line_map {p : E →L[ℝ] ℝ} (hp : ‖p‖ ≤ 1) {e : E} (he : ‖e‖ = 1) {g : ℝ → ℝ}
    (hg : ∀ s t, |g s - g t| ≤ |s - t|) (hg1 : ∀ s, |g s| ≤ 1) (u : E) :
    Set.MapsTo (fun z => g (p z) • e) (planeBall e u) (planeBall e u) ∧
      LipschitzWith 1 fun z => g (p z) • e := by
  refine ⟨fun z _ => smul_mem_planeBall he (hg1 _), LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, he, Real.norm_eq_abs]
  have h1 := hg (p z) (p w)
  have h2 := abs_apply_le hp (z - w)
  rw [map_sub] at h2
  simpa using h1.trans h2

/-! ### Main theorem -/

lemma exists_separating {p q : E →L[ℝ] ℝ} (hpq : p ≠ q) : ∃ u : E, ‖u‖ ≤ 1 ∧ q u < p u := by
  obtain ⟨w, hw⟩ : ∃ w, p w ≠ q w := by
    by_contra hcon
    push Not at hcon
    exact hpq (ContinuousLinearMap.ext hcon)
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hi : 0 < ‖w‖⁻¹ := inv_pos.2 hn
  rcases lt_or_gt_of_ne hw with h | h
  · refine ⟨-(‖w‖⁻¹ • w), by rw [norm_neg, norm_smul]; simp [hn.ne'], ?_⟩
    simp only [map_neg, map_smul, smul_eq_mul]
    nlinarith [mul_lt_mul_of_pos_left h hi]
  · refine ⟨‖w‖⁻¹ • w, by rw [norm_smul]; simp [hn.ne'], ?_⟩
    simp only [map_smul, smul_eq_mul]
    exact mul_lt_mul_of_pos_left h hi


/-- If the norm of `E` has two distinct support functionals at `e`, then no parameter sequence in
`[0,1]` makes the Halpern iteration, started at its anchor, converge to a fixed point for all
nonexpansive self-maps of compact convex sets. -/
theorem halpern_nonsmooth' {p q : E →L[ℝ] ℝ} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) {e : E}
    (he : ‖e‖ = 1) (hpe : p e = 1) (hqe : q e = 1) (hpq : p ≠ q)
    (lam : ℕ → ℝ) (hlam : ∀ n, 0 ≤ lam n ∧ lam n ≤ 1) :
    ∃ (C : Set E) (T : E → E) (u : E), IsCompact C ∧ Convex ℝ C ∧
      (∃ V : Submodule ℝ E, Module.Finite ℝ V ∧ Module.finrank ℝ V ≤ 2 ∧ C ⊆ V) ∧ u ∈ C ∧ Set.MapsTo T C C ∧
      LipschitzWith 1 T ∧ ∀ x : ℕ → E, x 0 = u → IsHalpern lam T u x →
        ¬ ∃ l, T l = l ∧ Tendsto x atTop (𝓝 l) := by
  have hee : e ∈ planeBall e e := ⟨by simp [he], Submodule.subset_span (by simp)⟩
  by_cases h0 : Tendsto lam atTop (𝓝 0)
  swap
  · -- constant map
    obtain ⟨h1, h2⟩ := line_map (g := fun _ => 0) hp he (by simp) (by simp) e
    refine ⟨planeBall e e, _, e, isCompact_planeBall _ _, convex_planeBall _ _, planeBall_dim _ _, hee, h1, h2, ?_⟩
    rintro x - hx ⟨l, hl, hxl⟩
    apply h0
    have hl0 : l = 0 := by simpa using hl.symm
    have h3 : Tendsto (fun n => p (x (n + 1))) atTop (𝓝 (p l)) :=
      (p.continuous.tendsto l).comp (hxl.comp (tendsto_add_atTop_nat 1))
    rw [hl0, map_zero] at h3
    refine h3.congr fun n => ?_
    rw [hx n]; simp [hpe]
  by_cases hs : Summable lam
  · -- truncated reflection
    obtain ⟨r, hr0, hr1, hr⟩ := scalar_summable hlam hs
    obtain ⟨h1, h2⟩ := line_map (g := fun t => -clip r t) hp he
      (fun s t => by rw [neg_sub_neg, abs_sub_comm]; exact clip_sub_le r s t)
      (fun s => by rw [abs_neg]; exact (abs_clip_le hr0.le).trans hr1) e
    refine ⟨planeBall e e, _, e, isCompact_planeBall _ _, convex_planeBall _ _, planeBall_dim _ _, hee, h1, h2, ?_⟩
    rintro x hx0 hx ⟨l, hl, hxl⟩
    refine hr (fun n => p (x n)) (by simp [hx0, hpe]) (fun n => ?_) ?_
    · rw [hx n]; simp [hpe]
    · have h3 : Tendsto (fun n => p (x n)) atTop (𝓝 (p l)) := (p.continuous.tendsto l).comp hxl
      have h4 : -clip r (p l) = p l := by
        have := congrArg p hl
        simpa [hpe] using this
      have h5 : |p l| ≤ r := by rw [← h4, abs_neg]; exact abs_clip_le hr0.le
      rw [clip_eq h5] at h4
      have h6 : p l = 0 := by linarith
      rwa [h6] at h3
  · -- the main construction
    obtain ⟨u, hu1, hu2⟩ := exists_separating hpq
    obtain ⟨T, h1, h2, h3⟩ := exists_divergent_Icc hp hq he hpe hqe hu1 hu2 hlam h0 hs
    have huC : u ∈ planeBall e u := ⟨by simpa using hu1, Submodule.subset_span (by simp)⟩
    refine ⟨planeBall e u, T, u, isCompact_planeBall _ _, convex_planeBall _ _, planeBall_dim _ _, huC, h1, h2, ?_⟩
    rintro x hx0 hx ⟨l, -, hxl⟩
    exact (h3 x (hx0 ▸ huC) hx).1 ⟨l, hxl⟩

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Smoothness and support functionals -/

/-- `p` is a support functional at `x`. -/
def Supports (p : E →L[ℝ] ℝ) (x : E) : Prop := ‖p‖ ≤ 1 ∧ p x = ‖x‖

lemma exists_supports (x : E) : ∃ p : E →L[ℝ] ℝ, Supports p x := by
  obtain ⟨g, h1, h2⟩ := exists_dual_vector'' ℝ x
  exact ⟨g, h1, by simpa using h2⟩

lemma exists_lim {ι : Type*} (U : Ultrafilter ι) {f : ι → ℝ} {B : ℝ} (hf : ∀ i, |f i| ≤ B) :
    ∃ L, Tendsto f U (𝓝 L) := by
  obtain ⟨L, -, hL⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds' (U.map f) (by
    change f ⁻¹' _ ∈ (U : Filter ι)
    exact univ_mem' fun i => abs_le.1 (hf i))
  exact ⟨L, hL⟩

/-- Weak-star limits of functionals of norm at most one. -/
lemma exists_functional_lim {ι : Type*} (U : Ultrafilter ι) {g : ι → E →L[ℝ] ℝ}
    (hg : ∀ i, ‖g i‖ ≤ 1) :
    ∃ p : E →L[ℝ] ℝ, ‖p‖ ≤ 1 ∧ ∀ v, Tendsto (fun i => g i v) U (𝓝 (p v)) := by
  have hb : ∀ v i, |g i v| ≤ ‖v‖ := fun v i => abs_apply_le (hg i) v
  choose φ hφ using fun v => exists_lim U (hb v)
  let ψ : E →ₗ[ℝ] ℝ :=
    { toFun := φ
      map_add' := fun v w => tendsto_nhds_unique (hφ (v + w)) (by
        simpa only [map_add] using (hφ v).add (hφ w))
      map_smul' := fun c v => tendsto_nhds_unique (hφ (c • v)) (by
        simpa only [map_smul, RingHom.id_apply, smul_eq_mul] using (hφ v).const_mul c) }
  have hψ : ∀ v, ‖ψ v‖ ≤ 1 * ‖v‖ := fun v => by
    rw [one_mul]
    exact le_of_tendsto (hφ v).abs (Eventually.of_forall (hb v))
  exact ⟨ψ.mkContinuous 1 hψ, LinearMap.mkContinuous_norm_le _ zero_le_one _, hφ⟩

/-- Limits of support functionals are support functionals. -/
lemma supports_lim {ι : Type*} {U : Ultrafilter ι} {g : ι → E →L[ℝ] ℝ} {y : ι → E} {x : E}
    (hg : ∀ i, Supports (g i) (y i)) (hy : Tendsto y U (𝓝 x)) {p : E →L[ℝ] ℝ} (hp : ‖p‖ ≤ 1)
    (hgp : ∀ v, Tendsto (fun i => g i v) U (𝓝 (p v))) : Supports p x := by
  refine ⟨hp, tendsto_nhds_unique (hgp x) ?_⟩
  have h1 : Tendsto (fun i => ‖y i‖ - g i (y i - x)) U (𝓝 (‖x‖ - 0)) := by
    refine hy.norm.sub ?_
    refine squeeze_zero_norm (fun i => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 hy)
    exact abs_apply_le (hg i).1 _
  rw [sub_zero] at h1
  refine h1.congr fun i => ?_
  rw [map_sub, (hg i).2]; ring

/-- In a smooth space the support functional at a nonzero point is unique. -/
lemma Smooth.supports_unique (hE : Smooth E) {x : E} (hx : x ≠ 0) {p q : E →L[ℝ] ℝ}
    (hp : Supports p x) (hq : Supports q x) : p = q := by
  obtain ⟨f, hf⟩ := hE x hx
  have key : ∀ p : E →L[ℝ] ℝ, Supports p x → p = f := by
    intro p hp
    ext v
    have h1 : HasDerivAt (fun t : ℝ => ‖x + t • v‖ - (‖x‖ + t * p v)) (f v - p v) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => ‖x‖ + t * p v) (p v) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (p v)).const_add ‖x‖
      exact (hf v).sub h2
    have h3 : IsLocalMin (fun t : ℝ => ‖x + t • v‖ - (‖x‖ + t * p v)) 0 := by
      refine Eventually.of_forall fun t => ?_
      have h4 := (le_abs_self _).trans (abs_apply_le hp.1 (x + t • v))
      rw [map_add, map_smul, hp.2, smul_eq_mul] at h4
      simp only [zero_smul, add_zero, zero_mul, sub_self]
      linarith
    linarith [h3.hasDerivAt_eq_zero h1]
  rw [key p hp, key q hq]

/-- If all support functionals at nonzero points are unique, the space is smooth. -/
lemma smooth_of_unique (h : ∀ x : E, x ≠ 0 → ∀ p q : E →L[ℝ] ℝ, Supports p x → Supports q x → p = q) :
    Smooth E := by
  intro x hx
  obtain ⟨p, hp⟩ := exists_supports x
  refine ⟨p, fun v => ?_⟩
  choose g hg using fun t : ℝ => exists_supports (x + t • v)
  have hgv : Tendsto (fun t => g t v) (𝓝 0) (𝓝 (p v)) := by
    rw [tendsto_iff_ultrafilter]
    intro W hW
    obtain ⟨p', hp', hlim⟩ := exists_functional_lim W fun t => (hg t).1
    have hy : Tendsto (fun t : ℝ => x + t • v) W (𝓝 x) := by
      have : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 (x + (0 : ℝ) • v)) :=
        tendsto_const_nhds.add (tendsto_id.smul_const v)
      rw [zero_smul, add_zero] at this
      exact this.mono_left hW
    rw [h x hx p p' hp (supports_lim hg hy hp' hlim)]
    exact hlim v
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Tendsto (fun t => |g t v - p v|) (𝓝[≠] 0) (𝓝 0) := by
    have := ((hgv.sub_const (p v)).abs).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  have h2 := (le_abs_self _).trans (abs_apply_le hp.1 (x + t • v))
  have h3 := (le_abs_self _).trans (abs_apply_le (hg t).1 x)
  have h4 := (hg t).2
  rw [map_add, map_smul, smul_eq_mul, hp.2] at h2
  rw [map_add, map_smul, smul_eq_mul] at h4
  rw [slope_def_field, zero_smul, add_zero, sub_zero, Real.norm_eq_abs]
  -- the difference quotient lies between `p v` and `g t v`
  have h5 : t * p v ≤ ‖x + t • v‖ - ‖x‖ := by linarith
  have h6 : ‖x + t • v‖ - ‖x‖ ≤ t * g t v := by linarith
  set s := (‖x + t • v‖ - ‖x‖) / t with hs
  have h7 : ‖x + t • v‖ - ‖x‖ = t * s := by rw [hs]; field_simp
  rw [h7] at h5 h6
  rcases lt_or_gt_of_ne ht0 with h8 | h8
  · have h9 : s ≤ p v := by
      by_contra hcon; push Not at hcon; nlinarith
    have h10 : g t v ≤ s := by
      by_contra hcon; push Not at hcon; nlinarith
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have h9 : p v ≤ s := le_of_mul_le_mul_left h5 h8
    have h10 : s ≤ g t v := le_of_mul_le_mul_left h6 h8
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- A norm that is not smooth has two support functionals at some unit vector. -/
lemma exists_two_functionals (hE : ¬ Smooth E) : ∃ (e : E) (p q : E →L[ℝ] ℝ), ‖e‖ = 1 ∧ ‖p‖ ≤ 1 ∧
    ‖q‖ ≤ 1 ∧ p e = 1 ∧ q e = 1 ∧ p ≠ q := by
  by_contra hcon
  push Not at hcon
  refine hE (smooth_of_unique fun x hx p q hp hq => ?_)
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  exact hcon (‖x‖⁻¹ • x) p q (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]) hp.1 hq.1
    (by rw [map_smul, hp.2, smul_eq_mul, inv_mul_cancel₀ hn])
    (by rw [map_smul, hq.2, smul_eq_mul, inv_mul_cancel₀ hn])

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1, first part.** -/
theorem halpern_not_smooth (hE : ¬ Smooth E) (lam : ℕ → ℝ) (hlam : ∀ n, lam n ∈ Set.Icc 0 1) :
    ∃ (C : Set E) (T : E → E) (u : E), IsCompact C ∧ Convex ℝ C ∧
      (∃ V : Submodule ℝ E, Module.Finite ℝ V ∧ Module.finrank ℝ V ≤ 2 ∧ C ⊆ V) ∧ u ∈ C ∧ Set.MapsTo T C C ∧
      LipschitzWith 1 T ∧ ∀ x : ℕ → E, x 0 = u → IsHalpern lam T u x →
        ¬ ∃ l, T l = l ∧ Tendsto x atTop (𝓝 l) := by
  obtain ⟨e, p, q, he, hp, hq, hpe, hqe, hpq⟩ := exists_two_functionals hE
  exact halpern_nonsmooth' hp hq he hpe hqe hpq lam hlam

/-- **Theorem 1.1, second part.** -/
theorem halpern_not_smooth_divergent (hE : ¬ Smooth E) (lam : ℕ → ℝ)
    (hlam : ∀ n, lam n ∈ Set.Icc 0 1) (h0 : Tendsto lam atTop (𝓝 0)) (hs : ¬ Summable lam) :
    ∃ (C : Set E) (T : E → E) (u : E), IsCompact C ∧ Convex ℝ C ∧
      (∃ V : Submodule ℝ E, Module.Finite ℝ V ∧ Module.finrank ℝ V ≤ 2 ∧ C ⊆ V) ∧ u ∈ C ∧ Set.MapsTo T C C ∧
      LipschitzWith 1 T ∧ ∀ x : ℕ → E, x 0 ∈ C → IsHalpern lam T u x →
        (¬ ∃ l, Tendsto x atTop (𝓝 l)) ∧ Tendsto (fun n => ‖x n - T (x n)‖) atTop (𝓝 0) := by
  obtain ⟨e, p, q, he, hp, hq, hpe, hqe, hpq⟩ := exists_two_functionals hE
  obtain ⟨u, hu1, hu2⟩ := exists_separating hpq
  obtain ⟨T, h1, h2, h3⟩ := exists_divergent_Icc hp hq he hpe hqe hu1 hu2 hlam h0 hs
  exact ⟨planeBall e u, T, u, isCompact_planeBall _ _, convex_planeBall _ _, planeBall_dim e u,
    ⟨by simpa using hu1, Submodule.subset_span (by simp)⟩, h1, h2, h3⟩

/-! ### Reich's problem -/

/-- The solution `z_t` of `z = t u + (1 - t) T z`. -/
lemma exists_path {C : Set E} (hC : IsCompact C) (hconv : Convex ℝ C) {T : E → E}
    (hmaps : Set.MapsTo T C C) (hlip : LipschitzOnWith 1 T C) {u : E} (hu : u ∈ C) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) : ∃ z ∈ C, z = t • u + (1 - t) • T z := by
  let F : E → E := fun z => t • u + (1 - t) • T z
  have hF : Set.MapsTo F C C := fun z hz => hconv hu (hmaps hz) ht0.le (by linarith) (by ring)
  have hcontr : ContractingWith (1 - t).toNNReal (hF.restrict F C C) := by
    refine ⟨by rw [Real.toNNReal_lt_one]; linarith, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    rw [Real.coe_toNNReal _ (by linarith)]
    have h1 := hlip.dist_le_mul y y.2 z z.2
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h1
    show dist (F y) (F z) ≤ (1 - t) * dist (y : E) z
    rw [dist_eq_norm, dist_eq_norm]
    have e : F y - F z = (1 - t) • (T y - T z) := by simp only [F]; module
    rw [e, norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  obtain ⟨z, hz, hfix, -, -⟩ := hcontr.exists_fixedPoint' hC.isComplete hF hu (edist_ne_top _ _)
  exact ⟨z, hz, hfix.symm⟩

omit [NormedSpace ℝ E] in
lemma lip_norm {C : Set E} {T : E → E} (hlip : LipschitzOnWith 1 T C) {y z : E} (hy : y ∈ C)
    (hz : z ∈ C) : ‖T y - T z‖ ≤ ‖y - z‖ := by
  simpa [dist_eq_norm] using hlip.dist_le_mul y hy z hz

omit [NormedSpace ℝ E] in
lemma fixed_of_lim {C : Set E} (hC : IsClosed C) {T : E → E} (hlip : LipschitzOnWith 1 T C)
    {ι : Type*} {U : Filter ι} [U.NeBot] {y : ι → E} (hy : ∀ i, y i ∈ C) {w : E}
    (hw : Tendsto y U (𝓝 w)) (hT : Tendsto (fun i => y i - T (y i)) U (𝓝 0)) : T w = w := by
  have hwC : w ∈ C := hC.mem_of_tendsto hw (Eventually.of_forall hy)
  have h1 : Tendsto (fun i => T (y i)) U (𝓝 (T w)) :=
    (hlip.continuousOn w hwC).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hw, Eventually.of_forall hy⟩)
  have h2 : Tendsto (fun i => T (y i)) U (𝓝 w) := by simpa using hw.sub hT
  exact tendsto_nhds_unique h1 h2

/-- Compact convex sets have the fixed point property for nonexpansive mappings. -/
lemma hasFPP_of_isCompact {C : Set E} (hC : IsCompact C) (hconv : Convex ℝ C) (hne : C.Nonempty) :
    HasFPP C := by
  intro T hmaps hlip
  obtain ⟨u, hu⟩ := hne
  choose z hzC hz using fun n : ℕ => exists_path hC hconv hmaps hlip hu
    (t := 1 / ((n : ℝ) + 1)) (by positivity) (by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨w, hwC, hw⟩ := hC.ultrafilter_le_nhds' (U.map z) (by
    change z ⁻¹' _ ∈ (U : Filter ℕ); exact univ_mem' hzC)
  refine ⟨w, hwC, fixed_of_lim hC.isClosed hlip hzC (U := (U : Filter ℕ)) hw ?_⟩
  obtain ⟨D, hD⟩ := hC.isBounded.exists_norm_le
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * (2 * D)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 * D)
  refine squeeze_zero_norm (fun n => ?_) (h1.mono_left (Ultrafilter.of_le _))
  have e : z n - T (z n) = (1 / ((n : ℝ) + 1)) • (u - T (z n)) := by
    nth_rewrite 1 [hz n]; module
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
  linarith [hD u hu, hD _ (hmaps (hzC n))]

/-- **Corollary 1.2.** In a space that is not smooth no sequence has the property in Reich's problem. -/
theorem not_reichSequence (hE : ¬ Smooth E) (lam : ℕ → ℝ) (hlam : ∀ n, lam n ∈ Set.Icc 0 1) :
    ¬ ReichSequence E lam := by
  intro h
  obtain ⟨C, T, u, hC, hconv, -, hu, hmaps, hlip, hdiv⟩ := halpern_not_smooth hE lam hlam
  let x : ℕ → E := fun n => Nat.rec u (fun n y => lam n • u + (1 - lam n) • T y) n
  obtain ⟨l, -, hl, hxl⟩ := h C ⟨u, hu⟩ hconv (hC.image (toWeakSpaceCLM ℝ E).continuous)
    (hasFPP_of_isCompact hC hconv ⟨u, hu⟩) T hmaps hlip.lipschitzOnWith u x hu rfl fun _ => rfl
  exact hdiv x rfl (fun _ => rfl) ⟨l, hl, hxl⟩

lemma not_smooth_max_plane : ¬ Smooth (ℝ × ℝ) := by
  intro h
  have h1 := h.supports_unique (x := ((1 : ℝ), (1 : ℝ))) (by simp)
    (p := ContinuousLinearMap.fst ℝ ℝ ℝ) (q := ContinuousLinearMap.snd ℝ ℝ ℝ)
    ⟨ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ, by simp [Prod.norm_def]⟩
    ⟨ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ, by simp [Prod.norm_def]⟩
  have := congrArg (fun f : ℝ × ℝ →L[ℝ] ℝ => f (1, 0)) h1
  simp at this

/-- **The answer to Reich's problem is negative.** -/
theorem reich_problem_negative :
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      ∃ lam : ℕ → ℝ, (∀ n, lam n ∈ Set.Icc 0 1) ∧ ReichSequence X lam := by
  intro h
  obtain ⟨lam, hlam, h1⟩ := h (ℝ × ℝ)
  exact not_reichSequence not_smooth_max_plane lam hlam h1

/-! ### The positive half: smooth norms and compact sets -/

/-- A choice of support functionals. -/
noncomputable def J (y : E) : E →L[ℝ] ℝ := (exists_supports y).choose

lemma J_supports (y : E) : Supports (J y) y := (exists_supports y).choose_spec

lemma Smooth.J_lim (hE : Smooth E) {ι : Type*} {U : Ultrafilter ι} {y : ι → E} {x : E} (hx : x ≠ 0)
    (hy : Tendsto y U (𝓝 x)) (v : E) : Tendsto (fun i => J (y i) v) U (𝓝 (J x v)) := by
  obtain ⟨p, hp, hlim⟩ := exists_functional_lim U fun i => (J_supports (y i)).1
  rw [hE.supports_unique hx (J_supports x) (supports_lim (fun i => J_supports (y i)) hy hp hlim)]
  exact hlim v

lemma Smooth.J_neg (hE : Smooth E) {x : E} (hx : x ≠ 0) (v : E) : J (-x) v = -J x v := by
  have h1 : Supports (-J (-x)) x := by
    refine ⟨by rw [norm_neg]; exact (J_supports _).1, ?_⟩
    have := (J_supports (-x)).2
    rw [map_neg, norm_neg] at this
    simpa using this
  rw [hE.supports_unique hx (J_supports x) h1]; simp

/-- Points of the path see the anchor in a nonnegative direction. -/
lemma path_ineq {C : Set E} {T : E → E} (hlip : LipschitzOnWith 1 T C) {u z q : E} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hz : z ∈ C) (hzt : z = t • u + (1 - t) • T z) (hq : q ∈ C)
    (hTq : T q = q) : 0 ≤ J (z - q) (u - z) := by
  obtain ⟨h1, h2⟩ := J_supports (z - q)
  have e : z - q = t • (u - q) + (1 - t) • (T z - T q) := by
    rw [hTq]; nth_rewrite 1 [hzt]; module
  have h3 : ‖z - q‖ = t * J (z - q) (u - q) + (1 - t) * J (z - q) (T z - T q) := by
    rw [← h2]; nth_rewrite 2 [e]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h4 := ((le_abs_self _).trans (abs_apply_le h1 (T z - T q))).trans (lip_norm hlip hz hq)
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 - t by linarith)
  have h6 : t * ‖z - q‖ ≤ t * J (z - q) (u - q) := by linarith
  have h7 := le_of_mul_le_mul_left h6 ht0
  have e2 : u - z = (u - q) - (z - q) := by abel
  rw [e2, map_sub, h2]; linarith

/-- In a smooth space the implicit path converges on compact convex sets, and the limit `z` satisfies
the variational inequality. -/
theorem Smooth.path_converges (hE : Smooth E) {C : Set E} (hC : IsCompact C) {T : E → E}
    (hmaps : Set.MapsTo T C C) (hlip : LipschitzOnWith 1 T C) {u : E}
    (hu : u ∈ C) {z : ℝ → E} (hzC : ∀ t ∈ Set.Ioo (0 : ℝ) 1, z t ∈ C)
    (hz : ∀ t ∈ Set.Ioo (0 : ℝ) 1, z t = t • u + (1 - t) • T (z t)) :
    ∃ l ∈ C, T l = l ∧ Tendsto z (𝓝[>] 0) (𝓝 l) ∧
      ∀ q ∈ C, T q = q → q ≠ l → J (q - l) (u - l) ≤ 0 := by
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨D, hD⟩ := hC.isBounded.exists_norm_le
  -- a total version of the path
  let y : ℝ → E := fun t => if t ∈ Set.Ioo (0 : ℝ) 1 then z t else u
  have hyC : ∀ t, y t ∈ C := by
    intro t; simp only [y]; split_ifs with h
    · exact hzC t h
    · exact hu
  have hyz : ∀ᶠ t in 𝓝[>] (0 : ℝ), y t = z t := hI.mono fun t ht => by simp only [y, ite_eq_left ht]
  have hres : Tendsto (fun t => y t - T (y t)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t * (2 * D)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => t * (2 * D)) (𝓝 0) (𝓝 (0 * (2 * D))) := tendsto_id.mul_const _
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hI, hyz] with t ht hyt
    have e : z t - T (z t) = t • (u - T (z t)) := by nth_rewrite 1 [hz t ht]; module
    rw [hyt, e, norm_smul, Real.norm_of_nonneg ht.1.le]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) ht.1.le
    linarith [hD u hu, hD _ (hmaps (hzC t ht))]
  have hlimex : ∀ W : Ultrafilter ℝ, ∃ w ∈ C, Tendsto y W (𝓝 w) := fun W =>
    hC.ultrafilter_le_nhds' (W.map y) (by
      change y ⁻¹' _ ∈ (W : Filter ℝ); exact univ_mem' hyC)
  have hfix : ∀ W : Ultrafilter ℝ, (W : Filter ℝ) ≤ 𝓝[>] 0 → ∀ w, Tendsto y W (𝓝 w) → T w = w :=
    fun W hW w hw => fixed_of_lim hC.isClosed hlip hyC hw (hres.mono_left hW)
  -- the inequality for limit points
  have hVI : ∀ W : Ultrafilter ℝ, (W : Filter ℝ) ≤ 𝓝[>] 0 → ∀ w, Tendsto y W (𝓝 w) →
      ∀ q ∈ C, T q = q → w ≠ q → 0 ≤ J (w - q) (u - w) := by
    intro W hW w hw q hq hTq hwq
    have h1 := hE.J_lim (sub_ne_zero.2 hwq) (hw.sub_const q) (u - w)
    have h2 : Tendsto (fun t => J (y t - q) (w - y t)) W (𝓝 0) := by
      refine squeeze_zero_norm (fun t => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 hw)
      rw [norm_sub_rev]
      exact abs_apply_le (J_supports _).1 _
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine ge_of_tendsto h3 ?_
    filter_upwards [hW hI, hW hyz] with t ht hyt
    have h4 := path_ineq hlip ht.1 ht.2.le (hzC t ht) (hz t ht) hq hTq
    rw [← map_add, sub_add_sub_cancel, hyt]
    exact h4
  let W₀ : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] 0)
  have hW₀ : (W₀ : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  obtain ⟨l, hlC, hl⟩ := hlimex W₀
  have hTl := hfix W₀ hW₀ l hl
  refine ⟨l, hlC, hTl, ?_, ?_⟩
  · refine Tendsto.congr' hyz ?_
    rw [tendsto_iff_ultrafilter]
    intro W hW
    obtain ⟨w, hwC, hw⟩ := hlimex W
    by_cases hwl : w = l
    · rw [← hwl]; exact hw
    exfalso
    have hTw := hfix W hW w hw
    have h1 := hVI W hW w hw l hlC hTl hwl
    have h2 := hVI W₀ hW₀ l hl w hwC hTw (Ne.symm hwl)
    rw [← neg_sub w l, hE.J_neg (sub_ne_zero.2 hwl)] at h2
    have h3 := (J_supports (w - l)).2
    have h4 : 0 < ‖w - l‖ := norm_pos_iff.2 (sub_ne_zero.2 hwl)
    have e : w - l = (u - l) - (u - w) := by abel
    rw [e, map_sub, ← e] at h3
    linarith
  · intro q hq hTq hql
    have h1 := hVI W₀ hW₀ l hl q hq hTq (Ne.symm hql)
    rw [← neg_sub q l, hE.J_neg (sub_ne_zero.2 hql)] at h1
    linarith

/-- A recursive inequality. -/
lemma recursive_zero {a γ b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hγ0 : ∀ n, 0 ≤ γ n) (hγ1 : ∀ n, γ n ≤ 1)
    (hs : ¬ Summable γ) (hb : ∀ ε > 0, ∀ᶠ n in atTop, b n ≤ ε)
    (h : ∀ n, a (n + 1) ≤ (1 - γ n) * a n + γ n * b n) : Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hb (ε / 2) (by positivity))
  have h1 : ∀ n, N ≤ n → a n ≤ ε / 2 + a N * Real.exp (-∑ i ∈ Ico N n, γ i) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp; linarith
    | succ n hn ih =>
      rw [sum_Ico_succ_top hn, neg_add, Real.exp_add]
      have h2 := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - γ n by linarith [hγ1 n])
      have h3 := mul_le_mul_of_nonneg_left (hN n hn) (hγ0 n)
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

/-- In a smooth space the Halpern iteration converges on compact convex sets, under Xu's conditions on
the parameters. -/
theorem Smooth.halpern_converges (hE : Smooth E) {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n ∧ lam n < 1)
    (h0 : Tendsto lam atTop (𝓝 0)) (hs : ¬ Summable lam)
    (hratio : Tendsto (fun n => lam n / lam (n + 1)) atTop (𝓝 1)) {C : Set E} (hC : IsCompact C)
    (hconv : Convex ℝ C) {T : E → E} (hmaps : Set.MapsTo T C C) (hlip : LipschitzOnWith 1 T C) {u : E}
    (hu : u ∈ C) {x : ℕ → E} (hx0 : x 0 ∈ C) (hx : IsHalpern lam T u x) :
    ∃ l ∈ C, T l = l ∧ Tendsto x atTop (𝓝 l) := by
  have hxC : ∀ n, x n ∈ C := by
    intro n
    induction n with
    | zero => exact hx0
    | succ n ih =>
      rw [hx n]
      exact hconv hu (hmaps ih) (hlam n).1.le (by linarith [(hlam n).2]) (by ring)
  obtain ⟨D, hD⟩ := hC.isBounded.exists_norm_le
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD u hu)
  -- asymptotic regularity
  have hreg : Tendsto (fun n => ‖x (n + 1) - x n‖) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 0]
    refine recursive_zero (γ := fun n => lam (n + 1)) (b := fun n => |lam n / lam (n + 1) - 1| * (2 * D))
      (fun n => norm_nonneg _) (fun n => (hlam _).1.le) (fun n => (hlam _).2.le)
      (by rwa [summable_nat_add_iff 1]) (fun ε hε => ?_) (fun n => ?_)
    · have h1 : Tendsto (fun n => |lam n / lam (n + 1) - 1| * (2 * D)) atTop (𝓝 0) := by
        have := ((hratio.sub_const 1).abs).mul_const (2 * D)
        simpa using this
      exact (h1.eventually (gt_mem_nhds hε)).mono fun n hn => hn.le
    · have e : x (n + 1 + 1) - x (n + 1)
          = (1 - lam (n + 1)) • (T (x (n + 1)) - T (x n)) + (lam (n + 1) - lam n) • (u - T (x n)) := by
        rw [hx (n + 1), hx n]
        generalize T (lam n • u + (1 - lam n) • T (x n)) = w
        module
      show ‖x (n + 1 + 1) - x (n + 1)‖ ≤ _
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (by linarith [(hlam (n + 1)).2])]
        exact mul_le_mul_of_nonneg_left (lip_norm hlip (hxC _) (hxC _)) (by linarith [(hlam (n + 1)).2])
      · have hl := (hlam (n + 1)).1
        have e2 : lam (n + 1) * (|lam n / lam (n + 1) - 1| * (2 * D))
            = |lam (n + 1) - lam n| * (2 * D) := by
          have : |lam (n + 1) - lam n| = lam (n + 1) * |lam n / lam (n + 1) - 1| := by
            rw [abs_sub_comm (lam (n + 1)), ← abs_of_pos hl, ← abs_mul, abs_of_pos hl]
            congr 1; field_simp
          rw [this]; ring
        rw [norm_smul, Real.norm_eq_abs, e2]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
        linarith [hD u hu, hD _ (hmaps (hxC n))]
  have hres : Tendsto (fun n => x n - T (x n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ‖x (n + 1) - x n‖ + lam n * (2 * D)) atTop (𝓝 0) := by
      simpa using hreg.add (h0.mul_const (2 * D))
    refine squeeze_zero_norm (fun n => ?_) h1
    have e : x n - T (x n) = -(x (n + 1) - x n) + lam n • (u - T (x n)) := by
      rw [hx n]; module
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add (norm_neg _).le ?_)
    rw [norm_smul, Real.norm_of_nonneg (hlam n).1.le]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (hlam n).1.le
    linarith [hD u hu, hD _ (hmaps (hxC n))]
  -- the limit of the implicit path
  choose! z hzC hz using fun (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) =>
    exists_path hC hconv hmaps hlip hu ht.1 ht.2.le
  obtain ⟨l, hlC, hTl, -, hVI⟩ := hE.path_converges hC hmaps hlip hu hzC hz
  refine ⟨l, hlC, hTl, ?_⟩
  let c : ℕ → ℝ := fun n => ‖x (n + 1) - l‖ * J (x (n + 1) - l) (u - l)
  have hc : ∀ ε > 0, ∀ᶠ n in atTop, c n ≤ ε := by
    intro ε hε
    by_contra hcon
    rw [not_eventually] at hcon
    have hne : (atTop ⊓ 𝓟 {n | ¬ c n ≤ ε}).NeBot := frequently_mem_iff_neBot.1 hcon
    let W : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 {n | ¬ c n ≤ ε})
    have hW : (W : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
    have hWc : ∀ᶠ n in (W : Filter ℕ), ε ≤ c n := by
      have h1 : ∀ᶠ n in (W : Filter ℕ), ¬ c n ≤ ε :=
        ((Ultrafilter.of_le _).trans inf_le_right : (W : Filter ℕ) ≤ 𝓟 {n | ¬ c n ≤ ε})
          (mem_principal_self _)
      exact h1.mono fun n hn => (not_le.1 hn).le
    obtain ⟨w, hwC, hw⟩ := hC.ultrafilter_le_nhds' (W.map fun n => x (n + 1)) (by
      change (fun n => x (n + 1)) ⁻¹' _ ∈ (W : Filter ℕ); exact univ_mem' fun n => hxC (n + 1))
    have hw' : Tendsto (fun n => x (n + 1)) W (𝓝 w) := hw
    have hTw : T w = w := fixed_of_lim hC.isClosed hlip (fun n => hxC (n + 1)) hw'
      ((hres.comp (tendsto_add_atTop_nat 1)).mono_left hW)
    by_cases hwl : w = l
    · have h1 : Tendsto c W (𝓝 0) := by
        have h2 : Tendsto (fun n => ‖x (n + 1) - l‖ * ‖u - l‖) W (𝓝 (0 * ‖u - l‖)) := by
          rw [hwl] at hw'
          exact (tendsto_iff_norm_sub_tendsto_zero.1 hw').mul_const _
        rw [zero_mul] at h2
        refine squeeze_zero_norm (fun n => ?_) h2
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_left (abs_apply_le (J_supports _).1 _) (norm_nonneg _)
      linarith [ge_of_tendsto h1 hWc]
    · have h1 : Tendsto c W (𝓝 (‖w - l‖ * J (w - l) (u - l))) :=
        (hw'.sub_const l).norm.mul (hE.J_lim (sub_ne_zero.2 hwl) (hw'.sub_const l) (u - l))
      have h2 := ge_of_tendsto h1 hWc
      have h3 := mul_nonneg (norm_nonneg (w - l)) (neg_nonneg.2 (hVI w hwC hTw hwl))
      linarith
  have hsq : Tendsto (fun n => ‖x n - l‖ ^ 2) atTop (𝓝 0) := by
    refine recursive_zero (γ := fun n => 2 * lam n / (1 + lam n)) (b := c) (fun n => sq_nonneg _)
      (fun n => div_nonneg (by linarith [(hlam n).1]) (by linarith [(hlam n).1]))
      (fun n => by rw [div_le_one (by linarith [(hlam n).1])]; linarith [(hlam n).2]) ?_ hc
      (fun n => ?_)
    · intro hsum
      refine hs (hsum.of_nonneg_of_le (fun n => (hlam n).1.le) fun n => ?_)
      rw [le_div_iff₀ (by linarith [(hlam n).1])]
      nlinarith [(hlam n).1, (hlam n).2]
    · obtain ⟨hl0, hl1⟩ := hlam n
      obtain ⟨h1, h2⟩ := J_supports (x (n + 1) - l)
      have e : x (n + 1) - l = lam n • (u - l) + (1 - lam n) • (T (x n) - T l) := by
        rw [hTl, hx n]; module
      have h3 : ‖x (n + 1) - l‖ = lam n * J (x (n + 1) - l) (u - l)
          + (1 - lam n) * J (x (n + 1) - l) (T (x n) - T l) := by
        rw [← h2]; nth_rewrite 2 [e]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h4 := ((le_abs_self _).trans (abs_apply_le h1 (T (x n) - T l))).trans
        (lip_norm hlip (hxC n) hlC)
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 - lam n by linarith)
      have h6 : ‖x (n + 1) - l‖ * ‖x (n + 1) - l‖
          ≤ ‖x (n + 1) - l‖ * (lam n * J (x (n + 1) - l) (u - l) + (1 - lam n) * ‖x n - l‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      have h7 : (1 + lam n) * ‖x (n + 1) - l‖ ^ 2 ≤ (1 - lam n) * ‖x n - l‖ ^ 2 + 2 * lam n * c n := by
        simp only [c]
        nlinarith [mul_nonneg (show 0 ≤ 1 - lam n by linarith)
          (sq_nonneg (‖x (n + 1) - l‖ - ‖x n - l‖))]
      have h8 : 0 < 1 + lam n := by linarith
      have e2 : (1 - 2 * lam n / (1 + lam n)) * ‖x n - l‖ ^ 2 + 2 * lam n / (1 + lam n) * c n
          = ((1 - lam n) * ‖x n - l‖ ^ 2 + 2 * lam n * c n) / (1 + lam n) := by
        field_simp; ring
      rw [e2, le_div_iff₀ h8]; linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have := hsq.sqrt
  simpa using this

end

section

/-! ### The profile `t/2 + (t/4) sin (log |t|)` -/

lemma mono_aux {b : ℝ} (hb : |b| ≤ 1 / 4) :
    Monotone fun t : ℝ => t / 2 + b * (t * Real.sin (Real.log t)) := by
  have hcont : Continuous fun t : ℝ => t / 2 + b * (t * Real.sin (Real.log t)) := by
    refine (continuous_id.div_const 2).add (continuous_const.mul ?_)
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = 0
    · subst ht
      have h1 : Tendsto (fun t : ℝ => t * Real.sin (Real.log t)) (𝓝 0) (𝓝 0) := by
        have h2 : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.tendsto (0 : ℝ))
        refine squeeze_zero_norm (fun t => ?_) h2
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      simpa [ContinuousAt] using h1
    · exact continuousAt_id.mul (Real.continuous_sin.continuousAt.comp (Real.continuousAt_log ht))
  have hder : ∀ t : ℝ, t ≠ 0 → HasDerivAt (fun t : ℝ => t / 2 + b * (t * Real.sin (Real.log t)))
      (1 / 2 + b * (Real.sin (Real.log t) + Real.cos (Real.log t))) t := by
    intro t ht
    have h1 := ((hasDerivAt_id t).mul ((Real.hasDerivAt_sin _).comp t (Real.hasDerivAt_log ht))).const_mul b
    have h2 := ((hasDerivAt_id t).div_const 2).add h1
    refine h2.congr_deriv ?_
    simp only [id, Function.comp]
    field_simp
  have hnn : ∀ t : ℝ, t ≠ 0 → 0 ≤ deriv (fun t : ℝ => t / 2 + b * (t * Real.sin (Real.log t))) t := by
    intro t ht
    rw [(hder t ht).deriv]
    have h1 := Real.abs_sin_le_one (Real.log t)
    have h2 := Real.abs_cos_le_one (Real.log t)
    have h3 : |b * (Real.sin (Real.log t) + Real.cos (Real.log t))| ≤ 1 / 4 * 2 := by
      rw [abs_mul]
      exact mul_le_mul hb ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by norm_num)
    linarith [(abs_le.1 h3).1]
  have hd : ∀ t : ℝ, t ≠ 0 →
      DifferentiableAt ℝ (fun t : ℝ => t / 2 + b * (t * Real.sin (Real.log t))) t :=
    fun t ht => (hder t ht).differentiableAt
  have h1 : MonotoneOn (fun t : ℝ => t / 2 + b * (t * Real.sin (Real.log t))) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn ?_ ?_ <;>
      rw [interior_Ici]
    · exact fun t ht => (hd t (ne_of_gt ht)).differentiableWithinAt
    · exact fun t ht => hnn t (ne_of_gt ht)
  have h2 : MonotoneOn (fun t : ℝ => t / 2 + b * (t * Real.sin (Real.log t))) (Set.Iic 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 0) hcont.continuousOn ?_ ?_ <;>
      rw [interior_Iic]
    · exact fun t ht => (hd t (ne_of_lt ht)).differentiableWithinAt
    · exact fun t ht => hnn t (ne_of_lt ht)
  intro s t hst
  rcases le_total 0 s with hs | hs
  · exact h1 hs (hs.trans hst) hst
  · rcases le_total 0 t with ht | ht
    · exact (h2 hs Set.self_mem_Iic hs).trans (h1 Set.self_mem_Ici ht ht)
    · exact h2 hs ht hst

/-- The profile function of the explicit map. -/
noncomputable def hsin (t : ℝ) : ℝ := t / 2 + t / 4 * Real.sin (Real.log t)

lemma hsin_zero : hsin 0 = 0 := by simp [hsin]

lemma hsin_prop (x y : ℝ) (hxy : x ≤ y) : 0 ≤ hsin y - hsin x ∧ hsin y - hsin x ≤ y - x := by
  have h1 := mono_aux (b := 1 / 4) (by norm_num [abs_of_pos]) hxy
  have h2 := mono_aux (b := -(1 / 4)) (by norm_num [abs_of_pos]) hxy
  simp only at h1 h2
  unfold hsin
  constructor <;> linarith

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map of Section 3. -/
noncomputable def sinMap (p q : E →L[ℝ] ℝ) (e u : E) (z : E) : E := phi p q (p u - q u) hsin z • e

variable {p q : E →L[ℝ] ℝ} {e u : E}

lemma sinMap_lip (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (he : ‖e‖ = 1) (hpq : q u < p u) :
    LipschitzWith 1 (sinMap p q e u) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [dist_eq_norm, dist_eq_norm, sinMap, sinMap, ← sub_smul, norm_smul, he, Real.norm_eq_abs]
  simpa using phi_sub_le hp hq (sub_pos.2 hpq) hsin_prop z w

lemma sinMap_phi_le (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hpq : q u < p u) (z : E) :
    |phi p q (p u - q u) hsin z| ≤ ‖z‖ := by
  have h1 : phi p q (p u - q u) hsin 0 = 0 := by simp [phi, hsin_zero]
  have h2 := phi_sub_le hp hq (sub_pos.2 hpq) hsin_prop z 0
  rwa [h1, sub_zero, sub_zero] at h2

lemma sinMap_maps (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (he : ‖e‖ = 1) (hpq : q u < p u) :
    Set.MapsTo (sinMap p q e u) (planeBall e u) (planeBall e u) := fun z hz =>
  smul_mem_planeBall he ((sinMap_phi_le hp hq hpq z).trans (by simpa using hz.1))

/-- One step of either iteration. -/
lemma phi_step (hpe : p e = 1) (hqe : q e = 1) (hpq : q u < p u) {t m : ℝ} (_ht : 0 < t) :
    phi p q (p u - q u) hsin (t • u + (1 - t) • (m • e))
      = (1 - t) * m + t * ((p u + q u) / 2 - (p u - q u) / 4 * Real.sin (Real.log t)) := by
  have hr : p u - q u ≠ 0 := (sub_pos.2 hpq).ne'
  have e1 : p (t • u + (1 - t) • (m • e)) = t * p u + (1 - t) * m := by simp [hpe]
  have e2 : q (t • u + (1 - t) • (m • e)) = t * q u + (1 - t) * m := by simp [hqe]
  have e3 : (p (t • u + (1 - t) • (m • e)) - q (t • u + (1 - t) • (m • e))) / (p u - q u) = t := by
    rw [e1, e2, div_eq_iff hr]; ring
  unfold phi
  rw [e3, e1, hsin]; ring

/-- **Proposition 3.1 (a)**, formula. -/
lemma sinMap_path (hpe : p e = 1) (hqe : q e = 1) (hpq : q u < p u) {t : ℝ} (ht : 0 < t) {z : E}
    (hz : z = t • u + (1 - t) • sinMap p q e u z) :
    phi p q (p u - q u) hsin z = (p u + q u) / 2 - (p u - q u) / 4 * Real.sin (Real.log t) := by
  have h1 := phi_step hpe hqe hpq (m := phi p q (p u - q u) hsin z) ht
  have h2 : t • u + (1 - t) • (phi p q (p u - q u) hsin z • e) = z := hz.symm
  rw [h2] at h1
  have h3 : t * phi p q (p u - q u) hsin z
      = t * ((p u + q u) / 2 - (p u - q u) / 4 * Real.sin (Real.log t)) := by linarith
  exact mul_left_cancel₀ ht.ne' h3

/-- **Proposition 3.1 (a)**: the implicit path has no limit. -/
lemma sinMap_path_diverges (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hpe : p e = 1) (hqe : q e = 1)
    (hpq : q u < p u) {z : ℝ → E}
    (hz : ∀ t ∈ Set.Ioo (0 : ℝ) 1, z t = t • u + (1 - t) • sinMap p q e u (z t)) :
    ¬ ∃ l, Tendsto z (𝓝[>] 0) (𝓝 l) := by
  rintro ⟨l, hl⟩
  have hcont : Continuous (phi p q (p u - q u) hsin) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun z w => by
      rw [Real.dist_eq, dist_eq_norm]
      simpa using phi_sub_le hp hq (sub_pos.2 hpq) hsin_prop z w).continuous
  have key : ∀ s : ℝ, s ≤ 0 → phi p q (p u - q u) hsin l
      = (p u + q u) / 2 - (p u - q u) / 4 * Real.sin s := by
    intro s hs
    let t : ℕ → ℝ := fun n => Real.exp (s - (n + 1 : ℕ) * (2 * Real.pi))
    have harg : Tendsto (fun n : ℕ => s - (n + 1 : ℕ) * (2 * Real.pi)) atTop atBot := by
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const (by positivity)
      exact (tendsto_atBot_add_const_left _ s (tendsto_neg_atTop_atBot.comp h1)).congr fun n => by
        simp only [Function.comp]; ring
    have ht : Tendsto t atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot.comp harg, Eventually.of_forall fun n => Real.exp_pos _⟩
    have ht1 : ∀ n, t n ∈ Set.Ioo (0 : ℝ) 1 := fun n => ⟨Real.exp_pos _, by
      rw [Real.exp_lt_one_iff]
      have : (0 : ℝ) < (n + 1 : ℕ) * (2 * Real.pi) := by positivity
      linarith⟩
    have h1 := (hcont.tendsto l).comp (hl.comp ht)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ?_)
    show _ = phi p q (p u - q u) hsin (z (t n))
    rw [sinMap_path hpe hqe hpq (ht1 n).1 (hz _ (ht1 n)), Real.log_exp, Real.sin_sub_nat_mul_two_pi]
  have h1 := key 0 le_rfl
  have h2 := key (-(Real.pi / 2)) (by linarith [Real.pi_pos])
  rw [Real.sin_zero] at h1
  rw [Real.sin_neg, Real.sin_pi_div_two] at h2
  linarith

end General

/-! ### Cluster points -/

/-- A sequence tending to infinity with vanishing steps comes close to every angle. -/
lemma sin_cluster {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hstep : Tendsto (fun n => s (n + 1) - s n) atTop (𝓝 0)) (τ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n in atTop, |Real.sin (s n) - Real.sin τ| < ε := by
  rw [frequently_atTop]
  intro N
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((hstep.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop N))
  obtain ⟨k, hk⟩ := exists_nat_gt ((s K - τ) / (2 * Real.pi))
  rw [div_lt_iff₀ (by positivity)] at hk
  have hex : ∃ n, K ≤ n ∧ τ + k * (2 * Real.pi) ≤ s n := by
    obtain ⟨n, h1, h2⟩ := ((hs.eventually_ge_atTop (τ + k * (2 * Real.pi))).and
      (eventually_ge_atTop K)).exists
    exact ⟨n, h2, h1⟩
  classical
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  set n := Nat.find hex with hn
  have h3 : K < n := by
    rcases h1.eq_or_lt with h | h
    · rw [← h] at h2; linarith
    · exact h
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h4 := Nat.find_min hex (m := m) (by omega)
  push Not at h4
  have h5 := h4 (by omega)
  have h6 := (hK m (by omega)).1
  refine ⟨n, (hK n h1).2, ?_⟩
  rw [← Real.sin_add_nat_mul_two_pi τ k]
  have h7 : |s n - (τ + k * (2 * Real.pi))| < ε := by
    rw [abs_of_nonneg (by linarith), hm]; linarith
  refine lt_of_le_of_lt ?_ h7
  have h8 := Real.lipschitzWith_sin.dist_le_mul (s n) (τ + k * (2 * Real.pi))
  simpa [Real.dist_eq] using h8

/-- Cluster points of a sequence asymptotic to `c₀ + σ sin (s n)`. -/
lemma cluster_iff {m s : ℕ → ℝ} {c₀ σ : ℝ} (hσ : 0 < σ) (hs : Tendsto s atTop atTop)
    (hstep : Tendsto (fun n => s (n + 1) - s n) atTop (𝓝 0))
    (hm : Tendsto (fun n => m n - (c₀ + σ * Real.sin (s n))) atTop (𝓝 0)) (c : ℝ) :
    MapClusterPt c atTop m ↔ |c - c₀| ≤ σ := by
  constructor
  · intro h
    obtain ⟨W, hW, hmW⟩ := mapClusterPt_iff_ultrafilter.1 h
    have h1 : Tendsto (fun n => σ * Real.sin (s n)) W (𝓝 (c - c₀)) := by
      have := (hmW.sub (hm.mono_left hW)).sub_const c₀
      rw [sub_zero] at this
      exact this.congr fun n => by ring
    refine le_of_tendsto h1.abs (Eventually.of_forall fun n => ?_)
    rw [abs_mul, abs_of_pos hσ]
    exact mul_le_of_le_one_right hσ.le (Real.abs_sin_le_one _)
  · intro h
    rw [mapClusterPt_iff_frequently]
    intro V hV
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨h1, h2⟩ := abs_le.1 h
    have h3 : Real.sin (Real.arcsin ((c - c₀) / σ)) = (c - c₀) / σ :=
      Real.sin_arcsin (by rw [le_div_iff₀ hσ]; linarith) (by rw [div_le_iff₀ hσ]; linarith)
    have h4 := sin_cluster hs hstep (Real.arcsin ((c - c₀) / σ)) (ε := ε / (2 * σ)) (by positivity)
    have h5 : ∀ᶠ n in atTop, |m n - (c₀ + σ * Real.sin (s n))| < ε / 2 := by
      have := hm.abs
      rw [abs_zero] at this
      exact this.eventually (gt_mem_nhds (half_pos hε))
    refine (h4.and_eventually h5).mono fun n hn => hεV ?_
    obtain ⟨h6, h7⟩ := hn
    rw [h3] at h6
    rw [Metric.mem_ball, Real.dist_eq]
    have h8 : m n - c = (m n - (c₀ + σ * Real.sin (s n))) + σ * (Real.sin (s n) - (c - c₀) / σ) := by
      field_simp; ring
    rw [h8]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_of_pos hσ]
    have h9 := mul_lt_mul_of_pos_left h6 hσ
    have h10 : σ * (ε / (2 * σ)) = ε / 2 := by field_simp
    linarith

/-- Comparison of two approximate solutions of the scalar recursion. -/
lemma recursion_compare {m y g lam b : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n ∧ lam n ≤ 1) (hs : ¬ Summable lam)
    (hm : ∀ n, m (n + 1) = (1 - lam n) * m n + lam n * g n)
    (hy : ∀ n, |y (n + 1) - ((1 - lam n) * y n + lam n * g n)| ≤ lam n * b n)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto (fun n => m n - y n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => |m n - y n|) atTop (𝓝 0) := by
    refine recursive_zero (γ := lam) (b := b) (fun n => abs_nonneg _) (fun n => (hlam n).1)
      (fun n => (hlam n).2) hs (fun ε hε => (hb.eventually (gt_mem_nhds hε)).mono fun n hn => hn.le)
      fun n => ?_
    have e : m (n + 1) - y (n + 1)
        = (1 - lam n) * (m n - y n) - (y (n + 1) - ((1 - lam n) * y n + lam n * g n)) := by
      rw [hm n]; ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ (hy n))
    rw [abs_mul, abs_of_nonneg (by linarith [(hlam n).2])]
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h1

/-- The parameters `(n+2)^{-a}`. -/
noncomputable def powSeq (a : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 2) ^ (-a)

lemma powSeq_prop {a : ℝ} (ha0 : 0 < a) (n : ℕ) : 0 < powSeq a n ∧ powSeq a n < 1 :=
  ⟨by unfold powSeq; positivity, Real.rpow_lt_one_of_one_lt_of_neg
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by linarith)⟩

lemma powSeq_ge {a : ℝ} (ha1 : a ≤ 1) (n : ℕ) : 1 / ((n : ℝ) + 2) ≤ powSeq a n := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)

lemma not_summable_two : ¬ Summable fun n : ℕ => 1 / ((n : ℝ) + 2) := by
  have h := (summable_nat_add_iff 2).not.2 Real.not_summable_one_div_natCast
  exact fun h2 => h (h2.congr fun n => by push_cast; rfl)

lemma powSeq_not_summable {a : ℝ} (ha1 : a ≤ 1) : ¬ Summable (powSeq a) := fun h =>
  not_summable_two (h.of_nonneg_of_le (fun n => by positivity) (powSeq_ge ha1))

lemma log_powSeq (a : ℝ) (n : ℕ) : Real.log (powSeq a n) = -(a * Real.log ((n : ℝ) + 2)) := by
  rw [powSeq, Real.log_rpow (by positivity)]; ring

lemma tendsto_two : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

lemma tendsto_inv_two : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_two.inv_tendsto_atTop.congr fun n => (one_div ((n : ℝ) + 2)).symm

lemma log_step (n : ℕ) : 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 2) ^ 2
      ≤ Real.log (((n + 1 : ℕ) : ℝ) + 2) - Real.log ((n : ℝ) + 2) ∧
    0 ≤ Real.log (((n + 1 : ℕ) : ℝ) + 2) - Real.log ((n : ℝ) + 2) ∧
    Real.log (((n + 1 : ℕ) : ℝ) + 2) - Real.log ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) := by
  have h0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 2 := by positivity
  rw [← Real.log_div h1.ne' h0.ne']
  have e1 : (((n + 1 : ℕ) : ℝ) + 2) / ((n : ℝ) + 2) = 1 + 1 / ((n : ℝ) + 2) := by
    push_cast; field_simp; ring
  have h2 := Real.log_le_sub_one_of_pos (div_pos h1 h0)
  have h3 := Real.one_sub_inv_le_log_of_pos (div_pos h1 h0)
  rw [e1] at h2 h3 ⊢
  refine ⟨le_trans ?_ h3, Real.log_nonneg (by linarith [one_div_pos.2 h0]), by linarith⟩
  set w := 1 / ((n : ℝ) + 2) with hw
  have hw0 : 0 < w := one_div_pos.2 h0
  have e2 : 1 / ((n : ℝ) + 2) ^ 2 = w ^ 2 := by rw [hw]; field_simp
  rw [e2]
  have h4 : 1 - (1 + w)⁻¹ = w / (1 + w) := by field_simp; ring
  rw [h4, le_div_iff₀ (by linarith)]
  nlinarith [pow_pos hw0 3]

/-- The scalar recursion for the parameters `(n+2)^{-a}`: cluster points. -/
lemma scalar_cluster {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {m : ℕ → ℝ} {c₀ κ : ℝ} (hκ : 0 < κ)
    (hm : ∀ n, m (n + 1) = (1 - powSeq a n) * m n
      + powSeq a n * (c₀ - κ * Real.sin (Real.log (powSeq a n)))) (c : ℝ) :
    MapClusterPt c atTop m ↔ |c - c₀| ≤ if a < 1 then κ else κ / Real.sqrt 2 := by
  have hlam : ∀ n, 0 ≤ powSeq a n ∧ powSeq a n ≤ 1 := fun n =>
    ⟨(powSeq_prop ha0 n).1.le, (powSeq_prop ha0 n).2.le⟩
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_two
  have hinv := tendsto_inv_two
  have hlogstep : Tendsto (fun n : ℕ => Real.log (((n + 1 : ℕ) : ℝ) + 2) - Real.log ((n : ℝ) + 2))
      atTop (𝓝 0) := squeeze_zero (fun n => (log_step n).2.1) (fun n => (log_step n).2.2) hinv
  have hs : ∀ n, c₀ - κ * Real.sin (Real.log (powSeq a n))
      = c₀ + κ * Real.sin (a * Real.log ((n : ℝ) + 2)) := by
    intro n; rw [log_powSeq, Real.sin_neg]; ring
  simp only [hs] at hm
  split_ifs with ha
  · -- `a < 1`
    refine cluster_iff hκ (s := fun n => a * Real.log ((n : ℝ) + 2)) (hlog.const_mul_atTop ha0) (by
      have := hlogstep.const_mul a
      rw [mul_zero] at this
      exact this.congr fun n => by ring) ?_ c
    refine recursion_compare hlam (powSeq_not_summable ha1) hm
      (b := fun n => κ * ((n : ℝ) + 2) ^ (-(1 - a))) (fun n => ?_) ?_
    · have h0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have e : c₀ + κ * Real.sin (a * Real.log (((n + 1 : ℕ) : ℝ) + 2))
          - ((1 - powSeq a n) * (c₀ + κ * Real.sin (a * Real.log ((n : ℝ) + 2)))
            + powSeq a n * (c₀ + κ * Real.sin (a * Real.log ((n : ℝ) + 2))))
          = κ * (Real.sin (a * Real.log (((n + 1 : ℕ) : ℝ) + 2))
            - Real.sin (a * Real.log ((n : ℝ) + 2))) := by ring
      rw [e, abs_mul, abs_of_pos hκ]
      have h1 := Real.lipschitzWith_sin.dist_le_mul (a * Real.log (((n + 1 : ℕ) : ℝ) + 2))
        (a * Real.log ((n : ℝ) + 2))
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul, abs_of_pos ha0,
        abs_of_nonneg (log_step n).2.1] at h1
      have h2 : a * (Real.log (((n + 1 : ℕ) : ℝ) + 2) - Real.log ((n : ℝ) + 2)) ≤ 1 / ((n : ℝ) + 2) := by
        have := (log_step n).2
        nlinarith
      have h3 : powSeq a n * (κ * ((n : ℝ) + 2) ^ (-(1 - a))) = κ * (1 / ((n : ℝ) + 2)) := by
        have : powSeq a n * ((n : ℝ) + 2) ^ (-(1 - a)) = 1 / ((n : ℝ) + 2) := by
          rw [powSeq, ← Real.rpow_add h0, one_div, ← Real.rpow_neg_one]; congr 1; ring
        rw [← this]; ring
      rw [h3]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hκ.le
    · have := ((tendsto_rpow_neg_atTop (show 0 < 1 - a by linarith)).comp tendsto_two).const_mul κ
      simpa using this
  · -- `a = 1`
    have ha' : a = 1 := le_antisymm ha1 (not_lt.1 ha)
    subst ha'
    have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hf : ∀ t : ℝ, κ / Real.sqrt 2 * Real.sin (t - Real.pi / 4) = κ * ((Real.sin t - Real.cos t) / 2) := by
      intro t
      rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
      field_simp
    refine cluster_iff (by positivity) (s := fun n => Real.log ((n : ℝ) + 2) - Real.pi / 4)
      (tendsto_atTop_add_const_right _ _ hlog) (hlogstep.congr fun n => by ring) ?_ c
    simp only [hf]
    refine recursion_compare hlam (powSeq_not_summable le_rfl) hm
      (b := fun n => κ * (4 * (1 / ((n : ℝ) + 2)))) (fun n => ?_) (by
        have := (hinv.const_mul 4).const_mul κ
        simpa using this)
    have hp : powSeq 1 n = 1 / ((n : ℝ) + 2) := by rw [powSeq, Real.rpow_neg_one, one_div]
    obtain ⟨hl1, hl2, hl3⟩ := log_step n
    rw [hp]
    set w := 1 / ((n : ℝ) + 2) with hw
    have hw0 : 0 < w := by positivity
    have hw1 : w ≤ 1 := by
      rw [hw, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have e2 : 1 / ((n : ℝ) + 2) ^ 2 = w ^ 2 := by rw [hw]; field_simp
    rw [e2] at hl1
    set t := Real.log ((n : ℝ) + 2) with ht
    set d := Real.log (((n + 1 : ℕ) : ℝ) + 2) - t with hd
    have e3 : Real.log (((n + 1 : ℕ) : ℝ) + 2) = t + d := by rw [hd]; ring
    rw [e3, one_mul]
    -- second order expansion
    have hc1 := Real.one_sub_sq_div_two_le_cos (x := d)
    have hc2 := Real.cos_le_one d
    have hs1 : Real.sin d ≤ d := Real.sin_le hl2
    have hs2 : d - d ^ 2 ≤ Real.sin d := by
      rcases hl2.eq_or_lt with h | h
      · rw [← h]; simp
      · have h5 := Real.sin_gt_sub_cube h
        have h6 : d ^ 3 ≤ d ^ 2 := by
          have : d ≤ 1 := hl3.trans hw1
          nlinarith [sq_nonneg d]
        nlinarith [sq_nonneg d]
    have hdw : d ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hl2 hl3 2
    have e4 : c₀ + κ * ((Real.sin (t + d) - Real.cos (t + d)) / 2)
        - ((1 - w) * (c₀ + κ * ((Real.sin t - Real.cos t) / 2)) + w * (c₀ + κ * Real.sin t))
        = κ * ((Real.sin t - Real.cos t) / 2 * (Real.cos d - 1)
          + (Real.sin t + Real.cos t) / 2 * (Real.sin d - w)) := by
      rw [Real.sin_add, Real.cos_add]; ring
    rw [e4, abs_mul, abs_of_pos hκ]
    have e5 : w * (κ * (4 * w)) = κ * (4 * w ^ 2) := by ring
    rw [e5]
    refine mul_le_mul_of_nonneg_left ?_ hκ.le
    have hA : |(Real.sin t - Real.cos t) / 2| ≤ 1 := by
      have h5 := abs_le.1 (Real.abs_sin_le_one t); have h6 := abs_le.1 (Real.abs_cos_le_one t)
      rw [abs_le]; constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
    have hB : |(Real.sin t + Real.cos t) / 2| ≤ 1 := by
      have h5 := abs_le.1 (Real.abs_sin_le_one t); have h6 := abs_le.1 (Real.abs_cos_le_one t)
      rw [abs_le]; constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
    have hC : |Real.cos d - 1| ≤ w ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg w]
    have hD : |Real.sin d - w| ≤ 3 * w ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg w]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h7 := mul_le_mul hA hC (abs_nonneg _) zero_le_one
    have h8 := mul_le_mul hB hD (abs_nonneg _) zero_le_one
    linarith

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : E →L[ℝ] ℝ} {e u : E}

/-- **Proposition 3.1 (b)**: the set of cluster points. -/
theorem sinMap_cluster (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hpe : p e = 1) (hqe : q e = 1)
    (hpq : q u < p u) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {x : ℕ → E}
    (hx : IsHalpern (powSeq a) (sinMap p q e u) u x) (w : E) :
    MapClusterPt w atTop x ↔ ∃ c : ℝ, |c - (p u + q u) / 2|
      ≤ (if a < 1 then (p u - q u) / 4 else (p u - q u) / 4 / Real.sqrt 2) ∧ w = c • e := by
  let φ : E → ℝ := phi p q (p u - q u) hsin
  have hφc : Continuous φ := (LipschitzWith.of_dist_le_mul (K := 1) fun z w => by
      rw [Real.dist_eq, dist_eq_norm]
      simpa using phi_sub_le hp hq (sub_pos.2 hpq) hsin_prop z w).continuous
  have hφe : ∀ c : ℝ, φ (c • e) = c := by
    intro c; simp [φ, phi, hpe, hqe, hsin_zero]
  have hrec : ∀ n, φ (x (n + 1)) = (1 - powSeq a n) * φ (x n) + powSeq a n *
      ((p u + q u) / 2 - (p u - q u) / 4 * Real.sin (Real.log (powSeq a n))) := by
    intro n
    rw [hx n]
    exact phi_step hpe hqe hpq (powSeq_prop ha0 n).1
  have hcl := scalar_cluster ha0 ha1 (m := fun n => φ (x n)) (κ := (p u - q u) / 4)
    (by linarith) hrec
  have hlam0 : Tendsto (powSeq a) atTop (𝓝 0) := (tendsto_rpow_neg_atTop ha0).comp tendsto_two
  -- `x n - φ (x n) • e → 0`
  have hbdd : ∃ B, ∀ n, |φ (x n)| ≤ B := by
    refine ⟨max |φ (x 0)| (|p u| + |q u|), fun n => ?_⟩
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      rw [hrec n]
      obtain ⟨h1, h2⟩ := powSeq_prop ha0 n
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos h1, abs_of_pos (by linarith : 0 < 1 - powSeq a n)]
      have h3 : |(p u + q u) / 2 - (p u - q u) / 4 * Real.sin (Real.log (powSeq a n))|
          ≤ |p u| + |q u| := by
        refine (abs_sub _ _).trans ?_
        have h4 : |(p u - q u) / 4 * Real.sin (Real.log (powSeq a n))| ≤ |(p u - q u) / 4| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
        have h5 : |(p u + q u) / 2| ≤ (|p u| + |q u|) / 2 := by
          rw [abs_div, abs_two]; linarith [abs_add_le (p u) (q u)]
        have h6 : |(p u - q u) / 4| ≤ (|p u| + |q u|) / 4 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [abs_sub (p u) (q u)]
        linarith [abs_nonneg (p u), abs_nonneg (q u)]
      have h4 := mul_le_mul_of_nonneg_left (h3.trans (le_max_right |φ (x 0)| _)) h1.le
      have h5 := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - powSeq a n by linarith)
      linarith
  obtain ⟨B, hB⟩ := hbdd
  have hdiff : Tendsto (fun n => x (n + 1) - φ (x n) • e) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => powSeq a n * (‖u‖ + B * ‖e‖)) atTop (𝓝 0) := by
      simpa using hlam0.mul_const (‖u‖ + B * ‖e‖)
    refine squeeze_zero_norm (fun n => ?_) h1
    have e1 : x (n + 1) - φ (x n) • e = powSeq a n • (u - φ (x n) • e) := by
      rw [hx n]; show _ + (1 - powSeq a n) • (φ (x n) • e) - _ = _; module
    rw [e1, norm_smul, Real.norm_of_nonneg (powSeq_prop ha0 n).1.le]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (powSeq_prop ha0 n).1.le
    rw [norm_smul, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_right (hB n) (norm_nonneg e)]
  constructor
  · intro hw
    obtain ⟨W, hW, hxW⟩ := mapClusterPt_iff_ultrafilter.1 hw
    obtain ⟨c, hc⟩ := exists_lim W hB
    refine ⟨c, (hcl c).1 (mapClusterPt_iff_ultrafilter.2 ⟨W, hW, hc⟩), ?_⟩
    -- `φ w = c`, and `w = φ (w') e` for the limit along the shifted ultrafilter
    have hφw : φ w = c := tendsto_nhds_unique ((hφc.tendsto w).comp hxW) hc
    have hW' : ((W.map fun n => n - 1 : Ultrafilter ℕ) : Filter ℕ) ≤ atTop :=
      (tendsto_sub_atTop_nat 1).mono_left hW
    obtain ⟨c', hc'⟩ := exists_lim (W.map fun n => n - 1) hB
    have h1 : Tendsto (fun n => x (n + 1)) (W.map fun n => n - 1 : Ultrafilter ℕ) (𝓝 (c' • e)) := by
      have := (hdiff.mono_left hW').add (hc'.smul_const e)
      simpa using this
    have h2 : Tendsto (fun n => x (n - 1 + 1)) W (𝓝 (c' • e)) := h1
    have h3 : w = c' • e := by
      refine tendsto_nhds_unique hxW (h2.congr' ?_)
      filter_upwards [hW (eventually_ge_atTop 1)] with n hn
      rw [Nat.sub_add_cancel hn]
    rw [h3, hφe] at hφw
    rw [h3, hφw]
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨W, hW, hmW⟩ := mapClusterPt_iff_ultrafilter.1 ((hcl c).2 hc)
    refine mapClusterPt_iff_ultrafilter.2 ⟨W.map (· + 1), (tendsto_add_atTop_nat 1).mono_left hW, ?_⟩
    have := (hdiff.mono_left hW).add (hmW.smul_const e)
    have h1 : Tendsto (fun n => x (n + 1)) W (𝓝 (c • e)) := by simpa using this
    exact h1

/-! ### Corollary 1.3 -/

/-- **Corollary 1.3**, in every normed space: the good behaviour on compact convex sets characterizes
smoothness. -/
theorem smooth_tfae (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : List.TFAE
    [Smooth E, CompactGood E fun n => 1 / ((n : ℝ) + 2),
      ∃ lam : ℕ → ℝ, (∀ n, lam n ∈ Set.Icc 0 1) ∧ CompactGood E lam, PathGood E] := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < 1 := fun n =>
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  tfae_have 1 → 2 := by
    intro hE C hC hconv T hmaps hlip u x hu hx0 hx
    have hinv := tendsto_inv_two
    refine hE.halpern_converges hpos hinv not_summable_two ?_ hC hconv hmaps hlip hu hx0 hx
    have h1 := hinv.const_add 1
    rw [add_zero] at h1
    refine h1.congr fun n => ?_
    push_cast; field_simp; ring
  tfae_have 2 → 3 := fun h => ⟨_, fun n => ⟨(hpos n).1.le, (hpos n).2.le⟩, h⟩
  tfae_have 3 → 1 := by
    rintro ⟨lam, hlam, h⟩
    by_contra hE
    obtain ⟨C, T, u, hC, hconv, -, hu, hmaps, hlip, hdiv⟩ := halpern_not_smooth hE lam hlam
    let x : ℕ → E := fun n => Nat.rec u (fun n y => lam n • u + (1 - lam n) • T y) n
    obtain ⟨l, -, hl, hxl⟩ := h C hC hconv T hmaps hlip.lipschitzOnWith u x hu hu fun _ => rfl
    exact hdiv x rfl (fun _ => rfl) ⟨l, hl, hxl⟩
  tfae_have 1 → 4 := by
    intro hE C hC _ T hmaps hlip u z hu hz
    obtain ⟨l, -, -, hl, -⟩ := hE.path_converges hC hmaps hlip hu (fun t ht => (hz t ht).1)
      fun t ht => (hz t ht).2
    exact ⟨l, hl⟩
  tfae_have 4 → 1 := by
    intro h
    by_contra hE
    obtain ⟨e, p, q, he, hp, hq, hpe, hqe, hpq⟩ := exists_two_functionals hE
    obtain ⟨u, hu1, hu2⟩ := exists_separating hpq
    have hu : u ∈ planeBall e u := ⟨by simpa using hu1, Submodule.subset_span (by simp)⟩
    have hmaps := sinMap_maps hp hq he hu2
    have hlip := (sinMap_lip hp hq he hu2).lipschitzOnWith (s := planeBall e u)
    choose! z hzC hz using fun (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) =>
      exists_path (isCompact_planeBall e u) (convex_planeBall e u) hmaps hlip hu ht.1 ht.2.le
    exact sinMap_path_diverges hp hq hpe hqe hu2 hz (h _ (isCompact_planeBall e u)
      (convex_planeBall e u) _ hmaps hlip u z hu fun t ht => ⟨hzC t ht, hz t ht⟩)
  tfae_finish

end General

/-! ### Proposition 1.4: the explicit map of the square -/

lemma explicitMap_eq : explicitMap = sinMap (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (ContinuousLinearMap.snd ℝ ℝ ℝ) ((1 : ℝ), (1 : ℝ)) ((1 : ℝ), (-1 : ℝ)) := by
  funext v
  have h1 : Real.log (|v.1 - v.2| / 2) = Real.log ((v.1 - v.2) / 2) := by
    rw [← Real.log_abs ((v.1 - v.2) / 2), abs_div, abs_two]
  have h2 : (1 : ℝ) - -1 = 2 := by norm_num
  simp only [explicitMap, sinMap, phi, hsin, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    h1, h2, Prod.smul_mk, smul_eq_mul, mul_one]
  ext <;> simp only <;> ring

/-- **Proposition 1.4.** -/
theorem explicitMap_prop :
    Set.MapsTo explicitMap (Set.Icc (-1, -1) (1, 1)) (Set.Icc (-1, -1) (1, 1)) ∧
    LipschitzWith 1 explicitMap ∧
    (∀ v, explicitMap v = v ↔ ∃ c : ℝ, v = (c, c)) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ z, z = t • ((1 : ℝ), (-1 : ℝ)) + (1 - t) • explicitMap z →
      explicitMap z = (-(1 / 2) * Real.sin (Real.log t), -(1 / 2) * Real.sin (Real.log t))) ∧
    (∀ z : ℝ → ℝ × ℝ, (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        z t = t • ((1 : ℝ), (-1 : ℝ)) + (1 - t) • explicitMap (z t)) →
      ¬ ∃ l, Tendsto z (𝓝[>] 0) (𝓝 l)) ∧
    ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ x : ℕ → ℝ × ℝ,
      IsHalpern (fun n => ((n : ℝ) + 2) ^ (-a)) explicitMap (1, -1) x →
      {w | MapClusterPt w atTop x}
        = {w | ∃ c : ℝ, |c| ≤ (if a < 1 then 1 / 2 else 1 / (2 * Real.sqrt 2)) ∧ w = (c, c)} := by
  have hp := ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
  have hq := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  have he : ‖((1 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hpq : ContinuousLinearMap.snd ℝ ℝ ℝ ((1 : ℝ), (-1 : ℝ))
      < ContinuousLinearMap.fst ℝ ℝ ℝ ((1 : ℝ), (-1 : ℝ)) := by simp
  have hpe : ContinuousLinearMap.fst ℝ ℝ ℝ ((1 : ℝ), (1 : ℝ)) = 1 := rfl
  have hqe : ContinuousLinearMap.snd ℝ ℝ ℝ ((1 : ℝ), (1 : ℝ)) = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have h1 : ‖v‖ ≤ 1 := by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hv
      rw [Prod.norm_def]
      exact max_le (abs_le.2 ⟨h1, h3⟩) (abs_le.2 ⟨h2, h4⟩)
    have h2 := abs_le.1 ((sinMap_phi_le hp hq hpq v).trans h1)
    rw [explicitMap_eq]
    simp only [sinMap, Prod.smul_mk, smul_eq_mul, mul_one]
    exact ⟨⟨h2.1, h2.1⟩, h2.2, h2.2⟩
  · rw [explicitMap_eq]; exact sinMap_lip hp hq he hpq
  · intro v
    constructor
    · intro h; exact ⟨_, h.symm⟩
    · rintro ⟨c, rfl⟩; simp [explicitMap]
  · intro t ht z hz
    rw [explicitMap_eq] at hz ⊢
    have h1 := sinMap_path hpe hqe hpq ht.1 hz
    rw [sinMap, h1]
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.smul_mk, smul_eq_mul]
    ext <;> simp only <;> ring
  · intro z hz
    rw [explicitMap_eq] at hz
    exact sinMap_path_diverges hp hq hpe hqe hpq hz
  · intro a ha0 ha1 x hx
    rw [explicitMap_eq] at hx
    ext w
    have h1 := sinMap_cluster hp hq hpe hqe hpq ha0 ha1 hx w
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.smul_mk, smul_eq_mul,
      mul_one] at h1
    have e1 : ((1 : ℝ) + -1) / 2 = 0 := by norm_num
    have e2 : ((1 : ℝ) - -1) / 4 = 1 / 2 := by norm_num
    have e3 : (1 : ℝ) / 2 / Real.sqrt 2 = 1 / (2 * Real.sqrt 2) := by rw [div_div]
    rw [e1, e2, e3] at h1
    show MapClusterPt w atTop x ↔ ∃ c : ℝ,
      |c| ≤ (if a < 1 then 1 / 2 else 1 / (2 * Real.sqrt 2)) ∧ w = (c, c)
    simpa only [sub_zero] using h1

end

/-! ### Examples of spaces whose norm is not smooth (Corollary 1.2) -/

/-- A corner of the unit ball. -/
lemma not_smooth_of_corner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e v : E}
    (h : ∀ t : ℝ, ‖e + t • v‖ = 1 + |t|) : ¬ Smooth E := by
  intro hE
  have he : e ≠ 0 := by
    rintro rfl
    have := h 0
    simp at this
  obtain ⟨f, hf⟩ := hE e he
  have h1 := hf v
  simp only [h] at h1
  have h2 : HasDerivAt (fun t : ℝ => |t|) (f v) 0 := by
    simpa using h1.sub_const 1
  exact not_differentiableAt_abs_zero h2.differentiableAt

/-- `C(K)` for a compact Hausdorff space with two points. -/
theorem not_smooth_continuousMap {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [Nontrivial K] : ¬ Smooth C(K, ℝ) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne K
  obtain ⟨g, hg0, hg1, hg⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := a))
    (isClosed_singleton (x := b)) (Set.disjoint_singleton.2 hab)
  have h0 : g a = 0 := hg0 rfl
  have h1 : g b = 1 := hg1 rfl
  refine not_smooth_of_corner (e := (1 : C(K, ℝ))) (v := g + g - 1) fun t => ?_
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    obtain ⟨h2, h3⟩ := hg x
    have h4 : |2 * g x - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h5 : (1 + t • (g + g - 1) : C(K, ℝ)) x = 1 + t * (2 * g x - 1) := by simp; ring_nf; simp
    rw [h5, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul]
    linarith [mul_le_of_le_one_right (abs_nonneg t) h4]
  · rcases le_total 0 t with ht | ht
    · have h2 := (1 + t • (g + g - 1) : C(K, ℝ)).norm_coe_le_norm b
      have h3 : (1 + t • (g + g - 1) : C(K, ℝ)) b = 1 + t := by simp [h1]
      rw [h3, Real.norm_of_nonneg (by linarith)] at h2
      rwa [abs_of_nonneg ht]
    · have h2 := (1 + t • (g + g - 1) : C(K, ℝ)).norm_coe_le_norm a
      have h3 : (1 + t • (g + g - 1) : C(K, ℝ)) a = 1 - t := by simp [h0]; ring
      rw [h3, Real.norm_of_nonneg (by linarith)] at h2
      rwa [abs_of_nonpos ht]

/-- `ℓ₁`. -/
theorem not_smooth_l1 : ¬ Smooth (lp (fun _ : ℕ => ℝ) 1) := by
  let e : lp (fun _ : ℕ => ℝ) 1 := lp.single 1 0 (1 : ℝ)
  let v : lp (fun _ : ℕ => ℝ) 1 := lp.single 1 1 (1 : ℝ)
  have hc : ∀ (t : ℝ) (n : ℕ), (e + t • v : lp (fun _ : ℕ => ℝ) 1) n = e n + t * v n := fun _ _ => rfl
  have he : ∀ n, e n = if n = 0 then 1 else 0 := fun n => by
    simp only [e, lp.single_apply, Pi.single_apply]
  have hv : ∀ n, v n = if n = 1 then 1 else 0 := fun n => by
    simp only [v, lp.single_apply, Pi.single_apply]
  refine not_smooth_of_corner (e := e) (v := v) fun t => ?_
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  rw [tsum_eq_sum (s := {0, 1}) (fun n hn => ?_)]
  · rw [sum_pair (by norm_num), hc, hc, he, hv, he, hv]; simp
  · simp only [mem_insert, mem_singleton, not_or] at hn
    rw [hc, he, hv]; simp [hn.1, hn.2]

/-- The coordinates used for `ℓ_∞` and `c₀`. -/
lemma corner_coord (t : ℝ) (n : ℕ) :
    |(if n = 0 then (1 : ℝ) else if n = 1 then 1 else 0)
      + t * (if n = 0 then (1 : ℝ) else if n = 1 then -1 else 0)| ≤ 1 + |t| := by
  split_ifs
  · exact (abs_add_le _ _).trans (by simp)
  · exact (abs_add_le _ _).trans (by simp)
  · simp; positivity

/-- `ℓ_∞`. -/
theorem not_smooth_linfty : ¬ Smooth (lp (fun _ : ℕ => ℝ) ⊤) := by
  let e : lp (fun _ : ℕ => ℝ) ⊤ := lp.single ⊤ 0 (1 : ℝ) + lp.single ⊤ 1 (1 : ℝ)
  let v : lp (fun _ : ℕ => ℝ) ⊤ := lp.single ⊤ 0 (1 : ℝ) - lp.single ⊤ 1 (1 : ℝ)
  have hc : ∀ (t : ℝ) (n : ℕ), (e + t • v : lp (fun _ : ℕ => ℝ) ⊤) n = e n + t * v n := fun _ _ => rfl
  have he : ∀ n, e n = if n = 0 then 1 else if n = 1 then 1 else 0 := fun n => by
    have h1 : e n = lp.single (E := fun _ : ℕ => ℝ) ⊤ 0 (1 : ℝ) n
      + lp.single (E := fun _ : ℕ => ℝ) ⊤ 1 (1 : ℝ) n := rfl
    rw [h1, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> first | omega | simp
  have hv : ∀ n, v n = if n = 0 then 1 else if n = 1 then -1 else 0 := fun n => by
    have h1 : v n = lp.single (E := fun _ : ℕ => ℝ) ⊤ 0 (1 : ℝ) n
      - lp.single (E := fun _ : ℕ => ℝ) ⊤ 1 (1 : ℝ) n := rfl
    rw [h1, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> first | omega | simp
  refine not_smooth_of_corner (e := e) (v := v) fun t => le_antisymm ?_ ?_
  · refine lp.norm_le_of_forall_le (by positivity) fun n => ?_
    rw [hc, he, hv]; exact corner_coord t n
  · rcases le_total 0 t with ht | ht
    · have h2 := lp.norm_apply_le_norm (by simp) (e + t • v) 0
      rw [hc, he, hv, Real.norm_eq_abs] at h2
      simp only [ite_true, mul_one] at h2
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 + t)] at h2
      rwa [abs_of_nonneg ht]
    · have h2 := lp.norm_apply_le_norm (by simp) (e + t • v) 1
      rw [hc, he, hv, Real.norm_eq_abs] at h2
      simp only [one_ne_zero, ite_false, ite_true, mul_neg, mul_one] at h2
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 + -t)] at h2
      rwa [abs_of_nonpos ht]

/-- A finitely supported element of `c₀`. -/
noncomputable def c0mk (a b : ℝ) : ZeroAtInftyContinuousMap ℕ ℝ where
  toFun n := if n = 0 then a else if n = 1 then b else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- `c₀`. -/
theorem not_smooth_c0 : ¬ Smooth (ZeroAtInftyContinuousMap ℕ ℝ) := by
  have hc : ∀ (t : ℝ) (n : ℕ), (c0mk 1 1 + t • c0mk 1 (-1)) n
      = (if n = 0 then (1 : ℝ) else if n = 1 then 1 else 0)
        + t * (if n = 0 then (1 : ℝ) else if n = 1 then -1 else 0) := fun _ _ => rfl
  refine not_smooth_of_corner (e := c0mk 1 1) (v := c0mk 1 (-1)) fun t => ?_
  have hle : ∀ n, ‖(c0mk 1 1 + t • c0mk 1 (-1)) n‖ ≤ ‖c0mk 1 1 + t • c0mk 1 (-1)‖ := fun n => by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact (c0mk 1 1 + t • c0mk 1 (-1)).toBCF.norm_coe_le_norm n
  refine le_antisymm ?_ ?_
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]
    intro n
    show ‖(c0mk 1 1 + t • c0mk 1 (-1)) n‖ ≤ _
    rw [hc]; exact corner_coord t n
  · rcases le_total 0 t with ht | ht
    · have h2 := hle 0
      rw [hc, Real.norm_eq_abs] at h2
      simp only [ite_true, mul_one] at h2
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 + t)] at h2
      rwa [abs_of_nonneg ht]
    · have h2 := hle 1
      rw [hc, Real.norm_eq_abs] at h2
      simp only [one_ne_zero, ite_false, ite_true, mul_neg, mul_one] at h2
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 + -t)] at h2
      rwa [abs_of_nonpos ht]

open MeasureTheory in
/-- `L₁[0,1]`. -/
theorem not_smooth_L1 : ¬ Smooth (Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hA : MeasurableSet (Set.Icc (0 : ℝ) (1 / 2)) := measurableSet_Icc
  have hB : MeasurableSet (Set.Ioc (1 / 2 : ℝ) 1) := measurableSet_Ioc
  have hμA : μ (Set.Icc (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 2) := by
    rw [Measure.restrict_apply hA, Set.inter_eq_left.2 (Set.Icc_subset_Icc le_rfl (by norm_num)),
      Real.volume_Icc]; norm_num
  have hμB : μ (Set.Ioc (1 / 2 : ℝ) 1) = ENNReal.ofReal (1 / 2) := by
    rw [Measure.restrict_apply hB, Set.inter_eq_left.2 (show Set.Ioc (1 / 2 : ℝ) 1 ⊆ Set.Icc 0 1 from
        fun x hx => ⟨by linarith [hx.1], hx.2⟩),
      Real.volume_Ioc]; norm_num
  have hA' : μ (Set.Icc (0 : ℝ) (1 / 2)) ≠ ⊤ := by rw [hμA]; exact ENNReal.ofReal_ne_top
  have hB' : μ (Set.Ioc (1 / 2 : ℝ) 1) ≠ ⊤ := by rw [hμB]; exact ENNReal.ofReal_ne_top
  let e : Lp ℝ 1 μ := indicatorConstLp 1 hA hA' (2 : ℝ)
  let v : Lp ℝ 1 μ := indicatorConstLp 1 hB hB' (2 : ℝ)
  refine not_smooth_of_corner (e := e) (v := v) fun t => ?_
  rw [L1.norm_eq_integral_norm]
  have h1 : (fun a => ‖(e + t • v : Lp ℝ 1 μ) a‖) =ᵐ[μ] fun a =>
      (Set.Icc (0 : ℝ) (1 / 2)).indicator (fun _ => (2 : ℝ)) a
        + (Set.Ioc (1 / 2 : ℝ) 1).indicator (fun _ => |t| * 2) a := by
    filter_upwards [Lp.coeFn_add e (t • v), Lp.coeFn_smul t v,
      indicatorConstLp_coeFn (p := 1) (hs := hA) (hμs := hA') (c := (2 : ℝ)),
      indicatorConstLp_coeFn (p := 1) (hs := hB) (hμs := hB') (c := (2 : ℝ))] with a h2 h3 h4 h5
    rw [h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5]
    by_cases ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)
    · have hb : a ∉ Set.Ioc (1 / 2 : ℝ) 1 := fun h => by linarith [h.1, ha.2]
      rw [Set.indicator_of_mem ha, Set.indicator_of_notMem hb, Set.indicator_of_notMem hb]; simp
    · by_cases hb : a ∈ Set.Ioc (1 / 2 : ℝ) 1
      · rw [Set.indicator_of_notMem ha, Set.indicator_of_mem hb, Set.indicator_of_mem hb]; simp
      · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem hb, Set.indicator_of_notMem hb]; simp
  rw [integral_congr_ae h1, integral_add ((integrable_const _).indicator hA)
    ((integrable_const _).indicator hB), integral_indicator_const _ hA, integral_indicator_const _ hB]
  simp only [Measure.real, hμA, hμB, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by norm_num)]; ring

/-! ### Dependence on the norm (Proposition 5.1) -/

universe v

/-- **Proposition 5.1.** Every normed space of dimension at least two has a renorming, arbitrarily close
to the original norm, that is not smooth. -/
theorem exists_renorm {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdim : 2 ≤ Module.rank ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Type v) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (L : E ≃L[ℝ] F),
      (∀ x, ‖x‖ ≤ ‖L x‖ ∧ ‖L x‖ ≤ (1 + ε) * ‖x‖) ∧ ¬ Smooth F := by
  have hnt : Nontrivial E := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [rank_subsingleton'] at hdim
    norm_num at hdim
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  let e : E := ‖e₀‖⁻¹ • e₀
  have he : ‖e‖ = 1 := by
    simp only [e]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 he₀)]
  obtain ⟨f, hf1, hfe⟩ := exists_supports e
  rw [he] at hfe
  have hfle : ∀ x, |f x| ≤ ‖x‖ := fun x => by
    simpa using (f.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hf1)
  obtain ⟨w, hw0, hfw⟩ : ∃ w : E, w ≠ 0 ∧ f w = 0 := by
    by_contra h
    push Not at h
    have hinj : Function.Injective (f : E →ₗ[ℝ] ℝ) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hx0
      exact h x hx0 hx
    have h1 := LinearMap.lift_rank_le_of_injective _ hinj
    rw [Module.rank_self, Cardinal.lift_one] at h1
    have h2 : Module.rank ℝ E ≤ 1 := by simpa using h1
    exact absurd (hdim.trans h2) (by norm_num)
  let A : E →L[ℝ] ℝ := (1 + ε) • f
  have hA : ∀ x, A x = (1 + ε) * f x := fun x => rfl
  let F : Submodule ℝ (E × ℝ) := LinearMap.graph (A : E →ₗ[ℝ] ℝ)
  let L₁ : E →L[ℝ] F := ((ContinuousLinearMap.id ℝ E).prod A).codRestrict F fun x => by
    rw [LinearMap.mem_graph_iff]; rfl
  let L₂ : F →L[ℝ] E := (ContinuousLinearMap.fst ℝ E ℝ).comp F.subtypeL
  let L : E ≃L[ℝ] F := ContinuousLinearEquiv.ofContinuousLinearMap L₁ L₂
    (ContinuousLinearMap.ext fun y => by
      apply Subtype.ext
      have h := (LinearMap.mem_graph_iff _ _).1 y.2
      exact Prod.ext rfl h.symm)
    (ContinuousLinearMap.ext fun x => rfl)
  have hL : ∀ x, ‖L x‖ = max ‖x‖ |(1 + ε) * f x| := fun x => rfl
  have hle : ∀ x, ‖x‖ ≤ ‖L x‖ := fun x => by rw [hL]; exact le_max_left _ _
  refine ⟨F, inferInstance, inferInstance, L, fun x => ⟨hle x, ?_⟩, fun hF => ?_⟩
  · rw [hL, abs_mul, abs_of_pos (by linarith : 0 < 1 + ε)]
    refine max_le ?_ (mul_le_mul_of_nonneg_left (hfle x) (by linarith))
    nlinarith [norm_nonneg x]
  · -- a point where both functionals support the new norm
    let y : ℝ → E := fun t => (1 - t) • e + t • w
    have hfy : ∀ t, f (y t) = 1 - t := fun t => by simp [y, hfe, hfw]
    have hcont : Continuous fun t => ‖y t‖ - (1 + ε) * f (y t) := by
      have : Continuous y := by fun_prop
      fun_prop
    obtain ⟨t, ht, ht0⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, ‖y t‖ - (1 + ε) * f (y t) = 0 := by
      have h1 := intermediate_value_Icc zero_le_one hcont.continuousOn
      refine h1 ⟨?_, ?_⟩
      · simp only [hfy]; simp [y, he]; linarith
      · simp only [hfy]; simp [y]
    set x := y t with hx
    have hx0 : x ≠ 0 := by
      intro h
      have h1 := hfy t
      rw [← hx, h, map_zero] at h1
      have h2 : t = 1 := by linarith
      apply hw0
      rw [← h, hx, h2]; simp [y]
    have hfx : (1 + ε) * f x = ‖x‖ := by linarith
    obtain ⟨g, hg1, hgx⟩ := exists_supports x
    have hLx : ‖L x‖ = ‖x‖ := by rw [hL, hfx, abs_of_nonneg (norm_nonneg x), max_self]
    have hnorm : ∀ h : E →L[ℝ] ℝ, (∀ z, |h z| ≤ ‖L z‖) →
        ‖h.comp (L.symm : F →L[ℝ] E)‖ ≤ 1 := by
      intro h hh
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
      have h1 := hh (L.symm z)
      rw [L.apply_symm_apply] at h1
      rw [one_mul]; exact h1
    have hp : Supports (g.comp (L.symm : F →L[ℝ] E)) (L x) :=
      ⟨hnorm g fun z => by
        have := (g.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) hg1)
        exact this.trans (hle z),
        by show g (L.symm (L x)) = _; rw [L.symm_apply_apply, hgx, hLx]⟩
    have hq : Supports (A.comp (L.symm : F →L[ℝ] E)) (L x) :=
      ⟨hnorm A fun z => by rw [hL, hA]; exact le_max_right _ _,
        by show A (L.symm (L x)) = _; rw [L.symm_apply_apply, hA, hfx, hLx]⟩
    have hLx0 : L x ≠ 0 := by
      rw [← norm_ne_zero_iff, hLx]; exact norm_ne_zero_iff.2 hx0
    have heq := hF.supports_unique hLx0 hp hq
    have h1 : g e = A e := by
      have h2 := congrArg (fun k : F →L[ℝ] ℝ => k (L e)) heq
      have h3 : g (L.symm (L e)) = A (L.symm (L e)) := h2
      rwa [L.symm_apply_apply] at h3
    have h2 : g e ≤ 1 := by
      have := (g.le_opNorm e).trans (mul_le_of_le_one_left (norm_nonneg e) hg1)
      rw [he] at this
      exact (le_abs_self _).trans this
    rw [h1, hA, hfe] at h2
    linarith

/-! ### Order of the quantifiers (Proposition 5.2) -/

/-- **Proposition 5.2.** For a single nonexpansive map of a compact convex set, suitable parameters
always exist. -/
theorem exists_good_parameters {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : IsCompact C) (hconv : Convex ℝ C) {T : E → E} (hmaps : Set.MapsTo T C C)
    (hlip : LipschitzOnWith 1 T C) {u : E} (hu : u ∈ C) :
    ∃ lam : ℕ → ℝ, (∀ n, 0 < lam n ∧ lam n < 1) ∧ Tendsto lam atTop (𝓝 0) ∧ ¬ Summable lam ∧
      ∃ l ∈ C, T l = l ∧ ∀ x : ℕ → E, x 0 ∈ C → IsHalpern lam T u x → Tendsto x atTop (𝓝 l) := by
  obtain ⟨D, hD⟩ : ∃ D, ∀ y ∈ C, ∀ z ∈ C, ‖y - z‖ ≤ D := by
    obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hC.isBounded
    exact ⟨D, fun y hy z hz => by rw [← dist_eq_norm]; exact hD hy hz⟩
  have hD0 : 0 ≤ D := by simpa using hD u hu u hu
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  have hr1 : ∀ k, r k < 1 := fun k => by
    rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  choose y hyC hy using fun k => exists_path hC hconv hmaps hlip hu (hr0 k) (hr1 k).le
  obtain ⟨l, hlC, ψ, hψ, hl⟩ := hC.tendsto_subseq hyC
  let s : ℕ → ℝ := r ∘ ψ
  let w : ℕ → E := y ∘ ψ
  have hs0 : ∀ k, 0 < s k := fun k => hr0 _
  have hs1 : ∀ k, s k < 1 := fun k => hr1 _
  have hslim : Tendsto s atTop (𝓝 0) := tendsto_inv_two.comp hψ.tendsto_atTop
  have hwC : ∀ k, w k ∈ C := fun k => hyC _
  have hw : ∀ k, w k = s k • u + (1 - s k) • T (w k) := fun k => hy _
  have hwl : Tendsto w atTop (𝓝 l) := hl
  have hTl : T l = l := by
    refine fixed_of_lim hC.isClosed hlip hwC hwl ?_
    have h1 : Tendsto (fun k => s k * D) atTop (𝓝 0) := by simpa using hslim.mul_const D
    refine squeeze_zero_norm (fun k => ?_) h1
    have e1 : w k - T (w k) = s k • (u - T (w k)) := by
      nth_rewrite 1 [hw k]; module
    rw [e1, norm_smul, Real.norm_of_nonneg (hs0 k).le]
    exact mul_le_mul_of_nonneg_left (hD _ hu _ (hmaps (hwC k))) (hs0 k).le
  -- lengths of the blocks
  have hM : ∀ k, ∃ M : ℕ, 1 ≤ M * s k ∧ (1 - s k) ^ M * D ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have h1 : Tendsto (fun M : ℕ => (M : ℝ) * s k) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (hs0 k)
    have h2 : Tendsto (fun M : ℕ => (1 - s k) ^ M * D) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hs1 k])
        (by linarith [hs0 k])).mul_const D
    obtain ⟨M, h3, h4⟩ := ((h1.eventually_ge_atTop 1).and
      (h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)))).exists
    exact ⟨M, h3, h4.le⟩
  choose M hM1 hM2 using hM
  have hMpos : ∀ k, 1 ≤ M k := by
    intro k
    by_contra h
    have h0 : M k = 0 := by omega
    have := hM1 k
    rw [h0] at this; norm_num at this
  let N : ℕ → ℕ := fun k => ∑ i ∈ range k, M i
  have hNs : ∀ k, N (k + 1) = N k + M k := fun k => sum_range_succ _ _
  have hNk : ∀ k, k ≤ N k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => rw [hNs]; have := hMpos k; omega
  have hNmono : Monotone N := monotone_nat_of_le_succ fun k => by rw [hNs]; omega
  classical
  let κ : ℕ → ℕ := fun n => Nat.findGreatest (fun k => N k ≤ n) n
  have hκ1 : ∀ n, N (κ n) ≤ n := fun n =>
    Nat.findGreatest_spec (P := fun k => N k ≤ n) (Nat.zero_le n) (by simp [N])
  have hκ3 : ∀ K n, N K ≤ n → K ≤ κ n := fun K n h =>
    Nat.le_findGreatest ((hNk K).trans h) h
  have hκ2 : ∀ n, n < N (κ n + 1) := by
    intro n
    by_contra h
    have := hκ3 (κ n + 1) n (not_lt.1 h)
    omega
  have hκ : ∀ k n, N k ≤ n → n < N (k + 1) → κ n = k := by
    intro k n h1 h2
    refine le_antisymm ?_ (hκ3 k n h1)
    by_contra h
    have := hNmono (show k + 1 ≤ κ n by omega)
    have := hκ1 n
    omega
  have hκlim : Tendsto κ atTop atTop :=
    tendsto_atTop.2 fun K => (eventually_ge_atTop (N K)).mono fun n hn => hκ3 K n hn
  refine ⟨fun n => s (κ n), fun n => ⟨hs0 _, hs1 _⟩, hslim.comp hκlim, ?_, l, hlC, hTl, ?_⟩
  · -- the series diverges
    have h1 : ∀ k : ℕ, (k : ℝ) ≤ ∑ n ∈ range (N k), s (κ n) := by
      intro k
      induction k with
      | zero => simp [N]
      | succ k ih =>
        rw [← sum_range_add_sum_Ico _ (hNmono (Nat.le_succ k))]
        have h2 : ∑ n ∈ Ico (N k) (N (k + 1)), s (κ n) = M k * s k := by
          rw [sum_congr rfl fun n hn => by
            rw [hκ k n (mem_Ico.1 hn).1 (mem_Ico.1 hn).2]]
          rw [sum_const, Nat.card_Ico, hNs, Nat.add_sub_cancel_left, nsmul_eq_mul]
        rw [h2]; push_cast; linarith [hM1 k]
    intro hsum
    obtain ⟨k, hk⟩ := exists_nat_gt (∑' n, s (κ n))
    have h2 := hsum.sum_le_tsum (range (N k)) fun n _ => (hs0 _).le
    linarith [h1 k]
  · intro x hx0 hx
    have hxC : ∀ n, x n ∈ C := by
      intro n
      induction n with
      | zero => exact hx0
      | succ n ih =>
        rw [hx n]
        exact hconv hu (hmaps ih) (hs0 _).le (by linarith [hs1 (κ n)]) (by ring)
    have hstep : ∀ k j, j ≤ M k → ‖x (N k + j) - w k‖ ≤ (1 - s k) ^ j * ‖x (N k) - w k‖ := by
      intro k j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 : κ (N k + j) = k := hκ k _ (Nat.le_add_right _ _) (by rw [hNs]; omega)
        have h2 := hx (N k + j)
        simp only [h1] at h2
        have h3 : x (N k + (j + 1)) - w k = (1 - s k) • (T (x (N k + j)) - T (w k)) := by
          rw [← add_assoc, h2]; linear_combination (norm := module) (-1 : ℝ) • hw k
        rw [h3, norm_smul, Real.norm_of_nonneg (by linarith [hs1 k]), pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left ((lip_norm hlip (hxC _) (hwC k)).trans (ih (by omega)))
          (by linarith [hs1 k])
    have hend : ∀ k, ‖x (N (k + 1)) - w k‖ ≤ 1 / ((k : ℝ) + 1) := by
      intro k
      have h1 := hstep k (M k) le_rfl
      rw [← hNs] at h1
      refine h1.trans ((mul_le_mul_of_nonneg_left (hD _ (hxC _) _ (hwC k)) ?_).trans (hM2 k))
      exact pow_nonneg (by linarith [hs1 k]) _
    have hblock : ∀ n, 1 ≤ κ n → ‖x n - w (κ n)‖
        ≤ 1 / (((κ n - 1 : ℕ) : ℝ) + 1) + ‖w (κ n - 1) - w (κ n)‖ := by
      intro n hn
      obtain ⟨k, hk⟩ : ∃ k, κ n = k + 1 := ⟨κ n - 1, by omega⟩
      have h1 := hκ1 n
      have h2 := hκ2 n
      rw [hk] at h1 h2 ⊢
      rw [hNs] at h2
      have h3 := hstep (k + 1) (n - N (k + 1)) (by omega)
      rw [Nat.add_sub_cancel' h1] at h3
      rw [Nat.add_sub_cancel]
      refine h3.trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀
        (by linarith [hs1 (k + 1)]) (by linarith [hs0 (k + 1)]))).trans ?_)
      calc ‖x (N (k + 1)) - w (k + 1)‖
          = ‖(x (N (k + 1)) - w k) + (w k - w (k + 1))‖ := by rw [sub_add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact hend k)
    have hpred : Tendsto (fun n => κ n - 1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hκlim
    have hb : Tendsto (fun n => 1 / (((κ n - 1 : ℕ) : ℝ) + 1) + ‖w (κ n - 1) - w (κ n)‖) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hpred
      have h2 := ((hwl.comp hpred).sub (hwl.comp hκlim)).norm
      rw [sub_self, norm_zero] at h2
      simpa using h1.add h2
    have h1 : Tendsto (fun n => x n - w (κ n)) atTop (𝓝 0) :=
      squeeze_zero_norm' ((hκlim.eventually_ge_atTop 1).mono hblock) hb
    simpa using h1.add (hwl.comp hκlim)

end ReichHalpern
