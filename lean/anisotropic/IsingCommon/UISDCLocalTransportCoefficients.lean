module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Order.Filter.ENNReal
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Actual analytic Taylor coefficients and ordinary formal multiplication/composition
used in the shrinking-circle proof of the boundary-indicator transport lemma. -/
@[expose] public section

namespace LinIsing.UISDC.Negative.Transport
noncomputable section
open Filter Set Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1600000


def indicatorWeight (n : ℕ) : ℝ := Real.log n / n

def weightedRoot (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  indicatorWeight n * ‖a n‖ ^ ((n : ℝ)⁻¹)

def logarithmicIndicator (a : ℕ → ℂ) : ℝ≥0∞ :=
  limsup (fun n : ℕ => ENNReal.ofReal (weightedRoot a n)) atTop

theorem indicatorWeight_nonneg (n : ℕ) : 0 ≤ indicatorWeight n := by
  rcases n with _ | n
  · simp [indicatorWeight]
  · apply div_nonneg _ (Nat.cast_nonneg _)
    exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))

theorem weightedRoot_nonneg (a : ℕ → ℂ) (n : ℕ) : 0 ≤ weightedRoot a n :=
  mul_nonneg (indicatorWeight_nonneg n) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Read a finite nonnegative indicator back as the ordinary real limsup
used in the paper. Eventual boundedness is derived, not assumed. -/
theorem real_limsup_eq_of_indicator_eq (a : ℕ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (h : logarithmicIndicator a = ENNReal.ofReal K) :
    limsup (weightedRoot a) atTop = K := by
  have hlt : logarithmicIndicator a < ENNReal.ofReal (K + 1) := by
    rw [h]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have he : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (weightedRoot a n) ≤ ENNReal.ofReal (K + 1) :=
    (eventually_lt_of_limsup_lt hlt).mono (fun _ hn => hn.le)
  have ht := ENNReal.limsup_toReal_eq ENNReal.ofReal_ne_top he
  simp only [ENNReal.toReal_ofReal (weightedRoot_nonneg a _)] at ht
  change _ = (logarithmicIndicator a).toReal at ht
  rw [h, ENNReal.toReal_ofReal hK] at ht
  exact ht

theorem weightedRoot_neg (a : ℕ → ℂ) (n : ℕ) :
    weightedRoot (fun j => -a j) n = weightedRoot a n := by
  simp [weightedRoot]

theorem weightedRoot_add_le (a b : ℕ → ℂ) (n : ℕ) :
    weightedRoot (fun j => a j + b j) n ≤ weightedRoot a n + weightedRoot b n := by
  rcases n with _ | n
  · simp [weightedRoot, indicatorWeight]
  · have hpow : (((n + 1 : ℕ) : ℝ)⁻¹) ≤ 1 := by
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    unfold weightedRoot
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (indicatorWeight_nonneg _)
    calc
      ‖a (n + 1) + b (n + 1)‖ ^ (((n + 1 : ℕ) : ℝ)⁻¹)
          ≤ (‖a (n + 1)‖ + ‖b (n + 1)‖) ^ (((n + 1 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) (by positivity)
      _ ≤ _ := Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _)
        (by positivity) hpow

/-- Addition of a sequence with vanishing weighted roots preserves the full
indicator, including infinite indicators. -/
theorem logarithmicIndicator_add_of_weightedRoot_tendsto_zero (a b : ℕ → ℂ)
    (hb : Tendsto (weightedRoot b) atTop (𝓝 0)) :
    logarithmicIndicator (fun n => a n + b n) = logarithmicIndicator a := by
  have hb' : Tendsto (fun n => ENNReal.ofReal (weightedRoot b n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hb
  have hup (a b : ℕ → ℂ)
      (hb : Tendsto (fun n => ENNReal.ofReal (weightedRoot b n)) atTop (𝓝 0)) :
      logarithmicIndicator (fun n => a n + b n) ≤ logarithmicIndicator a := by
    calc
      logarithmicIndicator (fun n => a n + b n)
          ≤ limsup (fun n => ENNReal.ofReal (weightedRoot a n) +
              ENNReal.ofReal (weightedRoot b n)) atTop := by
        refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
        apply Eventually.of_forall
        intro n
        rw [← ENNReal.ofReal_add (weightedRoot_nonneg a n) (weightedRoot_nonneg b n)]
        exact ENNReal.ofReal_le_ofReal (weightedRoot_add_le a b n)
      _ = logarithmicIndicator a := ENNReal.limsup_add_of_right_tendsto_zero hb _
  apply le_antisymm (hup a b hb')
  have hneg : Tendsto (fun n => ENNReal.ofReal (weightedRoot (fun j => -b j) n))
      atTop (𝓝 0) := by simpa only [weightedRoot_neg] using hb'
  simpa only [add_neg_cancel_right] using hup (fun n => a n + b n) (fun n => -b n) hneg

theorem indicatorWeight_tendsto_zero : Tendsto indicatorWeight atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0)
  simpa only [indicatorWeight, pow_one, one_mul, add_zero, Function.comp_def] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop

/-- Every geometrically bounded coefficient sequence has zero weighted-root
limit. The bound concerns coefficients, not a claim about an Ising function. -/
theorem weightedRoot_tendsto_zero_of_geometric_bound (b : ℕ → ℂ)
    {C R : ℝ} (hC : 0 < C) (hR : 0 ≤ R)
    (hb : ∀ n : ℕ, ‖b n‖ ≤ C * R ^ n) :
    Tendsto (weightedRoot b) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hcpow : Tendsto (fun n : ℕ => C ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero, Function.comp_def] using
      (Real.continuousAt_const_rpow hC.ne').tendsto.comp hinv
  have hmajor : Tendsto (fun n : ℕ => indicatorWeight n *
      (C ^ ((n : ℝ)⁻¹) * R)) atTop (𝓝 0) := by
    simpa using indicatorWeight_tendsto_zero.mul (hcpow.mul_const R)
  apply squeeze_zero' (Eventually.of_forall (weightedRoot_nonneg b)) _ hmajor
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  unfold weightedRoot
  apply mul_le_mul_of_nonneg_left _ (indicatorWeight_nonneg n)
  calc
    ‖b n‖ ^ ((n : ℝ)⁻¹) ≤ (C * R ^ n) ^ ((n : ℝ)⁻¹) :=
      Real.rpow_le_rpow (norm_nonneg _) (hb n) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hC.le (pow_nonneg hR _), Real.pow_rpow_inv_natCast hR hn]

theorem logarithmicIndicator_add_geometric (a b : ℕ → ℂ)
    {C R : ℝ} (hC : 0 < C) (hR : 0 ≤ R)
    (hb : ∀ n : ℕ, ‖b n‖ ≤ C * R ^ n) :
    logarithmicIndicator (fun n => a n + b n) = logarithmicIndicator a :=
  logarithmicIndicator_add_of_weightedRoot_tendsto_zero a b
    (weightedRoot_tendsto_zero_of_geometric_bound b hC hR hb)

theorem indicatorWeight_pos {n : ℕ} (hn : 1 < n) : 0 < indicatorWeight n := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  exact div_pos (Real.log_pos hnR) (zero_lt_one.trans hnR)

theorem indicatorWeight_tendsto_nhdsGT : Tendsto indicatorWeight atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨indicatorWeight_tendsto_zero, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  exact indicatorWeight_pos (by omega)

theorem inverse_indicatorWeight_tendsto_atTop :
    Tendsto (fun n => (indicatorWeight n)⁻¹) atTop atTop :=
  tendsto_inv_nhdsGT_zero.comp indicatorWeight_tendsto_nhdsGT

/-- A finite limsup yields one common coefficient envelope up to any
larger type, for every coefficient below the current order. -/
theorem coefficient_initial_segment_envelope (a : ℕ → ℂ) {K L : ℝ}
    (hK : 0 ≤ K) (hL : K < L) (hI : logarithmicIndicator a ≤ ENNReal.ofReal K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ n ≤ j,
      ‖a n‖ ≤ C * (L / indicatorWeight j) ^ n := by
  have hL0 : 0 < L := hK.trans_lt hL
  have hlt : logarithmicIndicator a < ENNReal.ofReal L :=
    hI.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hL0).mpr hL)
  have he : ∀ᶠ n : ℕ in atTop, weightedRoot a n ≤ L := by
    filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
    exact ((ENNReal.ofReal_lt_ofReal_iff hL0).mp hn).le
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (he.and ((eventually_ge_atTop (2 : ℕ)).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1))))
  let C : ℝ := 1 + ∑ n ∈ Finset.range N, ‖a n‖
  have hC1 : 1 ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hC : 0 < C := zero_lt_one.trans_le hC1
  refine ⟨C, hC, ?_⟩
  have hb : Tendsto (fun j => L / indicatorWeight j) atTop atTop := by
    simpa only [div_eq_mul_inv] using inverse_indicatorWeight_tendsto_atTop.const_mul_atTop hL0
  filter_upwards [eventually_ge_atTop N, hb.eventually_ge_atTop 1] with j hj hjb
  intro n hnj
  by_cases hn : N ≤ n
  · have hn' := hN n hn
    have hj' := hN j hj
    have hwn := indicatorWeight_pos (by omega : 1 < n)
    have hwj := indicatorWeight_pos (by omega : 1 < j)
    have hmono : indicatorWeight j ≤ indicatorWeight n :=
      Real.log_div_self_antitoneOn hn'.2.2 hj'.2.2 (by exact_mod_cast hnj)
    have hroot : ‖a n‖ ^ ((n : ℝ)⁻¹) ≤ L / indicatorWeight n := by
      apply (le_div_iff₀ hwn).mpr
      simpa only [weightedRoot, mul_comm] using hn'.1
    have hpow : ‖a n‖ ≤ (L / indicatorWeight j) ^ n := by
      calc
        _ = (‖a n‖ ^ ((n : ℝ)⁻¹)) ^ n :=
          (Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _)
          (hroot.trans (div_le_div_of_nonneg_left hL0.le hwj hmono)) n
    exact hpow.trans (le_mul_of_one_le_left (by positivity) hC1)
  · have hnmem : n ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hnC : ‖a n‖ ≤ C := by
      have hh := Finset.single_le_sum (fun k (_hk : k ∈ Finset.range N) => norm_nonneg (a k)) hnmem
      dsimp [C]
      linarith
    exact hnC.trans (le_mul_of_one_le_right hC.le (one_le_pow₀ hjb))

def cauchyProduct (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.mk b)

def unitCoefficients (n : ℕ) : ℂ := PowerSeries.coeff n (1 : PowerSeries ℂ)

def analyticTaylorCoefficient (u : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n u 0 / (n.factorial : ℂ)

theorem cauchyProduct_eq_sum (a b : ℕ → ℂ) (n : ℕ) :
    cauchyProduct a b n = ∑ k ∈ Finset.range (n + 1), a k * b (n - k) := by
  simp only [cauchyProduct, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem mk_cauchyProduct (a b : ℕ → ℂ) :
    PowerSeries.mk (cauchyProduct a b) = PowerSeries.mk a * PowerSeries.mk b := by
  ext n
  rw [PowerSeries.coeff_mk]
  rfl

theorem cauchyProduct_assoc (a b c : ℕ → ℂ) :
    cauchyProduct (cauchyProduct a b) c = cauchyProduct a (cauchyProduct b c) := by
  funext n
  simp only [cauchyProduct, mk_cauchyProduct, mul_assoc]

theorem cauchyProduct_comm (a b : ℕ → ℂ) : cauchyProduct a b = cauchyProduct b a := by
  funext n
  simp only [cauchyProduct, mul_comm]

theorem cauchyProduct_one (a : ℕ → ℂ) : cauchyProduct a unitCoefficients = a := by
  have h : PowerSeries.mk unitCoefficients = (1 : PowerSeries ℂ) := by
    ext n
    rw [PowerSeries.coeff_mk]
    rfl
  funext n
  simp only [cauchyProduct, h, mul_one, PowerSeries.coeff_mk]

theorem analyticTaylorCoefficient_geometric {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) :
    ∃ D R : ℝ, 0 < D ∧ 0 ≤ R ∧ ∀ n, ‖analyticTaylorCoefficient u n‖ ≤ D * R ^ n := by
  have hseries := hu.hasFPowerSeriesAt
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hseries.radius_pos
  have hr0' : 0 < r := by exact_mod_cast hr0
  obtain ⟨D, hD, hbound⟩ :=
    (FormalMultilinearSeries.ofScalars ℂ (analyticTaylorCoefficient u)).norm_le_div_pow_of_pos_of_lt_radius hr0' hr
  refine ⟨D, (r : ℝ)⁻¹, hD, inv_nonneg.mpr r.coe_nonneg, ?_⟩
  intro n
  simpa only [FormalMultilinearSeries.ofScalars_norm, div_eq_mul_inv, inv_pow] using hbound n

theorem factorial_choose_ratio {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℂ) / (n.factorial : ℂ) =
      1 / ((k.factorial : ℂ) * ((n - k).factorial : ℂ)) := by
  have hfac : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  apply (div_eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero n)
    (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k)
      (by exact_mod_cast Nat.factorial_ne_zero (n - k)))).mpr
  simpa only [one_mul, ← mul_assoc] using hfac

theorem cauchyProduct_analyticTaylorCoefficient {u v : ℂ → ℂ}
    (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0) :
    cauchyProduct (analyticTaylorCoefficient u) (analyticTaylorCoefficient v) =
      analyticTaylorCoefficient (fun z => u z * v z) := by
  funext n
  rw [cauchyProduct_eq_sum]
  unfold analyticTaylorCoefficient
  rw [iteratedDeriv_fun_mul hu.contDiffAt hv.contDiffAt, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
  have hh := factorial_choose_ratio hkn
  calc
    _ = (1 / ((k.factorial : ℂ) * ((n - k).factorial : ℂ))) *
        iteratedDeriv k u 0 * iteratedDeriv (n - k) v 0 := by ring
    _ = _ := by rw [← hh]; ring

theorem analyticTaylorCoefficient_one :
    analyticTaylorCoefficient (fun _ : ℂ => (1 : ℂ)) = unitCoefficients := by
  funext n
  cases n <;> simp [analyticTaylorCoefficient, unitCoefficients, iteratedDeriv_const]

theorem cauchyProduct_analytic_inverse {u : ℂ → ℂ}
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0) :
    cauchyProduct (analyticTaylorCoefficient u) (analyticTaylorCoefficient u⁻¹) =
      unitCoefficients := by
  rw [cauchyProduct_analyticTaylorCoefficient hu (hu.inv hu0), ← analyticTaylorCoefficient_one]
  funext n
  unfold analyticTaylorCoefficient
  congr 1
  apply Filter.EventuallyEq.iteratedDeriv_eq n
  filter_upwards [hu.continuousAt.eventually_ne hu0] with z hz
  exact mul_inv_cancel₀ hz

theorem ofScalars_coeff_eq (P : FormalMultilinearSeries ℂ ℂ ℂ) :
    FormalMultilinearSeries.ofScalars ℂ P.coeff = P := by
  ext n
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
    FormalMultilinearSeries.coeff_ofScalars]

def composeCoefficients (a b : ℕ → ℂ) : ℕ → ℂ :=
  ((FormalMultilinearSeries.ofScalars ℂ a).comp
    (FormalMultilinearSeries.ofScalars ℂ b)).coeff

theorem composeCoefficients_assoc (a b c : ℕ → ℂ) :
    composeCoefficients (composeCoefficients a b) c =
      composeCoefficients a (composeCoefficients b c) := by
  unfold composeCoefficients
  rw [ofScalars_coeff_eq, ofScalars_coeff_eq, FormalMultilinearSeries.comp_assoc]

theorem composeCoefficients_formula (a b : ℕ → ℂ) (j : ℕ) :
    composeCoefficients a b j =
      ∑ c : Composition j, a c.length * ∏ i : Fin c.length, b (c.blocksFun i) := by
  change ((FormalMultilinearSeries.ofScalars ℂ a).comp
    (FormalMultilinearSeries.ofScalars ℂ b)) j (fun _ => 1) = _
  simp [FormalMultilinearSeries.comp, FormalMultilinearSeries.compAlongComposition_apply,
    FormalMultilinearSeries.applyComposition, Function.comp_def, mul_comm]


theorem composeCoefficients_analytic {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) :
    composeCoefficients (analyticTaylorCoefficient f) (analyticTaylorCoefficient g) =
      analyticTaylorCoefficient (f ∘ g) := by
  have hf' : AnalyticAt ℂ f (g 0) := hg0.symm ▸ hf
  have hc := hf'.hasFPowerSeriesAt.comp hg.hasFPowerSeriesAt
  have hc' := (hf.comp_of_eq hg hg0).hasFPowerSeriesAt
  have heq := hc.eq_formalMultilinearSeries hc'
  funext j
  have hh := congrArg (fun P : FormalMultilinearSeries ℂ ℂ ℂ => P.coeff j) heq
  unfold composeCoefficients analyticTaylorCoefficient
  simpa only [hg0, FormalMultilinearSeries.coeff_ofScalars] using hh

theorem identity_scalar_series :
    FormalMultilinearSeries.ofScalars ℂ (analyticTaylorCoefficient (id : ℂ → ℂ)) =
      FormalMultilinearSeries.id ℂ ℂ 0 := by
  ext n
  rcases n with _ | _ | n <;>
    simp [FormalMultilinearSeries.id, FormalMultilinearSeries.ofScalars,
      analyticTaylorCoefficient, iteratedDeriv_id]

theorem composeCoefficients_id (a : ℕ → ℂ) :
    composeCoefficients a (analyticTaylorCoefficient (id : ℂ → ℂ)) = a := by
  unfold composeCoefficients
  rw [identity_scalar_series, FormalMultilinearSeries.comp_id]
  funext n
  exact FormalMultilinearSeries.coeff_ofScalars

theorem analyticTaylorCoefficient_germ_eq {f g : ℂ → ℂ} (hfg : f =ᶠ[𝓝 (0 : ℂ)] g) :
    analyticTaylorCoefficient f = analyticTaylorCoefficient g := by
  funext n
  unfold analyticTaylorCoefficient
  rw [hfg.iteratedDeriv_eq n]

theorem composeCoefficients_inverse (a : ℕ → ℂ) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (hfg : (f ∘ g) =ᶠ[𝓝 (0 : ℂ)] id) :
    composeCoefficients (composeCoefficients a (analyticTaylorCoefficient f))
      (analyticTaylorCoefficient g) = a := by
  rw [composeCoefficients_assoc, composeCoefficients_analytic hf hg hg0,
    analyticTaylorCoefficient_germ_eq hfg, composeCoefficients_id]

theorem analytic_coordinate_local_bound {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hg0 : g 0 = 0) {M : ℝ} (hM : ‖deriv g 0‖ < M) :
    ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℂ g (closedBall 0 r) ∧
      ∀ z ∈ closedBall 0 r, ‖g z‖ ≤ M * ‖z‖ := by
  have herr := hg.differentiableAt.hasDerivAt.isLittleO.bound (sub_pos.mpr hM)
  have hlinear : ∀ᶠ z in 𝓝 (0 : ℂ), ‖g z‖ ≤ M * ‖z‖ := by
    filter_upwards [herr] with z hz
    simp only [hg0, sub_zero, smul_eq_mul] at hz
    have hh := norm_add_le (g z - z * deriv g 0) (z * deriv g 0)
    rw [sub_add_cancel, norm_mul] at hh
    nlinarith only [hz, hh]
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.mp (hg.eventually_analyticAt.and hlinear)
  refine ⟨d / 2, by positivity, ?_, ?_⟩
  · intro z hz
    exact (hball ((mem_closedBall.mp hz).trans_lt (by linarith))).1
  · intro z hz
    exact (hball ((mem_closedBall.mp hz).trans_lt (by linarith))).2

end
end LinIsing.UISDC.Negative.Transport
