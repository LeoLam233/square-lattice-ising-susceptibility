import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import IsingCommon.UISDCLocalRadialTargets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Asymptotics

/-! UISDC 1956–1986. Integrate the actual one-sided derivative chain after subtracting
the normalized fractional or logarithmic monomial. The source of each declaration
and the task-specific authorization are recorded in workers/A2/reuse-declarations.tsv. -/

/- LogarithmicModel -/
namespace LinIsing.UISDC.RealRadialCalculus
noncomputable section
open Complex Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- Repeated primitive of log(x)+c, with all integration corrections kept.
`harmonic m` is exactly the finite sum ∑_{i=0}^{m-1} 1/(i+1). -/
def correctedLogPrimitive (m : ℕ) (c : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ)^m / (m.factorial : ℂ) *
    ((Real.log x : ℂ)+c-(harmonic m : ℂ))

theorem correctedLogPrimitive_hasDerivAt (m : ℕ) (c : ℂ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (correctedLogPrimitive (m+1) c) (correctedLogPrimitive m c x) x := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hmC : ((m+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hfC : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hd := (((hasDerivAt_id x).ofReal_comp.pow (m+1)).div_const
    ((m+1).factorial : ℂ)).mul
      (((Real.hasDerivAt_log hx).ofReal_comp.add_const c).sub_const
        (harmonic (m+1) : ℂ))
  convert! hd using 1
  simp only [correctedLogPrimitive, Nat.add_sub_cancel, id_eq,
    harmonic_succ, Nat.factorial_succ, Pi.pow_apply]
  push_cast
  rw [pow_succ]
  field_simp
  ring

/-- Every derivative before the logarithmic order, with its exact
polynomial power, factorial and harmonic correction. -/
theorem iteratedDeriv_correctedLogPrimitive (m j : ℕ) (hj : j ≤ m)
    (c : ℂ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv j (correctedLogPrimitive m c) x = correctedLogPrimitive (m-j) c x := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
      cases m with
      | zero => omega
      | succ m =>
          rw [iteratedDeriv_succ']
          have heq : deriv (correctedLogPrimitive (m+1) c) =ᶠ[𝓝 x]
              correctedLogPrimitive m c := by
            filter_upwards [eventually_ne_nhds hx] with y hy
            exact (correctedLogPrimitive_hasDerivAt m c hy).deriv
          rw [heq.iteratedDeriv_eq j, ih m (by omega)]
          simp only [Nat.succ_sub_succ_eq_sub]

/-- The displayed uncorrected radial singular monomial A*x^m*log(x)/m!. -/
def logarithmicMonomial (m : ℕ) (A : ℂ) (x : ℝ) : ℂ :=
  A * (x : ℂ)^m / (m.factorial : ℂ) * (Real.log x : ℂ)

theorem logarithmicMonomial_eq_corrected (m : ℕ) (A : ℂ) :
    logarithmicMonomial m A =
      fun x => A*correctedLogPrimitive m (harmonic m : ℂ) x := by
  funext x
  simp only [logarithmicMonomial, correctedLogPrimitive, add_sub_cancel_right]
  ring

theorem iteratedDeriv_logarithmicMonomial (m j : ℕ) (hj : j ≤ m)
    (A : ℂ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv j (logarithmicMonomial m A) x =
      A * ((x : ℂ)^(m-j) / ((m-j).factorial : ℂ)) *
        ((Real.log x : ℂ)+(harmonic m : ℂ)-(harmonic (m-j) : ℂ)) := by
  rw [logarithmicMonomial_eq_corrected, iteratedDeriv_const_mul_field,
    iteratedDeriv_correctedLogPrimitive m j hj _ hx]
  simp only [correctedLogPrimitive, mul_assoc]

/-- This is the exact H_m finite-part correction in the manuscript: after
m derivatives the uncorrected monomial gives A*(log(x)+H_m). -/
theorem logarithmicMonomial_critical_derivative (m : ℕ) (A : ℂ)
    {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv m (logarithmicMonomial m A) x =
      A*((Real.log x : ℂ)+(harmonic m : ℂ)) := by
  rw [iteratedDeriv_logarithmicMonomial m m le_rfl A hx]
  simp

/-- One more derivative is exactly A/x, including the factorial coefficient. -/
theorem logarithmicMonomial_pole_derivative (m : ℕ) (A : ℂ)
    {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv (m+1) (logarithmicMonomial m A) x = A/(x : ℂ) := by
  have heq : iteratedDeriv m (logarithmicMonomial m A) =ᶠ[𝓝 x]
      (fun y : ℝ => A*((Real.log y : ℂ)+(harmonic m : ℂ))) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact logarithmicMonomial_critical_derivative m A hy
  rw [iteratedDeriv_succ, heq.deriv_eq]
  simpa only [Complex.ofReal_inv, div_eq_mul_inv] using!
    (((Real.hasDerivAt_log hx).ofReal_comp.add_const (harmonic m : ℂ)).const_mul A).deriv

/-- The preceding derivative has precisely A*x*log(x) plus its linear
correction, which gives the last continuous derivative's leading increment. -/
theorem logarithmicMonomial_precritical_derivative {m : ℕ} (hm : 0 < m)
    (A : ℂ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv (m-1) (logarithmicMonomial m A) x =
      A*(x : ℂ)*((Real.log x : ℂ)+(harmonic m : ℂ)-1) := by
  rw [iteratedDeriv_logarithmicMonomial m (m-1) (by omega) A hx,
    show m-(m-1)=1 by omega]
  norm_num

end
end LinIsing.UISDC.RealRadialCalculus

/- HalfPowerModel -/
namespace LinIsing.UISDC.RealRadialCalculus
noncomputable section
open Complex Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def halfPowerCoefficient (m : ℕ) : ℝ :=
  Real.sqrt Real.pi / Real.Gamma ((m : ℝ)+1/2)

def halfPowerPrimitive (m : ℕ) (A : ℂ) (x : ℝ) : ℂ :=
  (halfPowerCoefficient m : ℂ)*A*(x^((m : ℝ)-1/2) : ℝ)

theorem halfPowerCoefficient_succ (m : ℕ) :
    halfPowerCoefficient (m+1)*((m : ℝ)+1/2) = halfPowerCoefficient m := by
  have hz : (m : ℝ)+1/2 ≠ 0 := by positivity
  have he : ((m+1 : ℕ) : ℝ)+1/2 = ((m : ℝ)+1/2)+1 := by
    push_cast
    ring
  rw [halfPowerCoefficient, he, Real.Gamma_add_one hz, halfPowerCoefficient]
  field_simp

theorem halfPowerCoefficient_zero : halfPowerCoefficient 0 = 1 := by
  simp only [halfPowerCoefficient, Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]
  exact div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'

theorem halfPowerCoefficient_one : halfPowerCoefficient 1 = 2 := by
  have h := halfPowerCoefficient_succ 0
  rw [halfPowerCoefficient_zero] at h
  norm_num at h
  linarith

theorem halfPowerPrimitive_hasDerivAt (m : ℕ) (A : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (halfPowerPrimitive (m+1) A) (halfPowerPrimitive m A x) x := by
  have he : ((m+1 : ℕ) : ℝ)-1/2 = (m : ℝ)+1/2 := by
    push_cast
    ring
  have hsub : ((m : ℝ)+1/2)-1 = (m : ℝ)-1/2 := by ring
  have hd := (Real.hasDerivAt_rpow_const (p := (m : ℝ)+1/2)
    (Or.inl hx.ne')).ofReal_comp.const_mul ((halfPowerCoefficient (m+1) : ℂ)*A)
  convert! hd using 1
  · funext y
    simp only [halfPowerPrimitive, he]
  · simp only [halfPowerPrimitive, hsub, Complex.ofReal_mul]
    have hc : (halfPowerCoefficient (m+1) : ℂ)*((m : ℝ)+1/2 : ℝ) =
        (halfPowerCoefficient m : ℂ) := by
      exact_mod_cast halfPowerCoefficient_succ m
    linear_combination -(A*(x^((m : ℝ)-1/2) : ℝ))*hc

theorem iteratedDeriv_halfPowerPrimitive (m j : ℕ) (hj : j ≤ m)
    (A : ℂ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j (halfPowerPrimitive m A) x = halfPowerPrimitive (m-j) A x := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
      cases m with
      | zero => omega
      | succ m =>
          rw [iteratedDeriv_succ']
          have heq : deriv (halfPowerPrimitive (m+1) A) =ᶠ[𝓝 x]
              halfPowerPrimitive m A := by
            filter_upwards [eventually_gt_nhds hx] with y hy
            exact (halfPowerPrimitive_hasDerivAt m A hy).deriv
          rw [heq.iteratedDeriv_eq j, ih m (by omega)]
          simp only [Nat.succ_sub_succ_eq_sub]

/-- The k-th derivative of sqrt(pi)*A*x^(k-1/2)/Gamma(k+1/2)
is exactly A/sqrt(x), with no asymptotic remainder. -/
theorem halfPowerPrimitive_top_derivative (m : ℕ) (A : ℂ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv m (halfPowerPrimitive m A) x = A/(Real.sqrt x : ℂ) := by
  rw [iteratedDeriv_halfPowerPrimitive m m le_rfl A hx]
  simp only [Nat.sub_self, halfPowerPrimitive, halfPowerCoefficient_zero,
    Complex.ofReal_one, one_mul, Nat.cast_zero, zero_sub]
  rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, Complex.ofReal_inv]
  rfl

/-- The last continuous model derivative is exactly 2*A*sqrt(x). -/
theorem halfPowerPrimitive_last_continuous {m : ℕ} (hm : 0 < m)
    (A : ℂ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (m-1) (halfPowerPrimitive m A) x = 2*A*(Real.sqrt x : ℂ) := by
  rw [iteratedDeriv_halfPowerPrimitive m (m-1) (by omega) A hx,
    show m-(m-1)=1 by omega, halfPowerPrimitive, halfPowerCoefficient_one]
  norm_num only [Nat.cast_one, show (1 : ℝ)-1/2=1/2 by norm_num,
    Complex.ofReal_ofNat, ← Real.sqrt_eq_rpow]

end
end LinIsing.UISDC.RealRadialCalculus

/- PrimitiveBoundaryTrace -/
namespace LinIsing.UISDC.RealRadialCalculus
noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

theorem integrable_derivative_boundary_trace {F G : ℝ → ℂ} {a : ℝ}
    (ha : 0 < a)
    (hder : ∀ x ∈ Ioc 0 a, HasDerivAt F (G x) x)
    (hcont : ContinuousOn G (Ioc 0 a))
    (hGi : IntervalIntegrable G volume 0 a) :
    ∃ b : ℂ, Tendsto F (𝓝[>] 0) (𝓝 b) ∧
      ∀ x ∈ Ioc 0 a, F x-b = ∫ t in (0 : ℝ)..x, G t := by
  let b := F a-∫ t in (0 : ℝ)..a, G t
  have hid (x : ℝ) (hx : x ∈ Ioc 0 a) :
      F x-b = ∫ t in (0 : ℝ)..x, G t := by
    have hsub : Icc x a ⊆ Ioc 0 a := fun y hy => ⟨hx.1.trans_le hy.1,hy.2⟩
    have hGxa : IntervalIntegrable G volume x a :=
      (hcont.mono hsub).intervalIntegrable_of_Icc hx.2
    have hG0x : IntervalIntegrable G volume 0 x := hGi.mono_set (by
      rw [uIcc_of_le hx.1.le, uIcc_of_le ha.le]
      exact Icc_subset_Icc le_rfl hx.2)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hder t (hsub (by simpa only [uIcc_of_le hx.2] using ht))) hGxa
    have hadd := intervalIntegral.integral_add_adjacent_intervals hG0x hGxa
    dsimp [b]
    rw [← hadd, hFTC]
    ring
  have hc := intervalIntegral.continuousOn_primitive_interval' hGi left_mem_uIcc
  rw [uIcc_of_le ha.le] at hc
  have ht := (hc 0 ⟨le_rfl,ha.le⟩).tendsto
  rw [nhdsWithin_Icc_eq_nhdsGE ha] at ht
  have ht0 : Tendsto (fun x : ℝ => ∫ t in (0 : ℝ)..x, G t)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [intervalIntegral.integral_same] using
      ht.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  refine ⟨b, ?_, hid⟩
  have ht' := ht0.const_add b
  simp only [add_zero] at ht'
  apply ht'.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds] with x hx hxa
  have h := hid x ⟨hx,hxa.le⟩
  linear_combination -h

theorem integral_logarithmic_majorant {x C : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    (∫ t in (0 : ℝ)..x, C*(1+|Real.log t|)) =
      C*x*(2+|Real.log x|) := by
  have hlog := (intervalIntegral.intervalIntegrable_log' :
    IntervalIntegrable Real.log volume 0 x)
  have heq : (∫ t in (0 : ℝ)..x, C*(1+|Real.log t|)) =
      ∫ t in (0 : ℝ)..x, C*(1-Real.log t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx] at ht
    dsimp only
    rw [abs_of_nonpos (Real.log_nonpos ht.1 (ht.2.trans hx1))]
    ring
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hlog,
    intervalIntegral.integral_const, integral_log_from_zero,
    abs_of_nonpos (Real.log_nonpos hx hx1)]
  simp only [sub_zero, smul_eq_mul, mul_one]
  ring

/-- A finite complex trace and an explicit log-Lipschitz bound from the
actual derivative inequality on one positive radial interval. -/
theorem logarithmic_derivative_boundary_trace {F G : ℝ → ℂ} {a C : ℝ}
    (ha : 0 < a) (_hC : 0 ≤ C)
    (hder : ∀ x ∈ Ioc 0 a, HasDerivAt F (G x) x)
    (hcont : ContinuousOn G (Ioc 0 a))
    (hbound : ∀ x ∈ Ioc 0 a, ‖G x‖ ≤ C*(1+|Real.log x|)) :
    ∃ b : ℂ, Tendsto F (𝓝[>] 0) (𝓝 b) ∧
      ∀ x ∈ Ioc 0 (min a 1), ‖F x-b‖ ≤ C*x*(2+|Real.log x|) := by
  have hmajor : IntervalIntegrable (fun x : ℝ => C*(1+|Real.log x|)) volume 0 a :=
    ((intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 a).add
      (intervalIntegral.intervalIntegrable_log' : IntervalIntegrable Real.log volume 0 a).abs).const_mul C
  have hGi : IntervalIntegrable G volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
    apply hmajor.1.mono' (hcont.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
    exact hbound x hx
  obtain ⟨b,hb,hEq⟩ := integrable_derivative_boundary_trace ha hder hcont hGi
  refine ⟨b,hb,?_⟩
  intro x hx
  have hxa : x ≤ a := hx.2.trans (min_le_left _ _)
  have hx1 : x ≤ 1 := hx.2.trans (min_le_right _ _)
  rw [hEq x ⟨hx.1,hxa⟩]
  have hi := hmajor.mono_set (by
    rw [uIcc_of_le hx.1.le, uIcc_of_le ha.le]
    exact Icc_subset_Icc le_rfl hxa)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hx.1.le
    (Eventually.of_forall fun t ht => hbound t ⟨ht.1,ht.2.trans hxa⟩) hi
  rw [integral_logarithmic_majorant hx.1.le hx1] at hnorm
  exact hnorm

theorem bounded_derivative_boundary_trace {F G : ℝ → ℂ} {a C : ℝ}
    (ha : 0 < a) (hder : ∀ x ∈ Ioc 0 a, HasDerivAt F (G x) x)
    (hcont : ContinuousOn G (Ioc 0 a))
    (hbound : ∀ x ∈ Ioc 0 a, ‖G x‖ ≤ C) :
    ∃ b : ℂ, Tendsto F (𝓝[>] 0) (𝓝 b) ∧
      ∀ x ∈ Ioc 0 a, ‖F x-b‖ ≤ C*x := by
  have hmajor : IntervalIntegrable (fun _ : ℝ => C) volume 0 a := intervalIntegrable_const
  have hGi : IntervalIntegrable G volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
    apply hmajor.1.mono' (hcont.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
    exact hbound x hx
  obtain ⟨b,hb,hEq⟩ := integrable_derivative_boundary_trace ha hder hcont hGi
  refine ⟨b,hb,?_⟩
  intro x hx
  rw [hEq x hx]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hx.1.le
    (Eventually.of_forall fun t ht => hbound t ⟨ht.1,ht.2.trans hx.2⟩)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => C) volume 0 x)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hnorm

end
end LinIsing.UISDC.RealRadialCalculus

/- BoundaryTaylorPolynomial -/
namespace LinIsing.UISDC.RealRadialCalculus
noncomputable section
open Complex Filter Set
open scoped Topology BigOperators
set_option backward.isDefEq.respectTransparency false

def prependBoundaryJet (c : ℂ) (b : ℕ → ℂ) : ℕ → ℂ
  | 0 => c
  | j+1 => b j

def boundaryJetPolynomial (k : ℕ) (b : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range k, b j*(x : ℂ)^j/(j.factorial : ℂ)

@[simp] theorem boundaryJetPolynomial_zero (b : ℕ → ℂ) (x : ℝ) :
    boundaryJetPolynomial 0 b x=0 := by simp [boundaryJetPolynomial]

theorem boundaryJetPolynomial_continuous (k : ℕ) (b : ℕ → ℂ) :
    Continuous (boundaryJetPolynomial k b) := by
  unfold boundaryJetPolynomial
  fun_prop

theorem boundaryJetPolynomial_at_zero (k : ℕ) (b : ℕ → ℂ) :
    boundaryJetPolynomial (k+1) b 0=b 0 := by
  unfold boundaryJetPolynomial
  rw [Finset.sum_range_succ']
  simp

theorem boundaryJetPolynomial_shift (k : ℕ) (b : ℕ → ℂ) (c : ℂ) (x : ℝ) :
    boundaryJetPolynomial (k+1) (prependBoundaryJet c b) x =
      c+boundaryJetPolynomial (k+1) (prependBoundaryJet 0 b) x := by
  unfold boundaryJetPolynomial
  rw [Finset.sum_range_succ',Finset.sum_range_succ']
  simp only [prependBoundaryJet,pow_zero,Nat.factorial_zero,Nat.cast_one,
    mul_one,div_one,add_zero]
  ring

theorem factorial_monomial_hasDerivAt (j : ℕ) (b : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => b*(t : ℂ)^(j+1)/((j+1).factorial : ℂ))
      (b*(x : ℂ)^j/(j.factorial : ℂ)) x := by
  have hd := (((hasDerivAt_id x).ofReal_comp.pow (j+1)).const_mul b).div_const
    ((j+1).factorial : ℂ)
  convert! hd using 1
  simp only [Nat.add_sub_cancel,id_eq,Nat.factorial_succ,Complex.ofReal_one,mul_one]
  push_cast
  have hj : ((j : ℂ)+1)≠0 := by exact_mod_cast (show j+1≠0 by omega)
  have hf : (j.factorial : ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp

theorem boundaryJetPolynomial_hasDerivAt (k : ℕ) (b : ℕ → ℂ) (x : ℝ) :
    HasDerivAt (boundaryJetPolynomial (k+1) b)
      (boundaryJetPolynomial k (fun j => b (j+1)) x) x := by
  have he : boundaryJetPolynomial (k+1) b =
      fun t : ℝ => (∑ j ∈ Finset.range k,
        b (j+1)*(t : ℂ)^(j+1)/((j+1).factorial : ℂ))+b 0 := by
    funext t
    unfold boundaryJetPolynomial
    rw [Finset.sum_range_succ']
    simp
  rw [he]
  exact (HasDerivAt.fun_sum (fun j _ => factorial_monomial_hasDerivAt j (b (j+1)) x)).add_const (b 0)

end
end LinIsing.UISDC.RealRadialCalculus

/- WeightedPrimitiveTrace -/
namespace LinIsing.UISDC.RealRadialCalculus
noncomputable section
open Complex MeasureTheory Filter Set
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

theorem weighted_power_primitive_trace {F G : ℝ → ℂ} {W : ℝ → ℝ}
    {a C K : ℝ} (ha : 0<a) (hC : 0≤C) (_hK : 0≤K) (m : ℕ)
    (hW : ∀ x∈Ioc 0 a,0≤W x) (hWi : IntervalIntegrable W volume 0 a)
    (hWint : ∀ x∈Ioc 0 a, (∫ t in (0 : ℝ)..x,W t)≤K*x*W x)
    (hder : ∀ x∈Ioc 0 a,HasDerivAt F (G x) x)
    (hcont : ContinuousOn G (Ioc 0 a))
    (hbound : ∀ x∈Ioc 0 a,‖G x‖≤C*x^m*W x) :
    ∃ b : ℂ,Tendsto F (𝓝[>] 0) (𝓝 b) ∧
      ∀ x∈Ioc 0 a,‖F x-b‖≤(C*K)*x^(m+1)*W x := by
  have hmajor : IntervalIntegrable (fun x : ℝ => (C*a^m)*W x) volume 0 a :=
    hWi.const_mul _
  have hGi : IntervalIntegrable G volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
    apply hmajor.1.mono' (hcont.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
    exact (hbound x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2 m) hC) (hW x hx))
  obtain ⟨b,hb,hEq⟩ := integrable_derivative_boundary_trace ha hder hcont hGi
  refine ⟨b,hb,?_⟩
  intro x hx
  have hWx : IntervalIntegrable W volume 0 x := hWi.mono_set (by
    rw [uIcc_of_le hx.1.le,uIcc_of_le ha.le]
    exact Icc_subset_Icc le_rfl hx.2)
  rw [hEq x hx]
  have hi : IntervalIntegrable (fun t : ℝ => (C*x^m)*W t) volume 0 x := hWx.const_mul _
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hx.1.le
    (Eventually.of_forall fun t ht => (hbound t ⟨ht.1,ht.2.trans hx.2⟩).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 m) hC)
        (hW t ⟨ht.1,ht.2.trans hx.2⟩))) hi
  rw [intervalIntegral.integral_const_mul] at hnorm
  calc
    _ ≤ C*x^m*(∫ t in (0 : ℝ)..x,W t) := hnorm
    _ ≤ C*x^m*(K*x*W x) := mul_le_mul_of_nonneg_left (hWint x hx) (mul_nonneg hC (pow_nonneg hx.1.le m))
    _ = _ := by rw [pow_succ];ring

end
end LinIsing.UISDC.RealRadialCalculus

/- WeightedTaylorChain -/
namespace LinIsing.UISDC.RealRadialCalculus
noncomputable section
open Complex MeasureTheory Filter Set
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

theorem jet_chain_weighted_taylor (k : ℕ) (F : ℕ → ℝ → ℂ) {W : ℝ → ℝ}
    {a C K : ℝ} (ha : 0<a) (hC : 0≤C) (hK : 0≤K)
    (hW : ∀ x∈Ioc 0 a,0≤W x) (hWi : IntervalIntegrable W volume 0 a)
    (hWint : ∀ x∈Ioc 0 a,(∫ t in (0 : ℝ)..x,W t)≤K*x*W x)
    (hder : ∀ j : ℕ,j<k → ∀ x∈Ioc 0 a,HasDerivAt (F j) (F (j+1) x) x)
    (hcont : ∀ j : ℕ,j≤k → ContinuousOn (F j) (Ioc 0 a))
    (hbound : ∀ x∈Ioc 0 a,‖F k x‖≤C*W x) :
    ∃ b : ℕ → ℂ,∃ D : ℝ,0≤D ∧
      (∀ j : ℕ,j<k → Tendsto (F j) (𝓝[>] 0) (𝓝 (b j))) ∧
      ∀ x∈Ioc 0 a,‖F 0 x-boundaryJetPolynomial k b x‖≤D*x^k*W x := by
  induction k generalizing F C with
  | zero =>
    refine ⟨fun _ => 0,C,hC,fun j hj => by omega,?_⟩
    intro x hx
    simpa only [boundaryJetPolynomial_zero,sub_zero,pow_zero,mul_one] using hbound x hx
  | succ k ih =>
    obtain ⟨b,D,hD,htr,herr⟩ := ih (fun j => F (j+1)) hC
      (fun j hj x hx => hder (j+1) (by omega) x hx)
      (fun j hj => hcont (j+1) (by omega)) hbound
    let bzero : ℕ → ℂ := prependBoundaryJet 0 b
    let P : ℝ → ℂ := boundaryJetPolynomial (k+1) bzero
    let H : ℝ → ℂ := fun x => F 0 x-P x
    let G : ℝ → ℂ := fun x => F 1 x-boundaryJetPolynomial k b x
    have hP (x : ℝ) : HasDerivAt P (boundaryJetPolynomial k b x) x := by
      simpa only [P,bzero,prependBoundaryJet] using boundaryJetPolynomial_hasDerivAt k bzero x
    have hHd (x : ℝ) (hx : x∈Ioc 0 a) : HasDerivAt H (G x) x :=
      (hder 0 (by omega) x hx).sub (hP x)
    have hGc : ContinuousOn G (Ioc 0 a) :=
      (hcont 1 (by omega)).sub (boundaryJetPolynomial_continuous k b).continuousOn
    obtain ⟨c,hc,hcB⟩ := weighted_power_primitive_trace ha hD hK k hW hWi hWint hHd hGc herr
    let bout : ℕ → ℂ := prependBoundaryJet c b
    refine ⟨bout,D*K,mul_nonneg hD hK,?_,?_⟩
    · intro j hj
      cases j with
      | zero =>
        have hP0 : P 0=0 := by simp only [P,boundaryJetPolynomial_at_zero,bzero,prependBoundaryJet]
        have hPt : Tendsto P (𝓝[>] 0) (𝓝 0) := by
          rw [← hP0]
          exact (boundaryJetPolynomial_continuous (k+1) bzero).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hh := hc.add hPt
        simpa only [H,sub_add_cancel,add_zero,bout,prependBoundaryJet] using hh
      | succ j =>
        simpa only [bout,prependBoundaryJet] using htr j (by omega)
    · intro x hx
      have he : F 0 x-boundaryJetPolynomial (k+1) bout x=H x-c := by
        rw [show bout=(prependBoundaryJet c b) from rfl,boundaryJetPolynomial_shift]
        dsimp only [H,P,bzero]
        ring
      rw [he]
      exact hcB x hx

end
end LinIsing.UISDC.RealRadialCalculus

/- RealModelRegularity -/
namespace LinIsing.UISDC.RealRadialCalculus
noncomputable section
open Complex Filter Set
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false

theorem real_iteratedDeriv_contDiffAt {f : ℝ → ℂ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (j : ℕ) : ContDiffAt ℝ ∞ (iteratedDeriv j f) x := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin (by simp)

theorem real_iteratedDeriv_hasDerivAt {f : ℝ → ℂ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (j : ℕ) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f x) x := by
  simpa only [iteratedDeriv_succ] using
    ((real_iteratedDeriv_contDiffAt hf j).differentiableAt (by simp)).hasDerivAt

theorem logarithmicMonomial_contDiffAt (m : ℕ) (A : ℂ) {x : ℝ} (hx : 0<x) :
    ContDiffAt ℝ ∞ (logarithmicMonomial m A) x := by
  have hlog : ContDiffAt ℝ ∞ (fun t : ℝ => (Real.log t : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (analyticAt_log hx).contDiffAt
  exact ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.pow m)).div_const
    (m.factorial : ℂ)).mul hlog

theorem halfPowerPrimitive_contDiffAt (m : ℕ) (A : ℂ) {x : ℝ} (hx : 0<x) :
    ContDiffAt ℝ ∞ (halfPowerPrimitive m A) x := by
  have hp : ContDiffAt ℝ ∞ (fun t : ℝ => (t^((m : ℝ)-1/2) : ℝ)) x :=
    Real.contDiffAt_rpow_const_of_ne hx.ne'
  exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x hp)

end
end LinIsing.UISDC.RealRadialCalculus

/- SharpTaylorExpansion -/
namespace LinIsing.UISDC.RealRadialCalculus
noncomputable section
open Complex MeasureTheory Filter Set
open scoped Topology Interval ContDiff
set_option backward.isDefEq.respectTransparency false

theorem real_smooth_jet_chain {F : ℝ → ℂ} {a : ℝ}
    (hF : ∀ x : ℝ,0<x → ContDiffAt ℝ ∞ F x) (k : ℕ) :
    (∀ j : ℕ,j<k → ∀ x∈Ioc 0 a,HasDerivAt (iteratedDeriv j F)
      (iteratedDeriv (j+1) F x) x) ∧
    (∀ j : ℕ,j≤k → ContinuousOn (iteratedDeriv j F) (Ioc 0 a)) := by
  constructor
  · intro j _ x hx
    exact real_iteratedDeriv_hasDerivAt (hF x hx.1) j
  · intro j _ x hx
    exact (real_iteratedDeriv_contDiffAt (hF x hx.1) j).continuousAt.continuousWithinAt

theorem bounded_top_taylor_expansion {F : ℝ → ℂ} (k : ℕ)
    (hF : ∀ x : ℝ,0<x → ContDiffAt ℝ ∞ F x)
    (hTop : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (iteratedDeriv k F) (fun _ => (1 : ℝ))) :
    ∃ b : ℕ → ℂ,
      (∀ j : ℕ,j<k → Tendsto (iteratedDeriv j F) (𝓝[>] 0) (𝓝 (b j))) ∧
      Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
        (fun x => F x-boundaryJetPolynomial k b x) (fun x => x^k) := by
  obtain ⟨C,hC⟩ := Asymptotics.isBigO_iff.mp hTop
  obtain ⟨a,ha,hOn⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hC
  have hchain := real_smooth_jet_chain (a := a) hF k
  obtain ⟨b,D,_hD,htr,herr⟩ := jet_chain_weighted_taylor k
    (fun j => iteratedDeriv j F) ha (show (0 : ℝ)≤|C|+1 by positivity)
    (show (0 : ℝ)≤1 by norm_num)
    (W := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) intervalIntegrable_const
    (by intro x _;simp)
    hchain.1 hchain.2 (by
      intro x hx
      have hh := hOn hx
      change ‖iteratedDeriv k F x‖≤C*‖(1 : ℝ)‖ at hh
      simp only [norm_one,mul_one] at hh
      simpa only [mul_one] using hh.trans (show C≤|C|+1 by linarith [le_abs_self C]))
  refine ⟨b,htr,Asymptotics.isBigO_iff.mpr ⟨D,?_⟩⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds] with x hx hxa
  change 0<x at hx
  have hh := herr x ⟨hx,hxa.le⟩
  simpa only [iteratedDeriv_zero,mul_one,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx.le k)] using hh

theorem logarithmic_top_taylor_expansion {F : ℝ → ℂ} (k : ℕ)
    (hF : ∀ x : ℝ,0<x → ContDiffAt ℝ ∞ F x)
    (hTop : Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (iteratedDeriv k F) (fun x => 1+|Real.log x|)) :
    ∃ b : ℕ → ℂ,
      (∀ j : ℕ,j<k → Tendsto (iteratedDeriv j F) (𝓝[>] 0) (𝓝 (b j))) ∧
      Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
        (fun x => F x-boundaryJetPolynomial k b x) (fun x => x^k*(1+|Real.log x|)) := by
  obtain ⟨C,hC⟩ := Asymptotics.isBigO_iff.mp hTop
  obtain ⟨a,ha,hOn⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hC
  let e := min a 1
  have he : 0<e := lt_min ha zero_lt_one
  have hchain := real_smooth_jet_chain (a := e) hF k
  have hWi : IntervalIntegrable (fun x : ℝ => 1+|Real.log x|) volume 0 e :=
    intervalIntegrable_const.add intervalIntegral.intervalIntegrable_log'.abs
  have hWint (x : ℝ) (hx : x∈Ioc 0 e) :
      (∫ t in (0 : ℝ)..x,1+|Real.log t|)≤2*x*(1+|Real.log x|) := by
    have hx1 : x≤1 := hx.2.trans (min_le_right _ _)
    have hi := integral_logarithmic_majorant (C := 1) hx.1.le hx1
    simp only [one_mul] at hi
    rw [hi]
    nlinarith [mul_nonneg hx.1.le (abs_nonneg (Real.log x))]
  obtain ⟨b,D,_hD,htr,herr⟩ := jet_chain_weighted_taylor k
    (fun j => iteratedDeriv j F) he (show (0 : ℝ)≤|C|+1 by positivity)
    (show (0 : ℝ)≤2 by norm_num) (fun _ _ => by positivity) hWi hWint
    hchain.1 hchain.2 (by
      intro x hx
      have hh := hOn ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
      change ‖iteratedDeriv k F x‖≤C*‖1+|Real.log x|‖ at hh
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : (0 : ℝ)≤1+|Real.log x|)] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)))
  refine ⟨b,htr,Asymptotics.isBigO_iff.mpr ⟨D,?_⟩⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds] with x hx hxe
  change 0<x at hx
  have hh := herr x ⟨hx,hxe.le⟩
  simpa only [iteratedDeriv_zero,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (pow_nonneg hx.le k) (by positivity : (0 : ℝ)≤1+|Real.log x|)),mul_assoc] using hh

/-- Full LT expansion with its literal sqrt(pi)/Gamma(k+1/2) monomial
and an O(x^k) remainder, including all integration constants. -/
theorem half_sharp_taylor_expansion {F : ℝ → ℂ} (k : ℕ) {A : ℂ}
    (hF : ∀ x : ℝ,0<x → ContDiffAt ℝ ∞ F x)
    (hTop : Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun x => iteratedDeriv k F x-A/(Real.sqrt x : ℂ)) (fun _ => (1 : ℝ))) :
    ∃ b : ℕ → ℂ,
      (∀ j : ℕ,j<k → Tendsto
        (fun x => iteratedDeriv j F x-iteratedDeriv j (halfPowerPrimitive k A) x)
        (𝓝[>] 0) (𝓝 (b j))) ∧
      Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
        (fun x => F x-boundaryJetPolynomial k b x-halfPowerPrimitive k A x)
        (fun x => x^k) := by
  let H : ℝ → ℂ := fun x => F x-halfPowerPrimitive k A x
  have hHs (x : ℝ) (hx : 0<x) : ContDiffAt ℝ ∞ H x :=
    (hF x hx).sub (halfPowerPrimitive_contDiffAt k A hx)
  have hjet (j : ℕ) : iteratedDeriv j H =ᶠ[𝓝[>] 0]
      fun x => iteratedDeriv j F x-iteratedDeriv j (halfPowerPrimitive k A) x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact iteratedDeriv_fun_sub ((hF x hx).of_le (by simp))
      ((halfPowerPrimitive_contDiffAt k A hx).of_le (by simp))
  have hTopH : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (iteratedDeriv k H) (fun _ => (1 : ℝ)) := by
    apply hTop.congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [hjet k,self_mem_nhdsWithin] with x hx hx0
    rw [hx,halfPowerPrimitive_top_derivative k A hx0]
  obtain ⟨b,htr,herr⟩ := bounded_top_taylor_expansion k hHs hTopH
  refine ⟨b,fun j hj => (htr j hj).congr' (hjet j),?_⟩
  apply herr.congr' (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun _ => rfl)
  dsimp only [H]
  ring

/-- Full HT expansion and its exact harmonic-number finite part. -/
theorem log_sharp_taylor_expansion {F : ℝ → ℂ} {k : ℕ} (hk : 1≤k) {A : ℂ}
    (hF : ∀ x : ℝ,0<x → ContDiffAt ℝ ∞ F x)
    (hTop : Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun x => iteratedDeriv k F x-A/(x : ℂ)) (fun x => 1+|Real.log x|)) :
    ∃ b : ℕ → ℂ,
      (∀ j : ℕ,j<k → Tendsto
        (fun x => iteratedDeriv j F x-iteratedDeriv j (logarithmicMonomial (k-1) A) x)
        (𝓝[>] 0) (𝓝 (b j))) ∧
      Tendsto (fun x => iteratedDeriv (k-1) F x-A*((Real.log x : ℂ)+(harmonic (k-1) : ℂ)))
        (𝓝[>] 0) (𝓝 (b (k-1))) ∧
      Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
        (fun x => F x-boundaryJetPolynomial k b x-logarithmicMonomial (k-1) A x)
        (fun x => x^k*(1+|Real.log x|)) := by
  let H : ℝ → ℂ := fun x => F x-logarithmicMonomial (k-1) A x
  have hHs (x : ℝ) (hx : 0<x) : ContDiffAt ℝ ∞ H x :=
    (hF x hx).sub (logarithmicMonomial_contDiffAt (k-1) A hx)
  have hjet (j : ℕ) : iteratedDeriv j H =ᶠ[𝓝[>] 0]
      fun x => iteratedDeriv j F x-iteratedDeriv j (logarithmicMonomial (k-1) A) x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact iteratedDeriv_fun_sub ((hF x hx).of_le (by simp))
      ((logarithmicMonomial_contDiffAt (k-1) A hx).of_le (by simp))
  have hTopH : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (iteratedDeriv k H)
      (fun x => 1+|Real.log x|) := by
    apply hTop.congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [hjet k,self_mem_nhdsWithin] with x hx hx0
    have hm := logarithmicMonomial_pole_derivative (k-1) A hx0.ne'
    rw [Nat.sub_add_cancel hk] at hm
    rw [hx,hm]
  obtain ⟨b,htr,herr⟩ := logarithmic_top_taylor_expansion k hHs hTopH
  refine ⟨b,fun j hj => (htr j hj).congr' (hjet j),?_,?_⟩
  · apply ((htr (k-1) (by omega)).congr' (hjet (k-1))).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [logarithmicMonomial_critical_derivative (k-1) A hx.ne']
  · apply herr.congr' (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun _ => rfl)
    dsimp only [H]
    ring

end
end LinIsing.UISDC.RealRadialCalculus


/-! UISDC 1956–1989. Integrating the radial derivative supplies
increments between any two radii. All logarithms, power-law losses and
boundary constants retain the original one-sided orientation. -/
namespace LinIsing.UISDC.Radial
noncomputable section
open Set Filter Complex MeasureTheory Asymptotics RealRadialCalculus
open scoped Topology Interval BigOperators ContDiff
set_option maxHeartbeats 1200000

theorem manuscript_harmonic (m : ℕ) : ((_root_.harmonic m:ℚ):ℝ)=harmonic m := by
  simp [harmonic,_root_.harmonic,one_div]

theorem manuscript_polynomial (k : ℕ) (b : ℕ → ℂ) (x : ℝ) :
    boundaryJetPolynomial k b x=taylorPart b k x := by
  unfold boundaryJetPolynomial taylorPart
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem positive_power_tends_zero {a : ℝ} (ha : 0<a) :
    Tendsto (fun x : ℝ => (x^a:ℝ)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.zero_rpow ha.ne'] using
    ((Real.continuous_rpow_const ha.le).tendsto 0).mono_left nhdsWithin_le_nhds

theorem local_real_bigO_bound {F : ℝ→ℂ} {W : ℝ→ℝ}
    (H : radialRemainder F W) :
    ∃ C>0,∃ a>0,∀ x∈Ioc 0 a,‖F x‖≤C*|W x| := by
  obtain ⟨C,hC⟩:=isBigO_iff.mp H
  obtain ⟨a,ha,h⟩:=mem_nhdsGT_iff_exists_Ioc_subset.mp hC
  refine ⟨|C|+1,by positivity,a,ha,fun x hx => ?_⟩
  exact (h hx).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (abs_nonneg (W x)))

theorem two_point_integral_bound {f g : ℝ→ℂ} {W P : ℝ→ℝ} {r s C : ℝ} (hrs : r≤s)
    (hf : ∀ x∈Icc r s, HasDerivAt f (g x) x)
    (hP : ∀ x∈Icc r s,HasDerivAt P (W x) x)
    (hg : ContinuousOn g (Icc r s)) (hW : ContinuousOn W (Icc r s))
    (hb : ∀ x∈Icc r s,‖g x‖≤C*W x) : ‖f s-f r‖≤C*(P s-P r) := by
  have hgi:=hg.intervalIntegrable_of_Icc (μ:=volume) hrs
  have hWi:=hW.intervalIntegrable_of_Icc (μ:=volume) hrs
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hf x (by simpa [uIcc_of_le hrs] using hx)) hgi,
    ←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hP x (by simpa [uIcc_of_le hrs] using hx)) hWi,
    ←intervalIntegral.integral_const_mul]
  exact intervalIntegral.norm_integral_le_of_norm_le hrs
    (Eventually.of_forall (fun x hx => hb x ⟨hx.1.le,hx.2⟩)) (hWi.const_mul _)

theorem sqrt_two_point_modulus {f g : ℝ → ℂ} {A : ℂ}
    (hf : ∀ x : ℝ,0<x → HasDerivAt f (g x) x) (hg : ContinuousOn g (Ioi 0))
    (H : radialRemainder (fun x => g x-A/(Real.sqrt x:ℂ)) (fun _ => 1)) : modulus f Real.sqrt := by
  obtain ⟨C,hC,a,ha,h⟩:=local_real_bigO_bound H
  let M:=‖A‖+C
  refine ⟨2*M,by dsimp [M];positivity,min a 1,lt_min ha zero_lt_one,?_⟩
  intro r s hr hrs hs
  have sub (x : ℝ) (hx : x∈Icc r s) : x∈Ioc 0 a := ⟨hr.trans_le hx.1,hx.2.trans (hs.le.trans (min_le_left _ _))⟩
  have hder (x : ℝ) (hx : 0<x) : HasDerivAt (fun y => 2*Real.sqrt y) ((Real.sqrt x)⁻¹) x := by
    convert (Real.hasDerivAt_sqrt hx.ne').const_mul 2 using 1
    field_simp [(Real.sqrt_pos.mpr hx).ne']
  have hbound (x : ℝ) (hx : x∈Icc r s) : ‖g x‖≤M*(Real.sqrt x)⁻¹ := by
    have x0:=(sub x hx).1
    have hsqrt:=Real.sqrt_pos.mpr x0
    have hx1 : x≤1 := hx.2.trans (hs.le.trans (min_le_right _ _))
    have hsi : 1≤(Real.sqrt x)⁻¹ := (one_le_inv₀ hsqrt).mpr ((Real.sqrt_le_sqrt hx1).trans_eq Real.sqrt_one)
    have hadd:=norm_sub_norm_le (g x) (A/(Real.sqrt x:ℂ))
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hsqrt.le,div_eq_mul_inv] at hadd
    have hb:=h x (sub x hx)
    simp only [abs_one,mul_one] at hb
    dsimp [M]
    nlinarith only [hadd,hb,mul_le_mul_of_nonneg_left hsi hC.le]
  have hstep:=two_point_integral_bound (C:=M) hrs.le (fun x hx => hf x (sub x hx).1)
    (fun x hx => hder x (sub x hx).1) (hg.mono (fun x hx => (sub x hx).1))
    (fun x hx => Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr (sub x hx).1).ne' |>.continuousWithinAt) hbound
  have hs0 := Real.sqrt_nonneg (s-r)
  have hsr : Real.sqrt s≤Real.sqrt r+Real.sqrt (s-r) := by
    apply (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) hs0)).mpr
    nlinarith [Real.sq_sqrt hr.le,Real.sq_sqrt (sub_nonneg.mpr hrs.le),mul_nonneg (Real.sqrt_nonneg r) hs0]
  have hM : 0≤M := add_nonneg (norm_nonneg A) hC.le
  nlinarith only [hstep,mul_le_mul_of_nonneg_left hsr hM]

theorem log_primitive_derivative {x : ℝ} (hx : 0<x) :
    HasDerivAt (fun t : ℝ => t*(2-Real.log t)) (1-Real.log x) x := by
  convert (hasDerivAt_id x).mul ((hasDerivAt_const x (2:ℝ)).sub (Real.hasDerivAt_log hx.ne')) using 1
  · rfl
  · dsimp
    field_simp [hx.ne']
    ring

theorem log_primitive_increment {r s : ℝ} (hr : 0<r) (hrs : r<s) (hs : s≤1) :
    s*(2-Real.log s)-r*(2-Real.log r)≤2*(s-r)*Real.log (Real.exp 1/(s-r)) := by
  let h:=s-r
  have hh : 0<h := sub_pos.mpr hrs
  have hhs : h≤s := by dsimp [h];linarith
  have hlo : Real.log h≤Real.log s := Real.log_le_log hh hhs
  have hlr : Real.log r≤Real.log s := Real.log_le_log hr hrs.le
  have hl0 : Real.log h≤0 := Real.log_nonpos hh.le (hhs.trans hs)
  rw [Real.log_div (Real.exp_pos _).ne' hh.ne',Real.log_exp]
  change s*(2-Real.log s)-r*(2-Real.log r)≤2*h*(1-Real.log h)
  have he : s=r+h := by dsimp [h];ring
  nlinarith only [mul_le_mul_of_nonneg_left hlr hr.le,mul_le_mul_of_nonneg_left hlo hh.le,
    mul_nonpos_of_nonneg_of_nonpos hh.le hl0,congrArg (·*Real.log s) he,he]

theorem log_two_point_modulus {f g : ℝ → ℂ} (hf : ∀ x : ℝ,0<x → HasDerivAt f (g x) x)
    (hg : ContinuousOn g (Ioi 0)) (H : radialRemainder g (fun x => 1+|Real.log x|)) :
    modulus f (fun h => h*Real.log (Real.exp 1/h)) := by
  obtain ⟨C,hC,a,ha,h⟩:=local_real_bigO_bound H
  refine ⟨2*C,by positivity,min a 1,lt_min ha zero_lt_one,?_⟩
  intro r s hr hrs hs
  have sub (x : ℝ) (hx : x∈Icc r s) : x∈Ioc 0 a := ⟨hr.trans_le hx.1,hx.2.trans (hs.le.trans (min_le_left _ _))⟩
  have hs1 : s≤1 := hs.le.trans (min_le_right _ _)
  have hbound (x : ℝ) (hx : x∈Icc r s) : ‖g x‖≤C*(1-Real.log x) := by
    have hb:=h x (sub x hx)
    change ‖g x‖≤C*abs (1+abs (Real.log x)) at hb
    rw [abs_of_nonneg (by positivity : 0≤1+|Real.log x|)] at hb
    simpa only [abs_of_nonpos (Real.log_nonpos (sub x hx).1.le (hx.2.trans hs1)),sub_eq_add_neg] using hb
  have hstep:=two_point_integral_bound (C:=C) hrs.le (fun x hx => hf x (sub x hx).1)
    (fun x hx => log_primitive_derivative (sub x hx).1) (hg.mono (fun x hx => (sub x hx).1))
    (fun x hx => (continuousAt_const.sub (Real.continuousAt_log (sub x hx).1.ne')).continuousWithinAt) hbound
  exact hstep.trans ((mul_le_mul_of_nonneg_left (log_primitive_increment hr hrs hs1) hC.le).trans_eq (by ring))

theorem log_modulus_all_lower {f : ℝ → ℂ}
    (h : modulus f (fun h => h*Real.log (Real.exp 1/h))) {α : ℝ} (hα : α<1) :
    modulus f (fun h => h^α) := by
  obtain ⟨C,hC,δ,hδ,hb⟩:=h
  have hl:=isLittleO_log_rpow_nhdsGT_zero (by linarith : α-1<0)
  obtain ⟨a,ha,hlog⟩:=mem_nhdsGT_iff_exists_Ioc_subset.mp (hl.bound (by norm_num : (0:ℝ)<1))
  refine ⟨2*C,by positivity,min 1 (min a δ),lt_min zero_lt_one (lt_min ha hδ),?_⟩
  intro r s hr hrs hs
  let t:=s-r
  have ht : 0<t := sub_pos.mpr hrs
  have hs' := hs.trans_le (min_le_right _ _)
  have ht' : t<s := by dsimp [t];linarith
  have ht1 : t≤1 := ht'.le.trans (hs.le.trans (min_le_left _ _))
  have hta : t≤a := ht'.le.trans (hs'.le.trans (min_le_left _ _))
  have H:=hb r s hr hrs (hs'.trans_le (min_le_right _ _))
  have hrpow:=Real.rpow_pos_of_pos ht (α-1)
  have hL:=hlog (show t∈Ioc 0 a from ⟨ht,hta⟩)
  change ‖Real.log t‖≤1*‖t^(α-1)‖ at hL
  simp only [Real.norm_eq_abs,abs_of_pos hrpow,one_mul] at hL
  have hone : 1≤t^(α-1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by linarith)
  have hp : t*t^(α-1)=t^α := calc
    _ = t^((1:ℝ)+(α-1)) := by rw [Real.rpow_add ht,Real.rpow_one]
    _ = _ := by congr 1;ring
  change ‖f s-f r‖≤C*(t*Real.log (Real.exp 1/t)) at H
  rw [Real.log_div (Real.exp_pos _).ne' ht.ne',Real.log_exp] at H
  have hsum : 1-Real.log t≤2*t^(α-1) := by linarith [le_abs_self (-Real.log t),abs_neg (Real.log t)]
  refine H.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum ht.le) hC.le).trans_eq ?_)
  change C*(t*(2*t^(α-1)))=2*C*t^α
  rw [←hp]
  ring

end
end LinIsing.UISDC.Radial

/-! UISDC 1956–1989. Exact traces after the leading monomial subtraction,
the last regular derivative's one-sided increment, and the sharp failure
of every stronger endpoint bound. -/
namespace LinIsing.UISDC.Radial
noncomputable section
open Set Filter Complex MeasureTheory Asymptotics RealRadialCalculus IsingManuscript.UISDC
open scoped Topology ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem normalized_radial_bound {F : ℝ→ℂ} {W : ℝ→ℝ} (h : radialRemainder F W) (G : ℝ→ℝ) :
    radialRemainder (fun t => F t/(G t:ℂ)) (fun t => W t/G t) := by
  obtain ⟨C,hC⟩:=isBigO_iff.mp h
  apply IsBigO.of_bound C
  filter_upwards [hC] with t ht
  simp only [norm_div,Complex.norm_real]
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right ht (norm_nonneg _)

theorem larger_modulus_excluded {F : ℝ→ℂ} {A : ℂ} (hA : A≠0) {G W B : ℝ→ℝ}
    (hG : ∀ᶠ t in 𝓝[>] (0:ℝ),G t≠0)
    (hB : Tendsto (fun t => B t/G t) (𝓝[>] 0) (𝓝 0))
    (hW : Tendsto (fun t => W t/G t) (𝓝[>] 0) (𝓝 0))
    (hrem : radialRemainder (fun t => F t-A*(G t:ℂ)) B) : ¬radialRemainder F W := by
  intro H
  have h₁:=(normalized_radial_bound H G).trans_tendsto hW
  have h₂:=(normalized_radial_bound hrem G).trans_tendsto hB
  have hc : Tendsto (fun _ : ℝ => A) (𝓝[>] 0) (𝓝 0) := by
    have hsub:=h₁.sub h₂
    simp only [sub_zero] at hsub
    apply hsub.congr'
    filter_upwards [hG] with t ht
    field_simp [Complex.ofReal_ne_zero.mpr ht]
    ring
  exact hA (tendsto_nhds_unique (tendsto_const_nhds (x:=A)) hc)

theorem bounded_trace_increment {F G : ℝ→ℂ} {b : ℂ} (hb : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 b))
    (hder : ∀ t,0<t → HasDerivAt F (G t) t) (hcont : ContinuousOn G (Ioi 0))
    (hbound : radialRemainder G (fun _ => 1)) : radialRemainder (fun t => F t-b) id := by
  obtain ⟨C,_,a,ha,hh⟩:=local_real_bigO_bound hbound
  obtain ⟨c,hc,h⟩:=bounded_derivative_boundary_trace ha (fun t ht => hder t ht.1)
    (hcont.mono (fun _ h => h.1)) (fun t ht => by simpa using hh t ht)
  rw [tendsto_nhds_unique hc hb] at h
  apply IsBigO.of_bound C
  filter_upwards [Ioc_mem_nhdsGT ha] with t ht
  simpa [Real.norm_eq_abs,abs_of_pos ht.1] using h t ht

theorem half_jet_limit {k j : ℕ} (hj : j<k) (A : ℂ) :
    Tendsto (iteratedDeriv j (halfPowerPrimitive k A)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hj' : (1:ℝ)≤(k-j:ℕ) := by exact_mod_cast (by omega : 1≤k-j)
  have h:=Complex.continuous_ofReal.continuousAt.tendsto.comp
    (positive_power_tends_zero (by linarith : 0<((k-j:ℕ):ℝ)-1/2))
  have h':=h.const_mul ((halfPowerCoefficient (k-j):ℂ)*A)
  simp only [Complex.ofReal_zero,mul_zero] at h'
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (iteratedDeriv_halfPowerPrimitive k j hj.le A hx).symm

theorem sqrt_quotient_limits {α : ℝ} (hα : 1/2<α) :
    Tendsto (fun x : ℝ => x/Real.sqrt x) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun x : ℝ => x^α/Real.sqrt x) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · have h := Real.continuous_sqrt.continuousAt.tendsto (x:=(0:ℝ))
    simp only [Real.sqrt_zero] at h
    apply (h.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    apply (eq_div_iff (Real.sqrt_pos.mpr hx).ne').mpr
    simpa only [←sq] using Real.sq_sqrt hx.le
  · apply (positive_power_tends_zero (sub_pos.mpr hα)).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.sqrt_eq_rpow,Real.rpow_sub hx]

theorem manuscript_low_from_top (D : PrimeFamily) (hk : 0<radialDerivativeOrder (particle D))
    (hA : physicalAmplitude D≠0) (hF : ∀ x : ℝ,0<x → ContDiffAt ℝ ∞ (g D) x)
    (hTop : radialRemainder (fun x => iteratedDeriv (radialDerivativeOrder (particle D)) (g D) x-
      physicalAmplitude D/(Real.sqrt x:ℂ)) (fun _ => 1)) : lowExpansion D := by
  let k:=radialDerivativeOrder (particle D)
  let A:=physicalAmplitude D
  let f:=g D
  let P:=halfPowerPrimitive k A
  let F:=fun x => iteratedDeriv (k-1) f x-iteratedDeriv (k-1) P x
  let G:=fun x => iteratedDeriv k f x-iteratedDeriv k P x
  have hei : k-1+1=k := by omega
  obtain ⟨b,htr,herr⟩:=half_sharp_taylor_expansion k hF hTop
  have hcont (j : ℕ) : ContinuousOn (iteratedDeriv j f) (Ioi 0) :=
    fun x hx => (real_iteratedDeriv_contDiffAt (hF x hx) j).continuousAt.continuousWithinAt
  have hreg (x : ℝ) (hx : 0<x) := halfPowerPrimitive_contDiffAt k A hx
  have hG : radialRemainder G (fun _ => 1) := hTop.congr'
    (by filter_upwards [self_mem_nhdsWithin] with x hx;dsimp only [G,P];rw [halfPowerPrimitive_top_derivative _ _ hx])
    (Eventually.of_forall fun _ => rfl)
  have hlast:=bounded_trace_increment (htr (k-1) (by omega))
    (fun x hx => by
      simpa only [hei,Pi.sub_apply,f,A] using ((real_iteratedDeriv_hasDerivAt (hF x hx) (k-1)).fun_sub
        (real_iteratedDeriv_hasDerivAt (hreg x hx) (k-1))))
    ((hcont k).sub (fun x hx => (real_iteratedDeriv_contDiffAt (hreg x hx) k).continuousAt.continuousWithinAt)) hG
  have hinc : radialRemainder (fun x => iteratedDeriv (k-1) f x-b (k-1)-2*A*(Real.sqrt x:ℂ)) id := by
    apply hlast.congr' _ (Eventually.of_forall fun _ => rfl)
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [halfPowerPrimitive_last_continuous hk A hx]
    ring
  refine ⟨b,hTop,?_,?_,hinc,?_,?_⟩
  · apply herr.congr' (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun _ => rfl)
    simp only [manuscript_polynomial,halfPowerPrimitive,halfPowerCoefficient,Complex.ofReal_div]
    ring
  · intro j hj
    have hh:=(htr j hj).add (half_jet_limit hj A)
    simpa only [k,A,sub_add_cancel,add_zero] using hh
  · exact sqrt_two_point_modulus (fun x hx => by simpa only [hei] using real_iteratedDeriv_hasDerivAt (hF x hx) (k-1))
      (hcont k) hTop
  · intro α hα
    have hG' : ∀ᶠ x in 𝓝[>] (0:ℝ),Real.sqrt x≠0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx using (Real.sqrt_pos.mpr hx).ne'
    obtain ⟨h₁,h₂⟩:=sqrt_quotient_limits hα
    exact larger_modulus_excluded (mul_ne_zero (by norm_num : (2:ℂ)≠0) hA) hG' h₁ h₂ hinc

theorem log_jet_limit {m j : ℕ} (hj : j<m) (A : ℂ) :
    Tendsto (iteratedDeriv j (logarithmicMonomial m A)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let k:=m-j
  have hk : 0<k := by dsimp [k];omega
  have hp : Tendsto (fun x : ℝ => x^k) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_natCast] using positive_power_tends_zero (by exact_mod_cast hk : (0:ℝ)<k)
  have hl : Tendsto (fun x : ℝ => Real.log x*x^k) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_natCast] using tendsto_log_mul_rpow_nhdsGT_zero (by exact_mod_cast hk : (0:ℝ)<k)
  let c:=((_root_.harmonic m:ℚ):ℝ)-((_root_.harmonic k:ℚ):ℝ)
  have H:=Complex.continuous_ofReal.continuousAt.tendsto.comp (hl.add (hp.const_mul c))
  have H':=H.const_mul (A/(k.factorial:ℂ))
  simp only [mul_zero,add_zero,Complex.ofReal_zero] at H'
  apply H'.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [iteratedDeriv_logarithmicMonomial m j hj.le A hx.ne']
  simp only [Function.comp_apply,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,c,Complex.ofReal_sub,k]
  push_cast
  ring

theorem log_quotient_zero :
    Tendsto (fun t : ℝ => t/(t*Real.log t)) (𝓝[>] 0) (𝓝 0) := by
  have hi:=tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  apply hi.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t≠0 := (show 0<t from ht).ne'
  simp only [Function.comp_apply,div_eq_mul_inv,mul_inv_rev]
  calc _ = (t*t⁻¹)*(Real.log t)⁻¹ := by rw [mul_inv_cancel₀ ht',one_mul]
       _ = _ := by ring

theorem log_jet_majorant {f : ℝ→ℂ} {A b : ℂ} (c : ℝ)
    (ht : Tendsto (fun t => f t-A*((Real.log t:ℂ)+(c:ℂ))) (𝓝[>] (0:ℝ)) (𝓝 b)) :
    radialRemainder f (fun t => 1+|Real.log t|) := by
  obtain ⟨C,hC,a,ha,h⟩:=local_real_bigO_bound (show radialRemainder _ (fun _ => 1) from ht.isBigO_one ℝ)
  let M:=C+‖A‖*(1+|c|)
  apply IsBigO.of_bound M
  filter_upwards [Ioc_mem_nhdsGT ha] with x hx
  have hh:=h x hx
  simp only [abs_one,mul_one] at hh
  have hdecomp:=norm_sub_norm_le (f x) (A*((Real.log x:ℂ)+(c:ℂ)))
  rw [norm_mul] at hdecomp
  have hlog:=norm_add_le ((Real.log x:ℝ):ℂ) (c:ℂ)
  simp only [Complex.norm_real,Real.norm_eq_abs] at hlog
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1+|Real.log x|)]
  dsimp [M]
  nlinarith only [norm_nonneg A,hh,hdecomp,mul_le_mul_of_nonneg_left hlog (norm_nonneg A),
    mul_nonneg hC.le (abs_nonneg (Real.log x)),mul_nonneg (mul_nonneg (norm_nonneg A) (abs_nonneg c)) (abs_nonneg (Real.log x))]

theorem complex_linear_remainder (c : ℂ) : radialRemainder (fun x : ℝ => c*(x:ℂ)) id := by
  apply IsBigO.of_bound ‖c‖
  exact Eventually.of_forall fun x => by simp

theorem manuscript_high_from_top (D : PrimeFamily) (hk : 2≤radialDerivativeOrder (particle D))
    (hA : physicalAmplitude D≠0) (hF : ∀ x : ℝ,0<x → ContDiffAt ℝ ∞ (g D) x)
    (hTop : radialRemainder (fun x => iteratedDeriv (radialDerivativeOrder (particle D)) (g D) x-
      physicalAmplitude D/(x:ℂ)) (fun x => 1+|Real.log x|)) : highExpansion D := by
  let k:=radialDerivativeOrder (particle D)
  let m:=k-1
  let A:=physicalAmplitude D
  let f:=g D
  let P:=logarithmicMonomial m A
  let c:=((_root_.harmonic m:ℚ):ℝ)
  have hm : 0<m := by dsimp [m,k];omega
  have hei : k-2+1=m := by dsimp [m,k];omega
  have hj : k-2=m-1 := by dsimp [m];omega
  obtain ⟨b,htr,hfin,herr⟩:=log_sharp_taylor_expansion (k:=k) (by omega) hF hTop
  have hs (x : ℝ) (hx : 0<x) := logarithmicMonomial_contDiffAt m A hx
  have hcont (j : ℕ) : ContinuousOn (iteratedDeriv j f) (Ioi 0) :=
    fun x hx => (real_iteratedDeriv_contDiffAt (hF x hx) j).continuousAt.continuousWithinAt
  have hlast:=bounded_trace_increment (htr (k-2) (by omega))
    (fun x hx => by
      simpa only [hei,Pi.sub_apply,f,A,m] using ((real_iteratedDeriv_hasDerivAt (hF x hx) (k-2)).fun_sub
        (real_iteratedDeriv_hasDerivAt (hs x hx) (k-2))))
    ((hcont m).sub (fun x hx => (real_iteratedDeriv_contDiffAt (hs x hx) m).continuousAt.continuousWithinAt))
    ((htr m (by dsimp [m,k];omega)).isBigO_one ℝ)
  have hinc : radialRemainder (fun x => iteratedDeriv (k-2) f x-b (k-2)-A*(x:ℂ)*(Real.log x:ℂ)) id := by
    apply (hlast.add (complex_linear_remainder (A*((c:ℂ)-1)))).congr' _ (Eventually.of_forall fun _ => rfl)
    filter_upwards [self_mem_nhdsWithin] with x hx
    change (iteratedDeriv (k-2) f x-iteratedDeriv (k-2) (logarithmicMonomial m A) x-b (k-2))+
      A*((c:ℂ)-1)*(x:ℂ)=_
    rw [hj,logarithmicMonomial_precritical_derivative hm A (show x≠0 from (show 0<x from hx).ne')]
    dsimp only [c]
    push_cast
    ring
  have hmod := log_two_point_modulus
    (fun x hx => by simpa only [hei] using real_iteratedDeriv_hasDerivAt (hF x hx) (k-2))
    (hcont m) (log_jet_majorant c hfin)
  refine ⟨b,hTop,?_,?_,?_,hinc,hmod,fun α _ hα => log_modulus_all_lower hmod hα,?_⟩
  · refine herr.congr' ?_ ?_
    · apply Eventually.of_forall
      intro x
      simp only [manuscript_polynomial,logarithmicMonomial,k]
      ring
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      rw [Real.log_div (Real.exp_pos 1).ne' hx.1.ne',Real.log_exp,
        abs_of_nonpos (Real.log_nonpos hx.1.le hx.2.le)]
      ring
  · intro j hj
    have hh:=(htr j (by omega)).add (log_jet_limit hj A)
    simpa only [k,A,sub_add_cancel,add_zero] using hh
  · have HH : ((harmonic (k-1):ℝ):ℂ)=((_root_.harmonic (k-1):ℚ):ℂ):=by
      rw [←manuscript_harmonic]
      push_cast
      rfl
    simpa only [Complex.ofReal_add,HH,k] using hfin
  · have hg : ∀ᶠ t in 𝓝[>] (0:ℝ),t*Real.log t≠0 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using mul_ne_zero ht.1.ne' (Real.log_neg ht.1 ht.2).ne
    apply larger_modulus_excluded (B:=id) hA hg log_quotient_zero log_quotient_zero
    apply hinc.congr' _ (Eventually.of_forall fun _ => rfl)
    exact Eventually.of_forall fun t => by simp only [Complex.ofReal_mul];ring

end
end LinIsing.UISDC.Radial

