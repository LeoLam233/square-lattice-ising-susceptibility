import IsingCommon.UISDCLocalEvenCorrection
import IsingCommon.UISDCLocalMidpointIncrement

/-! The three actual, zero-constant corrections in m^(-2) in the
negative-edge midpoint expansion, at lines 2591–2596. -/
namespace LinIsing.UISDC.Negative.WindingSeries
noncomputable section
open Complex Filter Set
open IsingBulk.Anisotropic.NegativeNormalForm
open scoped Topology
abbrev windingParameter (n : ℕ) : ℂ := (n:ℂ)⁻¹

theorem winding_parameter_zero : Tendsto windingParameter atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def,ofReal_inv,ofReal_natCast,ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp ht

def windingAngle (w : ℂ) := (Real.pi:ℂ)*w
def branchCorrection (B : ℂ→ℂ) (w : ℂ) := B (1-Complex.cos (windingAngle w))/B 0
def hessianCorrection (B : ℂ→ℂ) (φ : ℝ) (w : ℂ) := centralHessian B φ (windingAngle w)
def tauCorrection (w : ℂ) := windingSinc (windingAngle w/2)^2

theorem analytic_winding_angle : AnalyticAt ℂ windingAngle 0 := analyticAt_const.mul analyticAt_id

theorem winding_angle_eq (n : ℕ) : windingAngle (windingParameter n)=((Real.pi/(n:ℝ):ℝ):ℂ) := by
  simp [windingAngle,windingParameter,div_eq_mul_inv]

theorem branch_correction_at (B : ℂ→ℂ) (n : ℕ) :
    branchCorrection B (windingParameter n)=B (tau n:ℂ)/B 0 := by
  rw [branchCorrection,winding_angle_eq]
  unfold tau
  push_cast
  rfl

theorem hessian_correction_at (B : ℂ→ℂ) (φ : ℝ) (n : ℕ) :
    hessianCorrection B φ (windingParameter n)=IsingBulk.Anisotropic.NegativeDominance.hessianFactor
      (B (tau n:ℂ)) (Real.cos φ) (Real.sin φ) n := by
  rw [hessianCorrection,winding_angle_eq,centralHessian_at_winding]
  rfl

theorem tau_correction_at (n : ℕ) (hn : 0<n) :
    tauCorrection (windingParameter n)=((2*(n:ℝ)^2*tau n/Real.pi^2:ℝ):ℂ) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hpn : Real.pi/(2*(n:ℝ))≠0 := by positivity
  have hx : windingAngle (windingParameter n)/2=((Real.pi/(2*(n:ℝ)):ℝ):ℂ) := by
    rw [winding_angle_eq]
    push_cast
    ring
  have hτ : tau n=2*Real.sin (Real.pi/(2*(n:ℝ)))^2 := IsingBulk.Anisotropic.NegativeDominance.tau_eq_sine_square n
  rw [tauCorrection,hx,windingSinc_formula (ofReal_ne_zero.mpr hpn),←Complex.ofReal_sin,←Complex.ofReal_div,←ofReal_pow,hτ]
  congr 1
  field_simp

/-- Each correction is the real part of a convergent holomorphic
series in m^(-2) with zero constant term. -/
theorem actual_correction_series (B : ℂ→ℂ) (φ : ℝ) (hB : AnalyticAt ℂ B 0) (hB0 : B 0≠0) :
    ∃ g h t : ℂ→ℂ, (AnalyticAt ℂ g 0 ∧ g 0=0) ∧ (AnalyticAt ℂ h 0 ∧ h 0=0) ∧
      (AnalyticAt ℂ t 0 ∧ t 0=0) ∧ ∀ᶠ n : ℕ in atTop,
      let u := (windingParameter n)^2
      (g u).re=Real.log ‖B (tau n:ℂ)‖-Real.log ‖B 0‖ ∧
      (h u).re=Real.log ‖IsingBulk.Anisotropic.NegativeDominance.hessianFactor
        (B (tau n:ℂ)) (Real.cos φ) (Real.sin φ) n‖ ∧
      (t u).re=Real.log (2*(n:ℝ)^2*tau n/Real.pi^2) := by
  have ha := analytic_winding_angle
  have hb : AnalyticAt ℂ (branchCorrection B) 0 := by
    have hc : AnalyticAt ℂ (fun w => 1-Complex.cos (windingAngle w)) 0 :=
      analyticAt_const.sub (Complex.analyticAt_cos.comp ha)
    exact (hB.comp_of_eq hc (by simp [windingAngle])).div_const
  have hb0 : branchCorrection B 0=1 := by simp [branchCorrection,windingAngle,hB0]
  have hbe (w : ℂ) : branchCorrection B (-w)=branchCorrection B w := by simp [branchCorrection,windingAngle]
  have hh : AnalyticAt ℂ (hessianCorrection B φ) 0 :=
    (centralHessian_analyticAt_zero B φ hB).comp_of_eq ha (by simp [windingAngle])
  have hh0 : hessianCorrection B φ 0=1 := by simp [hessianCorrection,windingAngle,centralHessian_zero]
  have hhe (w : ℂ) : hessianCorrection B φ (-w)=hessianCorrection B φ w := by
    simp [hessianCorrection,windingAngle,centralHessian_even]
  have ht : AnalyticAt ℂ tauCorrection 0 :=
    (windingSinc_analytic.comp_of_eq ha.div_const (by simp [windingAngle])).pow 2
  have ht0 : tauCorrection 0=1 := by simp [tauCorrection,windingAngle,windingSinc_zero]
  have hte (w : ℂ) : tauCorrection (-w)=tauCorrection w := by
    simp [tauCorrection,windingAngle,neg_div,windingSinc_even]
  obtain ⟨g,hg,hg0,hg'⟩ := logarithm_even_germ hb hb0 (Eventually.of_forall hbe)
  obtain ⟨h,hh,hh0,hh'⟩ := logarithm_even_germ hh hh0 (Eventually.of_forall hhe)
  obtain ⟨t,ht,ht0,ht'⟩ := logarithm_even_germ ht ht0 (Eventually.of_forall hte)
  have hbn := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.eventually
    (hB.continuousAt.eventually_ne hB0)
  refine ⟨g,h,t,⟨hg,hg0⟩,⟨hh,hh0⟩,⟨ht,ht0⟩,?_⟩
  filter_upwards [winding_parameter_zero.eventually hg',winding_parameter_zero.eventually hh',
    winding_parameter_zero.eventually ht',hbn,eventually_ge_atTop (1:ℕ)] with n h₁ h₂ h₃ hnB hn
  dsimp only
  rw [h₁,h₂,h₃,branch_correction_at,hessian_correction_at,tau_correction_at _ hn]
  refine ⟨?_,Complex.log_re _,?_⟩
  · rw [Complex.log_re,norm_div]
    exact Real.log_div (norm_ne_zero_iff.mpr (show B (tau n:ℂ)≠0 from hnB)) (norm_ne_zero_iff.mpr hB0)
  · have htau : 0<tau n := IsingBulk.Anisotropic.NegativeDominance.tau_pos n hn
    rw [Complex.log_re,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<2*(n:ℝ)^2*tau n/Real.pi^2)]


end
end LinIsing.UISDC.Negative.WindingSeries
