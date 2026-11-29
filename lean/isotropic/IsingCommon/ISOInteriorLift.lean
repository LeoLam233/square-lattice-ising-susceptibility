import IsingCommon.ISOAngularJet
import IsingCommon.ISOEndpointPhase

/-! In the oscillatory region the contour may cross the real W axis.
The analytic continuation from the upper physical root is evaluated
on both sides, with its boundary value and actual partial derivatives. -/
namespace LinIsing.ISO

noncomputable section
open Set Filter Complex
open scoped Topology

def insidePhase (W : ℂ) : ℂ := I*log (upperRoot W)
def liftedAngle (p : ℂ × ℂ) : ℂ := insidePhase (p.1-cos p.2)

theorem upperRoot_slit_at_angle {ψ : ℝ} (h₀ : 0<ψ) (hπ : ψ<Real.pi) : upperRoot (Real.cos ψ : ℂ)∈slitPlane :=
  Or.inr (by rw [upperRoot_im_at_angle h₀ hπ]; exact (neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi h₀ hπ)).ne)

theorem insidePhase_boundary {ψ : ℝ} (h₀ : 0<ψ) (hπ : ψ<Real.pi) : insidePhase (Real.cos ψ : ℂ)=(ψ:ℂ) := by
  rw [insidePhase,upperRoot_at_angle_exp h₀ hπ,Complex.log_exp]
  · linear_combination -(ψ:ℂ)*I_sq
  · simpa using neg_lt_neg hπ
  · simp; linarith [Real.pi_pos]

theorem insidePhase_at_angle_analytic {ψ : ℝ} (h₀ : 0<ψ) (hπ : ψ<Real.pi) : AnalyticAt ℂ insidePhase (Real.cos ψ : ℂ) :=
  analyticAt_const.mul ((upperRoot_analyticAt_angle h₀ hπ).clog (upperRoot_slit_at_angle h₀ hπ))

theorem insidePhase_at_angle_deriv {ψ : ℝ} (h₀ : 0<ψ) (hπ : ψ<Real.pi) :
    HasDerivAt insidePhase (-(1/(Real.sin ψ : ℂ))) (Real.cos ψ : ℂ) := by
  have hD := ((upperRoot_hasDerivAt_angle h₀ hπ).clog (upperRoot_slit_at_angle h₀ hπ)).const_mul I
  have hu := dispersion_ne_zero (upperRoot_solves (Real.cos ψ : ℂ))
  have hs : (Real.sin ψ:ℂ)≠0 := ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi h₀ hπ).ne'
  refine hD.congr_deriv ?_
  field_simp [hu,hs]; linear_combination I_sq

theorem insidePhase_eq_actual_upper {ψ : ℝ} (h₀ : 0<ψ) (hπ : ψ<Real.pi) :
    ∀ᶠ W in 𝓝 (Real.cos ψ : ℂ), 0<W.im → insidePhase W=physicalPhase W := by
  filter_upwards [upperRoot_eq_diskRoot_near_angle h₀ hπ] with W hW hi
  simp [insidePhase,physicalPhase,hW hi]

theorem inside_spectral_boundary {x r : ℝ} (hx : 0<x) (h2 : x<2) (hr : |r|<endpointAngle x) :
    (x:ℂ)-cos (r:ℂ)=(Real.cos (boundaryPhase x r):ℂ) := by
  rw [←Complex.ofReal_cos,←Complex.ofReal_sub,(interior_phase hx h2 hr).2.2]

theorem liftedAngle_at_real {x r : ℝ} (hx : 0<x) (h2 : x<2) (hr : |r|<endpointAngle x) :
    liftedAngle ((x:ℂ),(r:ℂ))=(boundaryPhase x r:ℂ) := by
  obtain ⟨hp,hπ,_⟩ := interior_phase hx h2 hr
  rw [liftedAngle,inside_spectral_boundary hx h2 hr,insidePhase_boundary hp hπ]

theorem liftedAngle_analytic {x r : ℝ} (hx : 0<x) (h2 : x<2) (hr : |r|<endpointAngle x) :
    AnalyticAt ℂ liftedAngle ((x:ℂ),(r:ℂ)) := by
  obtain ⟨hp,hπ,_⟩ := interior_phase hx h2 hr
  have ha : AnalyticAt ℂ insidePhase ((x:ℂ)-cos (r:ℂ)) := by rw [inside_spectral_boundary hx h2 hr]; exact insidePhase_at_angle_analytic hp hπ
  exact ha.comp (f:=fun p : ℂ × ℂ => p.1-cos p.2) (analyticAt_fst.sub (Complex.analyticAt_cos.comp (f:=fun p : ℂ × ℂ => p.2) analyticAt_snd))

def angularPartial (F : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := fderiv ℂ F z (0,1)

theorem angularPartial_analytic {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (ha : AnalyticAt ℂ F p) : AnalyticAt ℂ (angularPartial F) p := by
  let e := ContinuousLinearMap.apply ℂ ℂ ((0,1):ℂ × ℂ)
  exact (e.analyticAt _).comp (f:=fun z : ℂ × ℂ => fderiv ℂ F z) ha.fderiv

theorem angularPartial_hasDerivAt {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (ha : AnalyticAt ℂ F p) :
    HasDerivAt (fun z : ℂ => F (p.1,z)) (angularPartial F p) p.2 := by
  have h : HasDerivAt (fun z : ℂ => (p.1,z)) ((0,1):ℂ × ℂ) p.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun z : ℂ => (p.1,z)) p.2 h

theorem liftedAngle_first_jet {x r : ℝ} (hx : 0<x) (h2 : x<2) (hr : |r|<endpointAngle x) :
    angularPartial liftedAngle (x,r)=(phaseSlope x r:ℂ) := by
  have hD := (angularPartial_hasDerivAt (liftedAngle_analytic hx h2 hr)).comp_ofReal
  have hB := (phase_hasDerivAt hx h2 hr).ofReal_comp
  have hE : (fun t : ℝ => (boundaryPhase x t:ℂ)) =ᶠ[𝓝 r] (fun t : ℝ => liftedAngle ((x:ℂ),(t:ℂ))) := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hr] with t ht
    exact (liftedAngle_at_real hx h2 ht).symm
  exact hD.unique (hB.congr_of_eventuallyEq hE.symm)

theorem liftedAngle_second_jet {x r : ℝ} (hx : 0<x) (h2 : x<2) (hr : |r|<endpointAngle x) :
    angularPartial (angularPartial liftedAngle) (x,r)=(phaseCurvature x r:ℂ) := by
  have hD := (angularPartial_hasDerivAt (angularPartial_analytic (liftedAngle_analytic hx h2 hr))).comp_ofReal
  have hB := (phaseSlope_hasDerivAt hx h2 hr).ofReal_comp
  have hE : (fun t : ℝ => (phaseSlope x t:ℂ)) =ᶠ[𝓝 r] (fun t : ℝ => angularPartial liftedAngle ((x:ℂ),(t:ℂ))) := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hr] with t ht
    exact (liftedAngle_first_jet hx h2 ht).symm
  exact hD.unique (hB.congr_of_eventuallyEq hE.symm)

end
end LinIsing.ISO
