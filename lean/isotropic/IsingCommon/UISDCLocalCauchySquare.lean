import IsingCommon.UISDCLocalResolventAverage

/-! One Cauchy circle and its symmetric even kernel. Averaging the
kernels at ξ and -ξ leaves the pole in u=ξ² and preserves all dependence
on the other complex parameter. -/
namespace LinIsing.UISDC.ResolventAverage
noncomputable section
open Set Filter MeasureTheory Metric Complex
open scoped Topology BigOperators

abbrev Angle := ↥(Icc (0:ℝ) (2*Real.pi))

def angleMeasure : Measure Angle := (volume : Measure ℝ).comap Subtype.val

instance angleMeasure_finite : IsFiniteMeasure angleMeasure := by
  let : MeasureSpace Angle := Measure.Subtype.measureSpace
  refine ⟨?_⟩
  change (volume : Measure Angle) univ < ⊤
  rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
  exact isCompact_Icc.measure_lt_top

def circlePoint (R : ℝ) (t : Angle) : ℂ := circleMap 0 R t.val

theorem circlePoint_norm {R : ℝ} (hR : 0<R) (t : Angle) : ‖circlePoint R t‖=R := by
  simp only [circlePoint,norm_circleMap_zero,abs_of_pos hR]

theorem circlePoint_ne {R : ℝ} (hR : 0<R) (t : Angle) : circlePoint R t ≠0 :=
  norm_pos_iff.mp ((circlePoint_norm hR t).symm ▸ hR)

theorem circlePoint_ne_interior {R : ℝ} (hR : 0<R) {w : ℂ} (hw : ‖w‖<R) (t : Angle) :
    circlePoint R t ≠w := by
  intro e
  rw [← e,circlePoint_norm hR] at hw
  exact hw.false

theorem circlePoint_continuous (R : ℝ) : Continuous (circlePoint R) :=
  (continuous_circleMap 0 R).comp continuous_subtype_val

theorem contourCauchy {R : ℝ} {f : ℂ → ℂ} (hR : 0<R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    {w : ℂ} (hw : ‖w‖<R) :
    (∫ t : Angle, f (circlePoint R t)*(1-w/(circlePoint R t))⁻¹ ∂angleMeasure)=(2*Real.pi:ℂ)*f w := by
  have hg : DiffContOnCl ℂ f (ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hR.ne']
    exact hf.differentiableOn
  have h := hg.circleIntegral_sub_inv_smul (show w∈ball 0 R by simpa only [mem_ball,dist_zero_right] using hw)
  rw [circleIntegral_def_Icc] at h
  let integrand := fun t : ℝ => f (circleMap 0 R t)*(1-w/circleMap 0 R t)⁻¹
  have he : (∫ t : Angle, f (circlePoint R t)*(1-w/(circlePoint R t))⁻¹ ∂angleMeasure)=
      ∫ t in Icc (0:ℝ) (2*Real.pi),integrand t :=
    integral_subtype_comap measurableSet_Icc integrand
  have hi : (∫ t in Icc (0:ℝ) (2*Real.pi), deriv (circleMap 0 R) t •
      ((circleMap 0 R t-w)⁻¹ • f (circleMap 0 R t)))=Complex.I*
        (∫ t in Icc (0:ℝ) (2*Real.pi),integrand t) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    let s : Angle := ⟨t,ht⟩
    have hne : circleMap 0 R t≠0 := circlePoint_ne hR s
    have hne' : circleMap 0 R t-w≠0 := sub_ne_zero.mpr (circlePoint_ne_interior hR hw s)
    have hden : (1-w/circleMap 0 R t)=(circleMap 0 R t-w)/circleMap 0 R t := by field_simp
    simp only [smul_eq_mul,deriv_circleMap,integrand,hden,inv_div]
    field_simp
  rw [hi,smul_eq_mul] at h
  rw [he]
  apply (mul_left_cancel₀ Complex.I_ne_zero)
  rw [h]
  ring

theorem kernel_den_ne {R : ℝ} (hR : 0<R) {w : ℂ} (hw : ‖w‖<R) (t : Angle) :
    1-w/(circlePoint R t)≠0 := by
  have h₀ := circlePoint_ne hR t
  have h₁ := circlePoint_ne_interior hR hw t
  intro he
  exact h₁ (((div_eq_one_iff_eq h₀).mp (sub_eq_zero.mp he).symm).symm)

theorem contourCauchy_symmetric {R : ℝ} {f : ℂ → ℂ} (hR : 0<R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    {w : ℂ} (hw : ‖w‖<R) :
    (∫ t : Angle, f (circlePoint R t)*(1-w^2/(circlePoint R t)^2)⁻¹ ∂angleMeasure)=(2*Real.pi:ℂ)*((f w+f (-w))/2) := by
  let F := fun u : ℂ => fun t : Angle => f (circlePoint R t)*(1-u/(circlePoint R t))⁻¹
  have hneg : ‖-w‖<R := by simpa only [norm_neg] using hw
  have hc (u : ℂ) (hu : ‖u‖<R) : Continuous (F u) := by
    apply Continuous.mul
    · apply ContinuousOn.comp_continuous hf.continuousOn (circlePoint_continuous R)
      intro t
      simpa only [mem_closedBall,dist_zero_right,circlePoint_norm hR] using le_rfl (a:=R)
    · exact (continuous_const.sub (continuous_const.div (circlePoint_continuous R) (circlePoint_ne hR))).inv₀
        (kernel_den_ne hR hu)
  have hsum := integral_add (int_cont angleMeasure ⟨F w,hc w hw⟩)
    (int_cont angleMeasure ⟨F (-w),hc (-w) hneg⟩)
  have he (t : Angle) : F w t+F (-w) t=2*(f (circlePoint R t)*(1-w^2/(circlePoint R t)^2)⁻¹) := by
    have h₁ := kernel_den_ne hR hw t
    have h₂ := kernel_den_ne hR hneg t
    have hprod : (1-w/circlePoint R t)*(1-(-w)/circlePoint R t)=1-w^2/(circlePoint R t)^2 := by ring
    have inv_sum (a b : ℂ) (ha : a≠0) (hb : b≠0) : a⁻¹+b⁻¹=(a+b)*(a*b)⁻¹ := by
      field_simp
      ring
    have hab : (1-w/circlePoint R t)+(1-(-w)/circlePoint R t)=2 := by ring
    dsimp only [F]
    rw [←mul_add,inv_sum _ _ h₁ h₂,hab,hprod]
    ring
  change (∫ t,F w t+F (-w) t ∂angleMeasure)=_ at hsum
  rw [show (fun t => F w t+F (-w) t) = _ from funext he,integral_const_mul] at hsum
  change _=(∫ t,F w t ∂angleMeasure)+(∫ t,F (-w) t ∂angleMeasure) at hsum
  dsimp only [F] at hsum
  rw [contourCauchy hR hf hw,contourCauchy hR hf hneg] at hsum
  linear_combination hsum / 2

end
end LinIsing.UISDC.ResolventAverage
