import IsingCommon.UISDCLocalCauchySquare

/-! The two independent Cauchy contours for the energy coordinate z
and for the even radial coordinate ξ. The energy has not been put on
the pole graph. -/
namespace LinIsing.UISDC.ResolventAverage
noncomputable section
open Set Filter MeasureTheory Metric Complex
open scoped Topology BigOperators

abbrev Torus := Angle × Angle

def torusMeasure : Measure Torus := angleMeasure.prod angleMeasure

instance : IsFiniteMeasure torusMeasure := inferInstanceAs (IsFiniteMeasure (angleMeasure.prod angleMeasure))

def squarePoints (R : ℝ) (t : Torus) : ℂ × ℂ := (circlePoint R t.1,circlePoint R t.2)

theorem squarePoints_continuous (R : ℝ) : Continuous (squarePoints R) :=
  ((circlePoint_continuous R).comp continuous_fst).prodMk ((circlePoint_continuous R).comp continuous_snd)

def firstMultiplier (R : ℝ) (hR : 0<R) : C(Torus,ℂ) :=
  ⟨fun t => (circlePoint R t.1)⁻¹, ((circlePoint_continuous R).comp continuous_fst).inv₀
    (fun t => circlePoint_ne hR t.1)⟩

def squareMultiplier (R : ℝ) (hR : 0<R) : C(Torus,ℂ) :=
  ⟨fun t => ((circlePoint R t.2)^2)⁻¹, (((circlePoint_continuous R).comp continuous_snd).pow 2).inv₀
    (fun t => pow_ne_zero 2 (circlePoint_ne hR t.2))⟩

def torusKernel (f : ℂ × ℂ → ℂ) (R : ℝ) (z u : ℂ) (t : Torus) :=
  f (squarePoints R t)*(1-z/circlePoint R t.1)⁻¹*(1-u/(circlePoint R t.2)^2)⁻¹

theorem squared_kernel_ne {R : ℝ} (hR : 0<R) {w : ℂ} (hw : ‖w‖<R) (t : Angle) :
    1-w^2/(circlePoint R t)^2≠0 := by
  have hn : ‖-w‖<R := by simpa only [norm_neg] using hw
  have e : (1-w/circlePoint R t)*(1-(-w)/circlePoint R t)=1-w^2/(circlePoint R t)^2 := by ring
  exact e ▸ mul_ne_zero (kernel_den_ne hR hw t) (kernel_den_ne hR hn t)

theorem torusKernel_continuous {R : ℝ} (hR : 0<R) {z w : ℂ} (hz : ‖z‖<R) (hw : ‖w‖<R)
    {f : ℂ × ℂ → ℂ} (hf : Continuous (fun t => f (squarePoints R t))) :
    Continuous (torusKernel f R z (w^2)) := by
  have h₁ := (circlePoint_continuous R).comp (continuous_fst (X:=Angle) (Y:=Angle))
  have h₂ := (circlePoint_continuous R).comp (continuous_snd (X:=Angle) (Y:=Angle))
  exact (hf.mul ((continuous_const.sub (continuous_const.div h₁ (fun t => circlePoint_ne hR t.1))).inv₀
    (fun t => kernel_den_ne hR hz t.1))).mul
    ((continuous_const.sub (continuous_const.div (h₂.pow 2) (fun t => pow_ne_zero 2 (circlePoint_ne hR t.2)))).inv₀
      (fun t => squared_kernel_ne hR hw t.2))

theorem joint_cauchy_symmetric {R : ℝ} (hR : 0<R) {f : ℂ × ℂ → ℂ}
    (hf : ∀ x y : ℂ, ‖x‖≤R → ‖y‖≤R → AnalyticAt ℂ f (x,y))
    {z w : ℂ} (hz : ‖z‖<R) (hw : ‖w‖<R) :
    (∫ t,torusKernel f R z (w^2) t ∂torusMeasure)=(2*Real.pi:ℂ)^2*((f (z,w)+f (z,-w))/2) := by
  have hfc : Continuous (fun t => f (squarePoints R t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hf _ _ (circlePoint_norm hR t.1).le (circlePoint_norm hR t.2).le).continuousAt.comp (f:=squarePoints R)
      (squarePoints_continuous R).continuousAt
  have hKi : Integrable (torusKernel f R z (w^2)) (angleMeasure.prod angleMeasure) := int_cont torusMeasure ⟨_,torusKernel_continuous hR hz hw hfc⟩
  have hfl (v : ℂ) (hv : ‖v‖≤R) : AnalyticOnNhd ℂ (fun b => f (b,v)) (closedBall 0 R) := by
    intro x hx
    exact (hf x v (by simpa only [mem_closedBall,dist_zero_right] using hx) hv).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl
  have hfr (v : ℂ) (hv : ‖v‖≤R) : AnalyticOnNhd ℂ (fun b => f (v,b)) (closedBall 0 R) := by
    intro y hy
    exact (hf v y hv (by simpa only [mem_closedBall,dist_zero_right] using hy)).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hm : ‖-w‖≤R := by simpa only [norm_neg] using hw.le
  let avg : ℂ → ℂ := fun v => (f (v,w)+f (v,-w))/2
  have ha : AnalyticOnNhd ℂ avg (closedBall 0 R) := fun v hv => ((hfl w hw.le v hv).add (hfl (-w) hm v hv)).div_const
  have row (x : Angle) :
      (∫ y,torusKernel f R z (w^2) (x,y) ∂angleMeasure)=
        (2*Real.pi:ℂ)*(avg (circlePoint R x)*(1-z/circlePoint R x)⁻¹) := by
    let a := circlePoint R x
    have e := contourCauchy_symmetric hR (hfr a (circlePoint_norm hR x).le) hw
    have er : (fun y => torusKernel f R z (w^2) (x,y)) =
        fun y => (1-z/a)⁻¹*(f (a,circlePoint R y)*(1-w^2/(circlePoint R y)^2)⁻¹) := by
      funext y
      dsimp only [torusKernel,squarePoints,a]
      ring
    rw [er,integral_const_mul,e]
    dsimp only [avg,a]
    ring
  change (∫ t,torusKernel f R z (w^2) t ∂angleMeasure.prod angleMeasure)=_
  rw [integral_prod _ hKi,show (fun x => ∫ y,torusKernel f R z (w^2) (x,y) ∂angleMeasure) = _
    from funext row,integral_const_mul,contourCauchy hR ha hz]
  dsimp only [avg]
  ring

end
end LinIsing.UISDC.ResolventAverage
