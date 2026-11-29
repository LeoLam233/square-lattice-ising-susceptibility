import IsingCommon.UISDCFrechetCauchy

/-! Differentiating the actual one-direction Cauchy integral in the
whole parameter vector. Local operator norm bounds come from scalar
circles, so the original chart only needs complex Fréchet differentiability. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Metric Complex MeasureTheory
open scoped Topology
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]

theorem holomorphic_partial {f : X→ℂ} {U : Set X} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {v : X} (hv : ‖v‖≤1) : DifferentiableOn ℂ (fun y=>fderiv ℂ f y v) U := by
  intro x hx
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  have : ProperSpace X := FiniteDimensional.proper ℂ X
  have hd {y : X} (hy : y∈U) := hf.differentiableAt (hU.mem_nhds hy)
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let s := r/4
  have hs : 0<s := div_pos hr (by norm_num)
  let K := closedBall x (3*s)
  have hKU : K⊆U := by intro y hy;apply hrU;exact (mem_closedBall.mp hy).trans_lt (by dsimp [s];linarith)
  obtain ⟨M,hM⟩ := (isCompact_closedBall x (3*s)).exists_bound_of_continuousOn (hf.continuousOn.mono hKU)
  let c := circleMap (0:ℂ) s
  let w := fun t=>deriv c t*(1/(c t)^2)
  let G := fun (y : X) (t : ℝ)=>w t*f (y+c t•v)
  let d := fun (y : X) (t : ℝ)=> w t • fderiv ℂ f (y+c t•v)
  let μ := (volume : Measure ℝ).restrict (Icc 0 (2*Real.pi))
  have hw : Continuous w := by
    change Continuous (fun t=>deriv (circleMap (0:ℂ) s) t*(1/(circleMap 0 s t)^2))
    simp_rw [deriv_circleMap]
    apply Continuous.mul (by fun_prop)
    exact continuous_const.div ((continuous_circleMap _ _).pow _) (fun t=>pow_ne_zero 2 (circleMap_ne_center (θ:=t) hs.ne'))
  obtain ⟨T,hT⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=2*Real.pi)).exists_bound_of_continuousOn hw.continuousOn
  have near {y : X} (hy : y∈closedBall x s) {z : ℂ} (hz : z∈closedBall (0:ℂ) s) :
      closedBall (y+z•v) s⊆K := by
    have hz' : ‖z‖≤s := by simpa only [mem_closedBall_iff_norm,sub_zero] using hz
    have hshift : dist (y+z•v) y≤s := by
      simpa only [dist_eq_norm,add_sub_cancel_left,norm_smul] using (mul_le_mul_of_nonneg_left hv (norm_nonneg z)).trans (by simpa using hz')
    apply closedBall_subset_closedBall'
    linarith only [(dist_triangle (y+z•v) y x).trans (add_le_add hshift (mem_closedBall.mp hy))]
  have hcr (t : ℝ) : c t∈closedBall 0 s := sphere_subset_closedBall (circleMap_mem_sphere 0 hs.le t)
  have hpoint {y : X} (hy : y∈closedBall x s) {z : ℂ} (hz : z∈closedBall 0 s) : y+z•v∈U :=
    hKU (near hy hz (mem_closedBall_self hs.le))
  have hG {y : X} (hy : y∈closedBall x s) : Continuous (G y) := by
    apply hw.mul
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hd (hpoint hy (hcr t))).continuousAt.comp (f:=fun u=>y+c u•v) (continuous_const.add ((continuous_circleMap _ _).smul continuous_const)).continuousAt
  have hd0 : AEStronglyMeasurable (d x) μ := by
    apply Measurable.aestronglyMeasurable
    exact hw.measurable.smul ((measurable_fderiv ℂ f).comp (continuous_const.add ((continuous_circleMap _ _).smul continuous_const)).measurable)
  have hdiff {y : X} (hy : y∈closedBall x s) (t : ℝ) : HasFDerivAt (fun p=>G p t) (d y t) y := by
    have e := (hd (hpoint hy (hcr t))).hasFDerivAt.comp y ((hasFDerivAt_id y).add_const (c t•v))
    simpa only [G,d,Function.comp_apply,id_eq,ContinuousLinearMap.comp_id] using e.const_mul (w t)
  have hbound : ∀ᵐ t ∂μ,∀ y∈closedBall x s,‖d y t‖≤T*(M/s) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc 0 (2*Real.pi)) measurableSet_Icc] with t ht
    intro y hy
    have hh := norm_fderiv_cauchy hs (fun z hz=>hd (hKU (near hy (hcr t) hz))) (fun z hz=>hM _ (near hy (hcr t) hz))
    change ‖w t • fderiv ℂ f (y+c t•v)‖≤_
    rw [norm_smul]
    exact mul_le_mul (hT t ht) hh (norm_nonneg _) ((norm_nonneg _).trans (hT t ht))
  have hN := closedBall_mem_nhds x hs
  have hi := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜:=ℂ) (μ:=μ) (F:=G) (F':=d) (bound:=fun _=>T*(M/s))
    hN (by filter_upwards [hN] with y hy;exact (hG hy).aestronglyMeasurable)
    ((hG (mem_closedBall_self hs.le)).continuousOn.integrableOn_compact isCompact_Icc) hd0 hbound
    (integrableOn_const isCompact_Icc.measure_ne_top) (Eventually.of_forall fun t y hy=>hdiff hy t)
  let A := 2*(Real.pi:ℂ)*I
  have hA : A≠0 := by simp [A,Real.pi_ne_zero]
  have heq : (fun y=>(∫ t,G y t ∂μ)/A) =ᶠ[𝓝 x] (fun y=>fderiv ℂ f y v) := by
    filter_upwards [hN] with y hy
    change (∫ t in Icc 0 (2*Real.pi),deriv (circleMap (0:ℂ) s) t*(1/(circleMap 0 s t)^2)*f (y+circleMap 0 s t•v))/A=_
    rw [line_derivative_circle hs (fun z hz=>hd (hpoint hy hz))]
    exact mul_div_cancel_left₀ _ hA
  have hh : DifferentiableAt ℂ (fun y=>(∫ t,G y t ∂μ)/A) x := by
    simp only [div_eq_mul_inv]
    exact hi.differentiableAt.mul (differentiableAt_const _)
  exact (hh.congr_of_eventuallyEq heq.symm).differentiableWithinAt

end
end LinIsing.UISDC.Noncollinear
