import IsingCommon.UISDCNormalSeries
import IsingCommon.UISDCLocalTransferAnalytic

/-! Cauchy's formula on a bidisk for the literal separate coordinate jets
used in Theorem 2.1(ii). The outer analyticity of the inner jet follows by
integrating the full original function with the second Cauchy kernel. -/
noncomputable section
namespace LinIsing.UISDC.InteriorSite
open Set Filter Metric Complex Real MeasureTheory
open scoped Topology BigOperators

theorem first_slice_analytic {f : Coupling → ℂ} {D : Set Coupling} (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) {x y : ℂ} (h : (x,y)∈D) :
    AnalyticAt ℂ (fun z => f (z,y)) x := by
  let V := (fun z : ℂ => (z,y)) ⁻¹' D
  have ho : IsOpen V := hD.preimage (continuous_id.prodMk continuous_const)
  apply DifferentiableOn.analyticAt (s:=V) _ (ho.mem_nhds h)
  intro z hz
  exact ((hf.differentiableAt (hD.mem_nhds hz)).comp z
    (hasFDerivAt_prodMk_left (𝕜:=ℂ) z y).differentiableAt).differentiableWithinAt

theorem second_slice_analytic {f : Coupling → ℂ} {D : Set Coupling} (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) {x y : ℂ} (h : (x,y)∈D) :
    AnalyticAt ℂ (fun z => f (x,z)) y := by
  let V := (fun z : ℂ => (x,z)) ⁻¹' D
  have ho : IsOpen V := hD.preimage (continuous_const.prodMk continuous_id)
  apply DifferentiableOn.analyticAt (s:=V) _ (ho.mem_nhds h)
  intro z hz
  exact ((hf.differentiableAt (hD.mem_nhds hz)).comp z
    ((differentiableAt_const _).prodMk differentiableAt_id)).differentiableWithinAt

theorem bidisk_inside {D : Set Coupling} (hD : IsOpen D) {x y : ℂ} (h : (x,y)∈D) :
    ∃ r>0,closedBall x r ×ˢ closedBall y r ⊆ D := by
  obtain ⟨t,ht,hs⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds h)
  refine ⟨t/2,half_pos ht,?_⟩
  intro p hp
  apply hs
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨(mem_closedBall.mp hp.1).trans_lt (by linarith),(mem_closedBall.mp hp.2).trans_lt (by linarith)⟩

/-- Holomorphy in the first coupling survives the second coupling's literal
iterated derivative. This supplies the outer Cauchy circle used below. -/
theorem second_jet_first_analytic {f : Coupling → ℂ} {D : Set Coupling} (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (b : ℕ) {x y : ℂ} (h : (x,y)∈D) :
    AnalyticAt ℂ (fun u => iteratedDeriv b (fun v => f (u,v)) y) x := by
  obtain ⟨r,hr,hrect⟩ := bidisk_inside hD h
  let c := circleMap y r
  let w := fun t => deriv c t * (1/(c t-y)^(b+1))
  let G := fun u t => w t*f (u,c t)
  let I := Icc 0 (2*π)
  let mu := (volume : Measure ℝ).restrict I
  have : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  have hcr (t : ℝ) : c t∈closedBall y r := sphere_subset_closedBall (circleMap_mem_sphere y hr.le t)
  have hc : Continuous c := continuous_circleMap _ _
  have hw : Continuous w := by
    change Continuous (fun t => deriv (circleMap y r) t * (1/(circleMap y r t-y)^(b+1)))
    simp_rw [deriv_circleMap]
    exact ((continuous_circleMap 0 r).mul continuous_const).mul
      (continuous_const.div ((continuous_circleMap y r).sub continuous_const |>.pow (b+1))
        (fun _ => pow_ne_zero _ (sub_ne_zero.mpr (circleMap_ne_center hr.ne'))))
  have hG (u : ℂ) (hu : u∈closedBall x r) : Continuous (G u) := by
    apply hw.mul
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hf.differentiableAt (hD.mem_nhds (hrect (show (u,c t)∈_ from ⟨hu,hcr t⟩)))).continuousAt.comp
      (f:=fun t => (u,c t)) (continuous_const.prodMk hc).continuousAt
  obtain ⟨M,hM⟩ := ((isCompact_closedBall x r).prod (isCompact_Icc (α:=ℝ) (a:=0) (b:=2*π))).exists_bound_of_continuousOn
    (f:=fun p : ℂ × ℝ => G p.1 p.2) (by
      intro p hp
      apply (hw.comp continuous_snd).continuousAt.mul _ |>.continuousWithinAt
      exact (hf.differentiableAt (hD.mem_nhds (hrect (show (p.1,c p.2)∈_ from ⟨hp.1,hcr p.2⟩)))).continuousAt.comp
        (f:=fun p : ℂ × ℝ => (p.1,c p.2)) (continuous_fst.prodMk (hc.comp continuous_snd)).continuousAt)
  have ha := BoundaryJets.Tails.analyticAt_integral_of_common_bounded_disk (mu:=mu) (F:=G) (z:=x) (M:=M) hr
    (fun u hu => (hG u hu).aestronglyMeasurable)
    (Eventually.of_forall fun t u hu => analyticAt_const.mul (first_slice_analytic hD hf (hrect ⟨hu,hcr t⟩)))
    (by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=I) measurableSet_Icc] with t ht
      exact fun u hu => hM (u,t) ⟨hu,ht⟩)
  let A := 2*(π:ℂ)*Complex.I/(b.factorial:ℂ)
  have hA : A≠0 := by simp [A,Real.pi_ne_zero,Nat.factorial_ne_zero]
  have he u (hu : u∈closedBall x r) :
      (∫ t,G u t ∂mu)=A*iteratedDeriv b (fun v => f (u,v)) y := by
    have hcauchy := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul (f:=fun v => f (u,v)) hr b
      (fun v hv => (second_slice_analytic hD hf (hrect ⟨hu,hv⟩)).differentiableAt.differentiableWithinAt)
    rw [circleIntegral_def_Icc] at hcauchy
    simpa only [G,w,c,mu,I,A,smul_eq_mul,mul_assoc] using hcauchy
  apply (ha.mul (analyticAt_const (v:=A⁻¹))).congr
  filter_upwards [closedBall_mem_nhds x hr] with u hu
  change (∫ t, G u t ∂mu)*A⁻¹ = iteratedDeriv b (fun v => f (u,v)) y
  rw [he u hu]
  field_simp [hA]

end LinIsing.UISDC.InteriorSite
