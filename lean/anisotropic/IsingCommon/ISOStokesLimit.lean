import IsingCommon.ISOProfileWalls
import IsingCommon.ISOProfileTangents

/-! Pass genuine closed-form Stokes to the original angular graph. For
every positive height, all graphs stay in one holomorphic tube. Hadamard
bounds every smoothed Jacobian, also where multiple corner bands meet.
The determinant pullbacks on both time faces converge under Haar measure. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

theorem bounded_section_tube {m : ℕ} (σ : Sign) {x s : ℝ} {f : (Fin m → ℂ) → ℂ} (hx : 0<x) (h₂ : x<2)
    (hs : ∀ t∈Icc 0 s,∀ a∈angularCube m,AnalyticAt ℂ f (independentGraph σ x t a)) :
    ∃ ρ>0, ∃ B>0, ∀ t∈Icc 0 s, ∀ a∈angularCube m, ∀ z : Fin m → ℂ,
      dist z (independentGraph σ x t a)≤ρ → AnalyticAt ℂ f z ∧ ‖f z‖≤B := by
  let K := (fun p : ℝ × (Fin m → ℝ) => independentGraph σ x p.1 p.2) '' (Icc 0 s ×ˢ angularCube m)
  have hK : IsCompact K := (isCompact_Icc.prod (cube_compact m)).image (independent_graph_continuous σ hx h₂)
  have hU : K⊆{z | AnalyticAt ℂ f z} := by rintro _ ⟨⟨t,a⟩,⟨ht,ha⟩,rfl⟩; exact hs t ht a ha
  obtain ⟨ρ,hρ,hR⟩ := hK.exists_cthickening_subset_open (isOpen_analyticAt ℂ _) hU
  have hc : ContinuousOn f (cthickening ρ K) := fun z hz => (hR hz).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (hK.cthickening (r:=ρ)).bddAbove_image hc.norm
  refine ⟨ρ,hρ,max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro t ht a ha z hz
  have h := mem_cthickening_of_dist_le z (independentGraph σ x t a) ρ K ⟨(t,a),⟨ht,ha⟩,rfl⟩ hz
  exact ⟨hR h,(hB ⟨z,h,rfl⟩).trans (le_max_right _ _)⟩

theorem spatialVolume_eq_product {m : ℕ} (f : (Fin m → ℂ) → ℂ) (H : ParameterBox (m+1) → (Fin m → ℂ)) (t : ℝ) (a : Fin m → ℝ) :
    spatialVolume f H t a=f (H (Fin.cons t a))*
      (complexVolume m) (fun j => fderiv ℝ H (Fin.cons t a) (coordinateBasis j.succ)) := rfl

theorem spatialVolume_continuousOn {m : ℕ} {f : (Fin m → ℂ) → ℂ} {H : ParameterBox (m+1) → (Fin m → ℂ)}
    {t : ℝ} (hH : ContDiff ℝ 2 H) (hf : ∀ a∈angularCube m,DifferentiableAt ℂ f (H (Fin.cons t a))) :
    ContinuousOn (spatialVolume f H t) (angularCube m) := by
  intro a ha
  have h := (physical_pullback_differentiable (hf a ha) hH.contDiffAt).hasFDerivAt.continuousAlternatingMap_apply_const (fun i => coordinateBasis i.succ)
  have hc : Continuous (fun v : Fin m → ℝ => (Fin.cons t v : ParameterBox (m+1))) := Continuous.finCons (A:=fun _ : Fin (m+1) => ℝ) continuous_const continuous_id
  exact (h.continuousAt.comp hc.continuousAt).continuousWithinAt

theorem cubical_time_space {m : ℕ} {w : ParameterBox (m+1)} {s : ℝ} (hw : w∈Icc (timeLower m) (timeUpper m s)) :
    w 0∈Icc 0 s ∧ Fin.tail w∈angularCube m := by
  refine ⟨⟨by simpa only [timeLower,Fin.cons_zero] using hw.1 0,by simpa only [timeUpper,Fin.cons_zero] using hw.2 0⟩,?_⟩
  exact mem_univ_pi.mpr (fun i => ⟨hw.1 i.succ,hw.2 i.succ⟩)

theorem original_section_stokes {m : ℕ} (hm : 0<m) (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ,onGrid σ (m+1) θ → x≠1+Real.cos θ) :
    ∃ s>0,∀ y∈Ioc 0 s,∀ t∈Icc 0 s,
      (∫ a in angularCube m,spatialVolume (sectionBulk σ (energyHeight x y)) (profileHomotopy σ (periodicContourProfile x)) t a)=
        ∫ a in angularCube m,spatialVolume (sectionBulk σ (energyHeight x y)) (profileHomotopy σ (periodicContourProfile x)) 0 a := by
  obtain ⟨s,hs,h⟩ := positive_section_graph_analytic σ hx h₂ hno
  refine ⟨s,hs,?_⟩
  intro y hy t ht
  let f := sectionBulk (m:=m) σ (energyHeight x y)
  let H := fun δ => profileHomotopy (m:=m) σ (smoothPeriodicProfile x δ)
  let H₀ := profileHomotopy (m:=m) σ (periodicContourProfile x)
  obtain ⟨ρ,hρ,B,hB,hT⟩ := bounded_section_tube (f:=f) σ hx h₂ (fun v hv a _ => h a v hv y hy)
  obtain ⟨L,hL,hL'⟩ := smoothContourProfile_uniform_deriv x
  let C := 2*|Real.pi/(Real.pi-endpointAngle x)|
  have hC : 0≤C := by dsimp [C]; positivity
  have hsm₁ : ∀ᶠ δ in 𝓝[>] (0:ℝ),δ<(Real.pi-endpointAngle x)/4 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith [(endpointAngle_range hx h₂).2]))
  have hsm₂ : ∀ᶠ δ in 𝓝[>] (0:ℝ),2*s*(C*δ)<ρ := by
    have hc : Continuous (fun δ : ℝ => 2*s*(C*δ)) := by fun_prop
    exact mem_nhdsWithin_of_mem_nhds (hc.continuousAt (Iio_mem_nhds (by simpa only [mul_zero] using hρ)))
  have good : ∀ᶠ δ in 𝓝[>] (0:ℝ), ContDiff ℝ 2 (smoothPeriodicProfile x δ) ∧
      (∀ r,|deriv (smoothPeriodicProfile x δ) r|≤L) ∧ (∀ v∈Icc 0 s,∀ a∈angularCube m,
        AnalyticAt ℂ f (H δ (Fin.cons v a)) ∧ ‖f (H δ (Fin.cons v a))‖≤B) := by
    filter_upwards [self_mem_nhdsWithin,hsm₁,hsm₂] with δ hδ hsmall hnear
    have hp : 0<δ := hδ
    refine ⟨smoothPeriodicProfile_smooth hx h₂ hp hsmall.le,fun r => ?_,?_⟩
    · rw [smoothPeriodicProfile_deriv hx h₂ hp hsmall.le]; exact hL' δ hp _
    intro v hv a ha
    apply hT v hv a ha
    rw [←profileHomotopy_physical]
    have hb := profileHomotopy_distance σ (Fin.cons v a) (mul_nonneg hC hp.le) (smoothPeriodicProfile_error hp x)
    have hvb : 2*|v| *(C*δ)≤2*s*(C*δ) := by
      rw [abs_of_nonneg hv.1]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv.2 (by norm_num)) (mul_nonneg hC hp.le)
    exact hb.trans (hvb.trans hnear.le)
  have hlim (v : ℝ) (hv : v∈Icc 0 s) : Tendsto (fun δ => ∫ a in angularCube m,spatialVolume f (H δ) v a) (𝓝[>] 0)
      (𝓝 (∫ a in angularCube m,spatialVolume f H₀ v a)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B*((Real.sqrt m)^m*(1+|v| *(L+L))^m))
    · filter_upwards [good] with δ hg
      exact (spatialVolume_continuousOn (profileHomotopy_smooth σ hg.1) (fun a ha => (hg.2.2 v hv a ha).1.differentiableAt)).aestronglyMeasurable (cube_compact m).measurableSet
    · filter_upwards [good] with δ hg
      filter_upwards [ae_restrict_mem (μ:=volume) (cube_compact m).measurableSet] with a ha
      rw [spatialVolume_eq_product,norm_mul]
      exact mul_le_mul (hg.2.2 v hv a ha).2 (smooth_jacobian_bound σ hg.1 hL.le hg.2.1 v a) (norm_nonneg _) hB.le
    · exact integrableOn_const (cube_compact m).measure_ne_top
    · filter_upwards [ae_restrict_of_ae (s:=angularCube m) (volume_approximation_ae_eventually hm σ x v f)] with a ha
      exact tendsto_const_nhds.congr' (ha.mono (fun _ e => e.symm))
  have he : (fun δ => ∫ a in angularCube m,spatialVolume f (H δ) t a)=ᶠ[𝓝[>] 0]
      (fun δ => ∫ a in angularCube m,spatialVolume f (H δ) 0 a) := by
    filter_upwards [good] with δ hg
    apply smooth_periodic_graph_stokes ht.1 (fun _ _ => (profileHomotopy_smooth σ hg.1).contDiffAt)
    · intro w hw
      obtain ⟨hvt,ha⟩ := cubical_time_space hw
      have heq : Fin.cons (w 0) (Fin.tail w)=w := Fin.cons_self_tail w
      rw [←heq]
      exact (hg.2.2 (w 0) ⟨hvt.1,hvt.2.trans ht.2⟩ (Fin.tail w) ha).1.differentiableAt
    · exact profileHomotopy_axis_period σ (smoothPeriodicProfile_periodic x δ)
    · exact sectionBulk_axis_period σ (energyHeight x y)
  exact tendsto_nhds_unique ((hlim t ht).congr' he) (hlim 0 ⟨le_rfl,hs.le⟩)

end
end LinIsing.ISO
