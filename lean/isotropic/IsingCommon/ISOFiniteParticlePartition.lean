import IsingCommon.ISOUpperChartGraph
import IsingCommon.ISOChartPieceIntegral

/-! The finite decomposition holds for the original normalized particle
function throughout its upper germ. Every cutoff is first integrated on
the full Haar torus and then translated to its true quadratic chart. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

theorem partition_of_graph_integrals {m : ℕ} (σ : Sign) (x v : ℝ) (E : ℂ) (S : Finset ℝ) (R : ℝ)
    (hF : IntegrableOn (spatialVolume (sectionBulk σ E) (profileHomotopy σ (periodicContourProfile x)) v) (angularCube m) volume) :
    constrainedGraphCoefficient (m:=m) σ x v E=regularGraphIntegral σ x v (angularCube m) (regularCutoff S R) E+
      ∑ q∈S,regularGraphIntegral σ x v (angularCube m) (collisionCutoff q R) E := by
  let F : (Fin m → ℝ) → ℂ := spatialVolume (sectionBulk σ E) (profileHomotopy σ (periodicContourProfile x)) v
  let w := fun (q : ℝ) (a : Fin m → ℝ) => (collisionCutoff q R a:ℂ)*F a
  have hI (q : ℝ) : IntegrableOn (w q) (angularCube m) volume := by
    apply hF.bdd_mul (c:=1) (continuous_ofReal.comp (collisionCutoff_smooth (d:=1) (m:=m) q R).continuous).aestronglyMeasurable
    exact Eventually.of_forall (fun a => by simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (collisionCutoff_range q R a).1] using (collisionCutoff_range q R a).2)
  have hsum : IntegrableOn (fun a => ∑ q∈S,w q a) (angularCube m) volume := integrable_finsetSum _ (fun q _ => hI q)
  have he (a : Fin m → ℝ) : (regularCutoff S R a:ℂ)*F a=F a-∑ q∈S,w q a := by
    simp only [regularCutoff,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_sum,w]; rw [←Finset.sum_mul]; ring
  change haarFactor (m+1)*(∫ a in angularCube m,F a)=haarFactor (m+1)*(∫ a in angularCube m,(regularCutoff S R a:ℂ)*F a)+
    ∑ q∈S,haarFactor (m+1)*(∫ a in angularCube m,w q a)
  simp only [he]
  rw [←Finset.mul_sum,←integral_finsetSum S (fun q _ => hI q),integral_sub hF hsum]; ring

theorem original_spatial_integrable {m : ℕ} (hm : 0<m) (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (v : ℝ) (E : ℂ) (h : ∀ a∈angularCube m,AnalyticAt ℂ (sectionJoint σ) (E,independentGraph σ x v a)) :
    IntegrableOn (spatialVolume (sectionBulk σ E) (profileHomotopy σ (periodicContourProfile x)) v) (angularCube m) volume := by
  let J := fun a : Fin m → ℝ => independentGraph σ x v a
  have hJ : Continuous J := (independent_graph_continuous σ hx h₂).comp (continuous_const.prodMk continuous_id)
  have hC : ContinuousOn (fun a => sectionJoint σ (E,J a)) (angularCube m) := fun a ha =>
    ((h a ha).continuousAt.comp (f:=fun b => (E,J b)) (continuous_const.prodMk hJ).continuousAt).continuousWithinAt
  obtain ⟨M,_,hM⟩ := originalGraphJacobian_ae_bound hm σ hx h₂ v
  have hi := (hC.integrableOn_compact (cube_compact m)).bdd_mul (originalGraphJacobian_measurable σ x v).aestronglyMeasurable
    (ae_restrict_of_ae (s:=angularCube m) hM)
  apply hi.congr
  exact Eventually.of_forall (fun a => by rw [spatialVolume_eq_product,profileHomotopy_physical,mul_comm]; rfl)

theorem finite_particle_cutoff_germ {m : ℕ} (hm : 0<m) (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ,onGrid σ (m+1) θ → x≠1+Real.cos θ) :
    ∃ s>0,∀ v∈Ioc 0 s,∀ᶠ R in 𝓝[>] (0:ℝ),∀ᶠ η : ℂ in 𝓝 0,0<η.im →
      particleCoefficient σ (m+1) ((x:ℂ)+η)=
        regularGraphIntegral σ x v (angularCube m) (regularCutoff (collisionCenters σ x m) R) ((x:ℂ)+η)+
        ∑ q∈collisionCenters σ x m,localChartIntegral m σ x q (1+(v:ℂ)*I) R η := by
  obtain ⟨s,hs,hg⟩ := physical_fixed_graph_germ hm σ hx h₂ hno
  obtain ⟨u,hu,hf⟩ := physical_fixed_graph_upper_tube σ hx h₂ hno
  refine ⟨min s u,lt_min hs hu,?_⟩
  intro v hv
  let S := collisionCenters σ x m
  obtain ⟨ρ,hρ,_,hid⟩ := hg v ⟨hv.1,hv.2.trans (min_le_left _ _)⟩
  obtain ⟨δ,hδ,hJ⟩ := hf v ⟨hv.1,hv.2.trans (min_le_right _ _)⟩
  have hq (q : ℝ) (hq : q∈S) := finite_chart_piece_identity hx h₂ (collisionCenters_mem.mp hq) v
  filter_upwards [(Filter.eventually_all_finset S).mpr hq] with R hR
  have he (q : ℝ) (hh : q∈S) : ∀ᶠ η : ℂ in 𝓝 0,
      regularGraphIntegral σ x v (angularCube m) (collisionCutoff q R) ((x:ℂ)+η)=localChartIntegral m σ x q (1+(v:ℂ)*I) R η := by
    obtain ⟨r,hr,h⟩ := hR q hh
    exact Filter.eventually_of_mem (ball_mem_nhds _ hr) h
  filter_upwards [(Filter.eventually_all_finset S).mpr he,ball_mem_nhds (0:ℂ) (lt_min hρ hδ)] with η hp hball
  intro him
  have hh : dist ((x:ℂ)+η) (x:ℂ)<min ρ δ := by
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hball
  have hU : (x:ℂ)+η∈openUpper := by change 0<((x:ℂ)+η).im; simpa only [Complex.add_im,Complex.ofReal_im,zero_add] using him
  have hG := hid (show (x:ℂ)+η∈ball (x:ℂ) ρ ∩ openUpper from ⟨hh.trans_le (min_le_left _ _),hU⟩)
  rw [←hG,partition_of_graph_integrals σ x v _ S R (original_spatial_integrable hm σ hx h₂ v _ (fun a ha => hJ a ha _ ⟨hh.trans_le (min_le_right _ _),hU⟩))]
  exact congrArg (_+·) (Finset.sum_congr rfl hp)

end
end LinIsing.ISO
