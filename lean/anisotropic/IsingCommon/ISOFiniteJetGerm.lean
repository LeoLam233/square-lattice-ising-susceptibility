import IsingCommon.ISOFiniteParticlePartition
import IsingCommon.ISOCutoffJetSplit

/-! Take all derivatives of the finite decomposition on the same ray.
The regular term has an unrestricted analytic germ across x, and each
remaining term is a genuine localized particle integral. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

theorem local_chart_window_analytic {m : ℕ} {σ : Sign} {x q ε : ℝ} (hx : 0<x) (h₂ : x<2) (hc : isCollision σ x (m+1) q) (he : 0<ε) :
    let L := 1+(ε:ℂ)*I
    ∀ᶠ R in 𝓝[>] (0:ℝ),∀ᶠ η : ℂ in 𝓝[openUpper] 0,AnalyticAt ℂ (localChartIntegral m σ x q L R) η := by
  let L : ℂ := 1+(ε:ℂ)*I
  obtain ⟨ρ,hρ,hR⟩ := near_chart_quotient_analytic hx h₂ hc he
  have hs : ∀ᶠ R in 𝓝[>] (0:ℝ),R<ρ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)
  filter_upwards [hs] with R hsmall
  let K := chartWindow m R
  let U := ball (0:ℂ) ρ ∩ openUpper
  let J := fun y : Fin m → ℝ => complexTangent (independentAngles y)
  let g := fun w : ChartParam (m+1) => chartB σ x q L w/chartD σ x q L w
  let b := fun y : Fin m → ℝ => (collisionCutoff 0 R y:ℂ)*(planeVandermonde (realTangentMap y):ℂ)
  have hJ : Continuous J := (complexAngles_continuous (m+1)).comp (independentAngles_continuous m)
  have hb : Continuous b := (continuous_ofReal.comp (collisionCutoff_smooth (d:=1) (m:=m) 0 R).continuous).mul
    (continuous_ofReal.comp (independentVandermonde_continuous m))
  have hK : IsCompact K := chartWindow_compact m R
  obtain ⟨B,hB⟩ := hK.bddAbove_image hb.norm.continuousOn
  have hBa : ∀ᵐ y ∂volume.restrict K,‖b y‖≤max 0 B := by
    filter_upwards [ae_restrict_mem (μ:=volume) hK.measurableSet] with y hy
    exact (hB ⟨y,hy,rfl⟩).trans (le_max_right _ _)
  have hG (z : ℂ) (hz : z∈U) (y : Fin m → ℝ) (hy : y∈K) : AnalyticAt ℂ g (z,J y) := by
    obtain ⟨a,b,c⟩ := hR z (by simpa only [mem_ball,dist_zero_right] using hz.1) hz.2 y
      (((norm_independent_le_plane y).trans (chartWindow_mem.mp hy)).trans_lt hsmall)
    exact a.div b c
  have hA := analytic_weighted_compact_graph hK hJ hb.aestronglyMeasurable (le_max_left 0 B) hBa (isOpen_ball.inter (isOpen_lt continuous_const continuous_im)) g hG
  have hne : U∈𝓝[openUpper] (0:ℂ) := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)) self_mem_nhdsWithin
  exact Filter.eventually_of_mem hne (fun z hz => hA z hz)

theorem upper_local_equality {f g : ℂ → ℂ} (he : ∀ᶠ η : ℂ in 𝓝 0,0<η.im → f η=g η) :
    ∀ᶠ η : ℂ in 𝓝[openUpper] 0,f=ᶠ[𝓝 η] g := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp he
  let U := ball (0:ℂ) r ∩ openUpper
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have h₀ : U∈𝓝[openUpper] (0:ℂ) := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
  filter_upwards [h₀] with η hη
  exact Filter.eventually_of_mem (hU.mem_nhds hη) (fun z hz => h hz.1 hz.2)

theorem bounded_analytic_ray {f : ℂ → ℂ} {x ε : ℝ} (he : 0<ε) (h : AnalyticAt ℂ f (x:ℂ)) (j : ℕ) :
    boundedOnRay (iteratedDeriv j f) x ε := by
  have hv : Tendsto (fun t : ℝ => ray x ε t) (𝓝[>] 0) (𝓝 (x:ℂ)) := (tilted_ray_upper he).mono_right nhdsWithin_le_nhds
  have hj (l : ℕ) : AnalyticAt ℂ (iteratedDeriv l f) (x:ℂ) := by
    induction l with
    | zero => simpa using h
    | succ l ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hl := (hj j).continuousAt.tendsto.comp hv
  refine ⟨‖iteratedDeriv j f (x:ℂ)‖+1,?_⟩
  exact (hl.norm.eventually_lt_const (by linarith)).mono (fun _ hh => hh.le)

def regularParticleRemainder (m : ℕ) (σ : Sign) (x ε R : ℝ) : ℂ → ℂ :=
  regularGraphIntegral σ x ε (angularCube m) (regularCutoff (collisionCenters σ x m) R)

theorem finite_particle_ray_formula {m : ℕ} (hm : 0<m) (σ : Sign) {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ,onGrid σ (m+1) θ → x≠1+Real.cos θ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ R in 𝓝[>] (0:ℝ),
      (∀ j,boundedOnRay (iteratedDeriv j (regularParticleRemainder m σ x ε R)) x ε) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ),∀ j,iteratedDeriv j (particleCoefficient σ (m+1)) (ray x ε t)=
        iteratedDeriv j (regularParticleRemainder m σ x ε R) (ray x ε t)+
        ∑ q∈collisionCenters σ x m,iteratedDeriv j (localChartIntegral m σ x q (1+(ε:ℂ)*I) R) ((1+(ε:ℂ)*I)^2*(t:ℂ)) := by
  obtain ⟨s,hs,hg⟩ := finite_particle_cutoff_germ hm σ hx h₂ hno
  obtain ⟨v,hv,hreg⟩ := physical_cutoff_complement hm σ hx h₂ hno
  have hsm : ∀ᶠ ε in 𝓝[>] (0:ℝ),ε<min s v := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hs hv))
  filter_upwards [hsm,self_mem_nhdsWithin] with ε hsmall he
  have hep : 0<ε := he
  let S := collisionCenters σ x m
  let L : ℂ := 1+(ε:ℂ)*I
  have hq (q : ℝ) (hq : q∈S) := local_chart_window_analytic hx h₂ (collisionCenters_mem.mp hq) hep
  filter_upwards [hg ε ⟨hep,(hsmall.trans_le (min_le_left _ _)).le⟩,hreg ε ⟨hep,(hsmall.trans_le (min_le_right _ _)).le⟩,
    (Filter.eventually_all_finset S).mpr hq] with R hpart hregular hpieces
  let reg := regularParticleRemainder m σ x ε R
  let f := particleCoefficient σ (m+1)
  let c := fun q => localChartIntegral m σ x q L R
  obtain ⟨r,hr,hreg'⟩ := hregular
  have hreg₀ : AnalyticAt ℂ reg (x:ℂ) := hreg' _ (mem_ball_self hr)
  refine ⟨bounded_analytic_ray hep hreg₀,?_⟩
  have he' : ∀ᶠ η : ℂ in 𝓝[openUpper] 0,(fun z => f ((x:ℂ)+z))=ᶠ[𝓝 η] (fun z => reg ((x:ℂ)+z)+∑ q∈S,c q z) := upper_local_equality hpart
  have ha := (Filter.eventually_all_finset S).mpr hpieces
  have hs : Tendsto (fun z : ℂ => (x:ℂ)+z) (𝓝[openUpper] 0) (𝓝 (x:ℂ)) := by
    have h := (continuous_const.add continuous_id : Continuous (fun z : ℂ => (x:ℂ)+z)).continuousAt (x:=0)
    change Tendsto _ _ (𝓝 ((x:ℂ)+0)) at h; rw [add_zero] at h; exact h.mono_left nhdsWithin_le_nhds
  have hb := hs.eventually hreg₀.eventually_analyticAt
  have hjet : ∀ᶠ η : ℂ in 𝓝[openUpper] 0,∀ j,iteratedDeriv j f ((x:ℂ)+η)=
      iteratedDeriv j reg ((x:ℂ)+η)+∑ q∈S,iteratedDeriv j (c q) η := by
    filter_upwards [he',ha,hb] with η hg ha hb
    intro j
    let g := fun z : ℂ => reg ((x:ℂ)+z)
    have hga : AnalyticAt ℂ g η := hb.comp (analyticAt_const.add analyticAt_id)
    have hca : AnalyticAt ℂ (fun z => ∑ q∈S,c q z) η := Finset.analyticAt_fun_sum _ (fun q hq => ha q hq)
    have h := (hg.iteratedDeriv_eq j).trans (iteratedDeriv_add hga.contDiffAt hca.contDiffAt)
    rw [iteratedDeriv_fun_sum (fun q hq => (ha q hq).contDiffAt)] at h
    simpa only [g,iteratedDeriv_comp_const_add] using h
  exact (tilted_offset_germ hep).eventually hjet

end
end LinIsing.ISO
