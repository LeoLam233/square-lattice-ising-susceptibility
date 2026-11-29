import IsingCommon.UISDCChartSquare
import IsingCommon.UISDCWholeSpectrum

/-! Original 565–574. The full local side complementary to the actual
spectral parallelogram belongs to one and the same physical component. -/
noncomputable section
namespace LinIsing.UISDC.RegularFace
open Set Filter Metric Complex
open scoped Topology

theorem oriented_ball_preconnected (X : Coupling) (r k : ℝ) :
    IsPreconnected (ball X r ∩ {Y : Coupling | 0<k*Y.1.im}) := by
  have h : IsLinearMap ℝ (fun Y : Coupling => k*Y.1.im) := by
    constructor
    · intro u v
      change k*(u.1.im+v.1.im)=_
      ring
    · intro c u
      simp only [Prod.smul_fst,Complex.smul_im,smul_eq_mul]
      ring
  exact ((convex_ball X r).inter (convex_halfSpace_gt h 0)).isPreconnected

theorem phase_avoids_spectrum {phase : Phase} {K : Coupling} (h : K∈phaseDomain phase) : K∉spectrum := by
  have hC := WholeSpectrum.phase_component_at phase h
  exact connectedComponentIn_subset spectrumᶜ K (hC ▸ h)

theorem component_on_side {phase : Phase} {K : Coupling} (hK : K∈frontier (phaseDomain phase))
    (g : OpenPartialHomeomorph Coupling Coupling) (hg : K∈g.source) {k r : ℝ} (hr : 0<r)
    (ht : ball (g K) r⊆g.target)
    (hspec : ∀ X∈ball (g K) r,g.symm X∈spectrum ↔ k*X.1.im≤0) :
    ∀ X∈ball (g K) r,g.symm X∈phaseDomain phase ↔ 0<k*X.1.im := by
  let U := ball (g K) r ∩ {Y : Coupling | 0<k*Y.1.im}
  have hUC := (oriented_ball_preconnected (g K) r k).image g.symm
    (g.symm.continuousOn.mono (fun _ hy => ht hy.1))
  have hcomp : g.symm '' U ⊆ spectrumᶜ := by
    rintro _ ⟨Y,hY,rfl⟩
    exact fun h => (not_le_of_gt hY.2) ((hspec Y hY.1).mp h)
  have hn : g.source ∩ (g ⁻¹' ball (g K) r) ∈ 𝓝 K :=
    inter_mem (g.open_source.mem_nhds hg) (g.continuousAt hg (ball_mem_nhds _ hr))
  obtain ⟨J,hm,hJ⟩ := (mem_closure_iff_nhds.mp (frontier_subset_closure hK)) _ hn
  have hh : 0<k*(g J).1.im := by
    apply lt_of_not_ge
    intro bad
    exact phase_avoids_spectrum hJ ((g.left_inv hm.1) ▸ (hspec (g J) hm.2).mpr bad)
  have hJimage : J∈g.symm '' U := ⟨g J,⟨hm.2,hh⟩,g.left_inv hm.1⟩
  have hband := hUC.subset_connectedComponentIn hJimage hcomp
  rw [←WholeSpectrum.phase_component_at phase hJ] at hband
  intro X hX
  constructor
  · intro hD
    exact lt_of_not_ge fun hx => phase_avoids_spectrum hD ((hspec X hX).mpr hx)
  · exact fun hp => hband ⟨X,⟨hX,hp⟩,rfl⟩

theorem physical_edge_side {phase : Phase} {K : Coupling} {e a : ℝ}
    (hK : K∈frontier (phaseDomain phase)) (hS : S K≠0) (hp : p K^2≠1)
    (he : |e|=1) (ha : |a|<1) (hB : (Frontier.ratioB K).im≠0) (hrep : represents K a e) :
    ∃ g : OpenPartialHomeomorph Coupling Coupling, K∈g.source ∧
      (g : Coupling→Coupling)=edgeChart e ∧ AnalyticAt ℂ g K ∧ AnalyticAt ℂ g.symm (g K) ∧
      g K=((a:ℂ),Frontier.ratioB K) ∧ ∃ r>0,ball (g K) r⊆g.target ∧
      ∀ X∈ball (g K) r,
        (g.symm X∈spectrum ↔ e*(Frontier.ratioB K).im*X.1.im≤0) ∧
        (g.symm X∈phaseDomain phase ↔ 0<e*(Frontier.ratioB K).im*X.1.im) ∧
        freeCoordinate X∈Ioo (-1:ℝ) 1 := by
  obtain ⟨g,hg,hge,hgA,hiA⟩ := physical_edge_chart e hS hp
  have hgK : g K=((a:ℂ),Frontier.ratioB K) := (congrFun hge K).trans (chart_endpoint hS hrep)
  have htarget := g.open_target.mem_nhds (g.map_source hg)
  have hctrl := chart_control ha hB
  rw [←hgK] at hctrl
  have hcS : ContinuousAt S K := by unfold S z;fun_prop
  have hloc : ∀ᶠ Y in 𝓝 (g K), S (g.symm Y)≠0 := by
    have i : ContinuousAt (fun Y => S (g.symm Y)) (g K) :=
      (show ContinuousAt S (g.symm (g K)) from (g.left_inv hg).symm ▸ hcS).comp
        (g.symm.continuousAt (g.map_source hg))
    exact i.eventually_ne (by rwa [g.left_inv hg])
  have hnb : ∀ᶠ X in 𝓝 (g K),X∈g.target ∧ S (g.symm X)≠0 ∧
      (freeCoordinate X∈Ioo (-1:ℝ) 1 ∧ |displacement X|<1 ∧ 0<X.2.im*(Frontier.ratioB K).im) :=
    Filter.Eventually.and htarget (hloc.and hctrl)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hnb
  have ht : ball (g K) r⊆g.target := fun X hX => (hball hX).1
  have hs (X : Coupling) (hX : X∈ball (g K) r) :
      g.symm X∈spectrum ↔ e*(Frontier.ratioB K).im*X.1.im≤0 := by
    have hX' : edgeChart e (g.symm X)=X := (congrFun hge _).symm.trans (g.right_inv (ht hX))
    have hT := (hball hX).2
    rw [←hX'] at hT
    have hc := locally_flat_spectrum (B:=(Frontier.ratioB K).im) (hball hX).2.1 he hT.2
    rwa [hX'] at hc
  have hd := component_on_side hK g hg hr ht hs
  exact ⟨g,hg,hge,hgA,hiA,hgK,r,hr,ht,fun X hX=>⟨hs X hX,hd X hX,(hball hX).2.2.1⟩⟩
end LinIsing.UISDC.RegularFace
