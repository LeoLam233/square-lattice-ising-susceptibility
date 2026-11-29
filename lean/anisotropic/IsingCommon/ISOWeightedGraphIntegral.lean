import IsingCommon.ISOParameterIntegral

/-! Holomorphic integration over a fixed real compact portion of a complex
graph, with an energy-independent measurable angular Jacobian or cutoff. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

theorem weighted_compact_graph_hasDerivAt {n d : ℕ} {T : Set (Fin n → ℝ)} (hT : IsCompact T)
    {J : (Fin n → ℝ) → (Fin d → ℂ)} (hJ : Continuous J) {B : (Fin n → ℝ) → ℂ}
    (hB : AEStronglyMeasurable B (volume.restrict T)) {L : ℝ} (hL : 0≤L)
    (hBa : ∀ᵐ a ∂volume.restrict T,‖B a‖≤L)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (G : ℂ × (Fin d → ℂ) → ℂ)
    (hG : ∀ E∈Ω,∀ a∈T,AnalyticAt ℂ G (E,J a)) {E : ℂ} (hE : E∈Ω) :
    HasDerivAt (fun z => ∫ a in T,B a*G (z,J a))
      (∫ a in T,B a*fderiv ℂ G (E,J a) ((1:ℂ),(0:Fin d → ℂ))) E := by
  let X := fun p : ℂ × (Fin n → ℝ) => (p.1,J p.2)
  let F := fun (z : ℂ) (r : Fin n → ℝ) => G (z,J r)
  let d := fun (z : ℂ) (r : Fin n → ℝ) => fderiv ℂ G (z,J r) ((1:ℂ),(0:Fin d → ℂ))
  have hX : Continuous X := continuous_fst.prodMk (hJ.comp continuous_snd)
  have hf {z : ℂ} (hz : z∈Ω) : ContinuousOn (F z) T := by
    intro r hr
    exact ((hG z hz r hr).continuousAt.comp (f:=fun r : Fin n → ℝ => (z,J r)) (continuous_const.prodMk hJ).continuousAt).continuousWithinAt
  have hdc (p : ℂ × (Fin n → ℝ)) (hz : p.1∈Ω) (hr : p.2∈T) : ContinuousAt (fun q : ℂ × (Fin n → ℝ) => d q.1 q.2) p :=
    ((hG p.1 hz p.2 hr).fderiv.continuousAt.comp (f:=X) hX.continuousAt).clm_apply continuousAt_const
  have hd {z : ℂ} (hz : z∈Ω) (r : Fin n → ℝ) (hr : r∈T) :
      HasDerivAt (fun e => B r*F e r) (B r*d z r) z := by
    have h := (hG z hz r hr).differentiableAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜:=ℂ) z (J r))
    exact h.hasDerivAt.const_mul (B r)
  obtain ⟨η,hη,hsub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hE)
  let K := closedBall E (η/2)
  have hK : K⊆Ω := (closedBall_subset_ball (half_lt_self hη)).trans hsub
  have hKn := closedBall_mem_nhds E (half_pos hη)
  have hKT : IsCompact (K ×ˢ T) := (isCompact_closedBall E (η/2)).prod hT
  obtain ⟨M,hM⟩ := hKT.bddAbove_image (f:=fun p => ‖d p.1 p.2‖)
    (fun p hp => (hdc p (hK hp.1) hp.2).norm.continuousWithinAt)
  let Fw := fun z r => B r*F z r
  let dw := fun z r => B r*d z r
  have hm : ∀ᶠ z in 𝓝 E, AEStronglyMeasurable (Fw z) (volume.restrict T) :=
    Filter.eventually_of_mem (hΩ.mem_nhds hE) (fun z hz => hB.mul ((hf hz).aestronglyMeasurable hT.measurableSet))
  have hfi : Integrable (Fw E) (volume.restrict T) := ((hf hE).integrableOn_compact hT).bdd_mul hB hBa
  have hde : ContinuousOn (d E) T := fun r hr =>
    ((hdc (E,r) hE hr).comp (f:=fun r : Fin n → ℝ => (E,r)) (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hbound : ∀ᵐ r ∂volume.restrict T, ∀ z∈K, ‖dw z r‖≤L*M := by
    filter_upwards [ae_restrict_mem (μ:=volume) hT.measurableSet,hBa] with r hr hb
    intro z hz; change ‖B r*d z r‖≤_
    rw [norm_mul]
    exact mul_le_mul hb (hM ⟨(z,r),⟨hz,hr⟩,rfl⟩) (norm_nonneg _)
      hL
  have hder : ∀ᵐ r ∂volume.restrict T, ∀ z∈K, HasDerivAt (fun e => Fw e r) (dw z r) z := by
    filter_upwards [ae_restrict_mem (μ:=volume) hT.measurableSet] with r hr
    exact fun z hz => hd (hK hz) r hr
  have hsum := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict T) (F:=Fw) (F':=dw)
    (bound:=fun _ => L*M) hKn hm hfi (hB.mul (hde.aestronglyMeasurable hT.measurableSet)) hbound (integrableOn_const hT.measure_ne_top) hder
  exact hsum.2


theorem analytic_weighted_compact_graph {n d : ℕ} {T : Set (Fin n → ℝ)} (hT : IsCompact T)
    {J : (Fin n → ℝ) → (Fin d → ℂ)} (hJ : Continuous J) {B : (Fin n → ℝ) → ℂ}
    (hB : AEStronglyMeasurable B (volume.restrict T)) {L : ℝ} (hL : 0≤L)
    (hBa : ∀ᵐ a ∂volume.restrict T,‖B a‖≤L)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (G : ℂ × (Fin d → ℂ) → ℂ)
    (hG : ∀ E∈Ω,∀ a∈T,AnalyticAt ℂ G (E,J a)) :
    AnalyticOnNhd ℂ (fun E => ∫ a in T,B a*G (E,J a)) Ω := by
  apply DifferentiableOn.analyticOnNhd _ hΩ
  intro E hE
  exact (weighted_compact_graph_hasDerivAt hT hJ hB hL hBa hΩ G hG hE).differentiableAt.differentiableWithinAt


end
end LinIsing.ISO
