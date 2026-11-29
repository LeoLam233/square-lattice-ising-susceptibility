import IsingCommon.ISOPhysicalSiteContour

/-! Differentiate the actual fixed graph cubature in a uniform
complex energy disk. The corner values of the Jacobian are handled
as a bounded measurable weight. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

theorem analytic_graph_cubature {n : ℕ} {x c v : ℝ} (hx : 0<x) (h2 : x<2)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (G : ℂ × (Fin n → ℂ) → ℂ)
    (hG : ∀ E∈Ω, ∀ r∈angularCube n, AnalyticAt ℂ G (E,graphAngles x c v r)) :
    AnalyticOnNhd ℂ (fun E => graphCubature x c v (fun z : Fin n → ℂ => G (E,z))) Ω := by
  apply DifferentiableOn.analyticOnNhd _ hΩ
  intro E hE
  let T := angularCube n
  let J := graphAngles (n:=n) x c v
  let B := graphJacobian (n:=n) x v
  let X := fun p : ℂ × (Fin n → ℝ) => (p.1,J p.2)
  let F := fun (z : ℂ) (r : Fin n → ℝ) => G (z,J r)
  let d := fun (z : ℂ) (r : Fin n → ℝ) => fderiv ℂ G (z,J r) ((1:ℂ),(0:Fin n → ℂ))
  have hJ := graphAngles_continuous n c v hx h2
  have hB : AEStronglyMeasurable B (volume.restrict T) := (graphJacobian_measurable n x v).aestronglyMeasurable
  have hX : Continuous X := continuous_fst.prodMk (hJ.comp continuous_snd)
  have hT := cube_compact n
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
  let L := (max ‖pieceX (outerProfileSlope x) v‖ ‖pieceX 1 v‖)^n
  let Fw := fun z r => B r*F z r
  let dw := fun z r => B r*d z r
  have hm : ∀ᶠ z in 𝓝 E, AEStronglyMeasurable (Fw z) (volume.restrict T) :=
    Filter.eventually_of_mem (hΩ.mem_nhds hE) (fun z hz => hB.mul ((hf hz).aestronglyMeasurable hT.measurableSet))
  have hfi : Integrable (Fw E) (volume.restrict T) := ((hf hE).integrableOn_compact hT).bdd_mul hB (Eventually.of_forall (graphJacobian_bound x v))
  have hde : ContinuousOn (d E) T := fun r hr =>
    ((hdc (E,r) hE hr).comp (f:=fun r : Fin n → ℝ => (E,r)) (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hbound : ∀ᵐ r ∂volume.restrict T, ∀ z∈K, ‖dw z r‖≤L*M := by
    filter_upwards [ae_restrict_mem (μ:=volume) hT.measurableSet] with r hr
    intro z hz; change ‖B r*d z r‖≤_
    rw [norm_mul]
    exact mul_le_mul (graphJacobian_bound x v r) (hM ⟨(z,r),⟨hz,hr⟩,rfl⟩) (norm_nonneg _)
      (by dsimp [L]; positivity)
  have hder : ∀ᵐ r ∂volume.restrict T, ∀ z∈K, HasDerivAt (fun e => Fw e r) (dw z r) z := by
    filter_upwards [ae_restrict_mem (μ:=volume) hT.measurableSet] with r hr
    exact fun z hz => hd (hK hz) r hr
  have hsum := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict T) (F:=Fw) (F':=dw)
    (bound:=fun _ => L*M) hKn hm hfi (hB.mul (hde.aestronglyMeasurable hT.measurableSet)) hbound (integrableOn_const hT.measure_ne_top) hder
  exact hsum.2.differentiableAt.differentiableWithinAt

theorem fixed_site_disk_from_gap {a b x c v ρ d : ℝ} (ha : 0<a) (hb : b<2)
    (hx : x∈Icc a b) (hc : c∈Icc (-Real.arccos (x/2)) 0) (hd : 0<d)
    (hG : ∀ p∈siteGraphFamily a b, ∀ q∈siteGraphFamily a b, ∀ z w : ℂ × ℂ,
        dist z (graphEnergyAngle v p)≤ρ → dist w (graphEnergyAngle v q)≤ρ →
        z∈transferDomain ∧ d≤‖1-(transferAt z)^2‖ ∧ d≤‖1-transferAt z*transferAt w‖) (n A B : ℕ) :
    AnalyticOnNhd ℂ (siteGraphCoefficient n A B x c v) (ball (x:ℂ) ρ) := by
  have hJ (E : ℂ) (hE : E∈ball (x:ℂ) ρ) (r : Fin n → ℝ) (hr : r∈angularCube n) :
      AnalyticAt ℂ (siteLiftDensity A B) (E,graphAngles x c v r) := by
    let P := fun i : Fin n => (x,c,r i)
    let Z := fun i : Fin n => (E,graphAngles x c v r i)
    have hs (i : Fin n) : P i∈siteGraphFamily a b := ⟨((x,c),r i),⟨⟨hx,hc⟩,hr i (mem_univ _)⟩,rfl⟩
    have hdist (i : Fin n) : dist (Z i) (graphEnergyAngle v (P i))≤ρ := by
      simpa [Z,P,graphEnergyAngle,graphAngles,Prod.dist_eq] using hE.le
    have hg (i j : Fin n) := hG _ (hs i) _ (hs j) _ _ (hdist i) (hdist j)
    exact siteLiftDensity_analytic A B (fun i => (hg i i).1) (fun i j => norm_pos_iff.mp (hd.trans_le (hg i j).2.2))
  intro E hE
  exact analyticAt_const.mul (analytic_graph_cubature (ha.trans_le hx.1) (hx.2.trans_lt hb) isOpen_ball (siteLiftDensity A B) hJ E hE)

end
end LinIsing.ISO
