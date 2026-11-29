import IsingCommon.ISOChartPullback

/-! The O(|η|+Q) lower bound on D gives genuine joint holomorphy of the
complete fixed constrained angular form throughout the open upper side
near every (including off-diagonal) collision, with the original last
angle restored to its signed winding. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

theorem complex_collision_lift {n : ℕ} {σ : Sign} {x q : ℝ} (hx : 0<x) (h₂ : x<2)
    (hc : isCollision σ x n q) (L : ℂ) :
    ∀ᶠ u : ChartParam n in 𝓝 0, chartD σ x q L u≠0 →
      AnalyticAt ℂ (liftedBulkDensity σ) ((x:ℂ)+u.1,fun i => (q:ℂ)+L*u.2 i) := by
  obtain ⟨hψ,hψπ,hcos⟩ := interior_phase hx h₂ hc.1
  let P := fun (i : Fin n) (u : ChartParam n) => ((x:ℂ)+u.1,(q:ℂ)+L*u.2 i)
  let W := fun (i : Fin n) (u : ChartParam n) => (P i u).1-cos (P i u).2
  have hP (i : Fin n) : Continuous (P i) := by dsimp [P]; fun_prop
  have h₀ (i : Fin n) : W i 0 = (Real.cos (boundaryPhase x q):ℂ) := by simp [W,P,hcos]
  have hW (i : Fin n) : Tendsto (W i) (𝓝 0) (𝓝 (Real.cos (boundaryPhase x q):ℂ)) := by
    have hh : Continuous (W i) := by dsimp [W]; fun_prop (disch := exact hP _)
    exact h₀ i ▸ hh.continuousAt
  have hU₀ (i : Fin n) : P i 0∈transferDomain := by
    change AnalyticAt ℂ sheetRoot (W i 0)
    rw [h₀]; exact (upperRoot_analyticAt_angle hψ hψπ).congr (sheetRoot_at_oscillator hψ hψπ).symm
  have hU (i : Fin n) := (hP i).continuousAt (transferDomain_open.mem_nhds (hU₀ i))
  have hroot (i : Fin n) := (hW i).eventually (sheetRoot_at_oscillator hψ hψπ)
  obtain ⟨hA,hg⟩ := chartRoot_regular (n:=n) L hx h₂ hc.1
  have hp (i j : Fin n) : ∀ᶠ u : ChartParam n in 𝓝 0,1-chartRoots x q L u i*chartRoots x q L u j≠0 :=
    (continuousAt_const.sub ((hA i).continuousAt.mul (hA j).continuousAt)).eventually_ne (hg i j)
  filter_upwards [Filter.eventually_all.mpr hU,Filter.eventually_all.mpr hroot,Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hp i))] with u hU' hr hpair
  intro hz
  have he (i : Fin n) : transferAt (P i u)=chartRoots x q L u i := hr i
  apply liftedBulkDensity_analytic σ (fun i => hU' i)
  · intro i j
    change 1-transferAt (P i u)*transferAt (P j u)≠0
    rw [he,he]; exact hpair i j
  · change 1-signValue σ*∏ i,transferAt (P i u)≠0
    simpa only [he] using! hz

theorem independentAngles_zero {m : ℕ} : independentAngles (0 : Fin m → ℝ)=0 := by
  funext i
  change (realTangentMap (0 : Fin m → ℝ) : AnglesEuclidean (m+1)) i=0
  rw [show realTangentMap (0 : Fin m → ℝ)=0 from (realTangentLinearEquiv m).map_zero]; rfl

theorem positive_collision_section_germ {m : ℕ} {σ : Sign} {x q v : ℝ} (hx : 0<x) (h₂ : x<2)
    (hc : isCollision σ x (m+1) q) (hv : 0<v) :
    ∀ᶠ w : ℂ × (Fin m → ℝ) in 𝓝 0,0<w.1.im →
      AnalyticAt ℂ (sectionJoint σ) ((x:ℂ)+w.1,independentGraph σ x v (centerVector m q+w.2)) := by
  let L : ℂ := 1+(v:ℂ)*I
  let A := fun w : ℂ × (Fin m → ℝ) => (w.1,independentAngles w.2)
  let Z := fun w : ℂ × (Fin m → ℝ) => (w.1,complexTangent (independentAngles w.2))
  have ha : Continuous A := continuous_fst.prodMk ((independentAngles_continuous m).comp continuous_snd)
  have hz : Continuous Z := continuous_fst.prodMk ((complexAngles_continuous (m+1)).comp ((independentAngles_continuous m).comp continuous_snd))
  have ha₀ : A 0=0 := by simp [A,independentAngles_zero]
  have hz₀ : Z 0=0 := by
    apply Prod.ext
    · rfl
    · change complexTangent (independentAngles (0 : Fin m → ℝ))=0
      rw [independentAngles_zero]; funext i; simp [complexTangent]
  obtain ⟨c,hc',hD⟩ := physical_chart_denominator_gap (Nat.succ_pos m) hx h₂ hc hv
  have hΔ := (ha₀ ▸ ha.continuousAt : Tendsto A (𝓝 0) (𝓝 0)).eventually hD
  have hF := (hz₀ ▸ hz.continuousAt : Tendsto Z (𝓝 0) (𝓝 0)).eventually (complex_collision_lift hx h₂ hc L)
  have hQ : Continuous (fun w : ℂ × (Fin m → ℝ) => chartRadius q (centerVector m q+w.2)) :=
    (chartRadius_continuous q).comp (continuous_const.add continuous_snd)
  have hQ₀ : chartRadius q (centerVector m q+(0 : ℂ × (Fin m → ℝ)).2)<endpointAngle x-|q| := by
    simpa only [Prod.snd_zero,add_zero,chartRadius_center] using sub_pos.mpr hc.1
  obtain ⟨k,hk⟩ := constrained_grid_winding hc.2.1
  filter_upwards [hΔ,hF,hQ.continuousAt (Iio_mem_nhds hQ₀)] with w hd hf hnear
  intro him
  have hne : w.1≠0 := by intro he; rw [he] at him; exact (lt_irrefl _ him)
  have hgap := hd (independentAngles_sum w.2) him.le
  have hpos : 0<c*(‖w.1‖+tangentQ (independentAngles w.2)) := by rw [independentAngles_quadratic]; positivity
  have hfull := hf (norm_pos_iff.mp (hpos.trans_le hgap))
  have hperiod := bulk_analytic_int_periods σ (lastWinding k) hfull
  have hG := complete_chart_section hx h₂ hc hk hnear v
  have hsub : centerVector m q+w.2-centerVector m q=w.2 := by abel
  rw [hsub] at hG
  change AnalyticAt ℂ (liftedBulkDensity σ) (_,fun i => ((q:ℂ)+L*(independentAngles w.2 i:ℂ))+(lastWinding k i:ℂ)*(2*(Real.pi:ℂ))) at hperiod
  rw [←hG] at hperiod
  change AnalyticAt ℂ (fun u : ℂ × (Fin m → ℂ) => liftedBulkDensity σ (u.1,complexSection σ u.2)) _
  exact hperiod.comp₂ analyticAt_fst ((complexSection_analytic σ _).comp analyticAt_snd)

end
end LinIsing.ISO
