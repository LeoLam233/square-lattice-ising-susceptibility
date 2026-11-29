import IsingCommon.ISOConstrainedGaps

/-! Away from the complete set of signed collision centers, the true bulk
denominator has a common strictly positive gap and the full physical
form is jointly holomorphic on a thickened fixed graph. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem constrainedGraph_continuous {n : ℕ} {x : ℝ} (hx : 0<x) (h₂ : x<2) (v : ℝ) :
    Continuous (constrainedGraph (n:=n) x v) := by
  have hF : Continuous (contourProfile x) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    exact (contourProfile_joint_continuousAt (r:=r) hx h₂).comp_of_eq (g:=fun t : ℝ × ℝ => contourProfile t.1 t.2)
      (f:=fun r : ℝ => (x,r)) (by fun_prop) rfl
  have hC := constrainedCenter_continuous hx h₂ n
  unfold constrainedGraph deformedAngle
  fun_prop (disch := assumption)

theorem compact_regular_bulk_tube {n : ℕ} (σ : Sign) {S : Set (ℂ × (Fin n → ℂ))} (hS : IsCompact S)
    (hF : ∀ p∈S, AnalyticAt ℂ (liftedBulkDensity σ) p ∧ ContinuousAt (liftedBulkDenominator σ) p ∧ liftedBulkDenominator σ p≠0) :
    ∃ ρ>0, ∃ d>0, ∀ p∈S, ∀ w, dist w p≤ρ →
      AnalyticAt ℂ (liftedBulkDensity σ) w ∧ d≤‖liftedBulkDenominator σ w‖ := by
  classical
  rcases S.eq_empty_or_nonempty with h|h
  · subst S; exact ⟨1,zero_lt_one,1,zero_lt_one,by simp⟩
  let g := fun z : ℂ × (Fin n → ℂ) => ‖liftedBulkDenominator σ z‖
  obtain ⟨p,hp,hmin⟩ := hS.exists_isMinOn h (f:=g) (fun z hz => (hF z hz).2.1.norm.continuousWithinAt)
  let d := g p/2
  have hgp : 0<g p := norm_pos_iff.mpr (hF p hp).2.2
  have hd : 0<d := half_pos hgp
  let V := {z : ℂ × (Fin n → ℂ) | AnalyticAt ℂ (liftedBulkDensity σ) z ∧ d<g z}
  have hsub : S⊆interior V := by
    intro z hz
    have hlt : d<g z := (half_lt_self hgp).trans_le (hmin hz)
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [(isOpen_analyticAt ℂ (liftedBulkDensity σ)).mem_nhds (hF z hz).1,
      continuousAt_const.eventually_lt (hF z hz).2.1.norm hlt] with w hw hgw
    exact ⟨hw,hgw⟩
  obtain ⟨ρ,hρ,hthick⟩ := hS.exists_cthickening_subset_open isOpen_interior hsub
  refine ⟨ρ,hρ,d,hd,?_⟩
  intro p hp w hw
  have hh : w∈V := interior_subset (hthick (mem_cthickening_of_dist_le w p ρ S hp hw))
  exact ⟨hh.1,hh.2.le⟩

theorem fixed_regular_constrained_graph {n : ℕ} (hn : 0<n) {σ : Sign} {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ, onGrid σ n θ → x≠1+Real.cos θ) :
    ∃ s>0, ∀ v∈Ioc 0 s, ∀ K : Set (Fin n → ℝ), IsCompact K → K⊆signedAngleCube σ n →
      (∀ r∈K, ∀ q, isCollision σ x n q → r≠fun _ => q) →
      ∃ ρ>0, ∃ d>0, ∀ r∈K, ∀ w : ℂ × (Fin n → ℂ), dist w ((x:ℂ),constrainedGraph x v r)≤ρ →
        AnalyticAt ℂ (liftedBulkDensity σ) w ∧ d≤‖liftedBulkDenominator σ w‖ := by
  obtain ⟨s,hs,h⟩ := physical_constrained_graph_factors hn hx h₂ hno
  obtain ⟨b,hb,hD⟩ := constrained_real_pole_locus hn hx h₂ hno
  refine ⟨min s b,lt_min hs hb,?_⟩
  intro v hv K hK hT hreg
  let f := fun r : Fin n → ℝ => ((x:ℂ),constrainedGraph x v r)
  have hS : IsCompact (f '' K) := hK.image (continuous_const.prodMk (constrainedGraph_continuous hx h₂ v))
  have hF (p : ℂ × (Fin n → ℂ)) (hp : p∈f '' K) :
      AnalyticAt ℂ (liftedBulkDensity σ) p ∧ ContinuousAt (liftedBulkDenominator σ) p ∧ liftedBulkDenominator σ p≠0 := by
    obtain ⟨r,hr,rfl⟩ := hp
    obtain ⟨hU,hP⟩ := h r (hT hr) v ⟨hv.1.le,hv.2.trans (min_le_left _ _)⟩ 0 ⟨le_rfl,hs.le⟩ (by simpa using hv.1)
    rw [energyHeight_zero] at hU hP
    have hnon : liftedBulkDenominator σ (f r)≠0 := by
      intro he
      obtain ⟨q,hq,he'⟩ := (hD v ⟨hv.1,hv.2.trans (min_le_right _ _)⟩ r (hT hr)).mp he
      exact hreg r hr q hq he'
    exact ⟨liftedBulkDensity_analytic σ hU hP hnon,(liftedBulkDenominator_analytic σ hU).continuousAt,hnon⟩
  obtain ⟨ρ,hρ,d,hd,hsafe⟩ := compact_regular_bulk_tube σ hS hF
  exact ⟨ρ,hρ,d,hd,fun r hr => hsafe _ ⟨r,hr,rfl⟩⟩

end
end LinIsing.ISO
