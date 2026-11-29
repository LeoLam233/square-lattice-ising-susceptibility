import IsingCommon.ISOContourGap

/-! Independent contour heights in the iterated site deformation.
The same upper energy y>0 keeps each possible endpoint pair in the
strict unit disk, even if either angular height has already reached
its endpoint. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology

theorem compact_parameter_neighborhood {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {K : Set X} (hK : IsCompact K) (o : Y) (P : X → Y → Prop)
    (h : ∀ x∈K, ∀ᶠ z : X × Y in 𝓝 (x,o), P z.1 z.2) :
    ∃ ρ>0, ∀ x∈K, ∀ y∈ball o ρ, P x y := by
  have ht : {z : X × Y | P z.1 z.2}∈(𝓝ˢ K) ×ˢ 𝓝 o :=
    hK.mem_nhdsSet_prod_of_forall (fun x hx => by rw [←nhds_prod_eq]; exact h x hx)
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp ht
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp hV
  exact ⟨ρ,hρ,fun x hx y hy => @hUV (x,y) ⟨subset_of_mem_nhdsSet hU hx,hball hy⟩⟩

abbrev MixedControl := ℝ × ℝ × ℝ
abbrev MixedPair := (GraphBase × GraphBase) × MixedControl

def mixedLeft (p : MixedPair) : PhaseParameters := (p.1.1,(p.2.1,p.2.2.2))
def mixedRight (p : MixedPair) : PhaseParameters := (p.1.2,(p.2.2.1,p.2.2.2))

theorem mixed_pair_near {p q : GraphBase} (hp : graphBaseAdmitted p) (hq : graphBaseAdmitted q) :
    ∀ᶠ t : MixedPair in 𝓝 ((p,q),(0,0,0)), 0≤t.2.1 → 0≤t.2.2.1 → 0<t.2.2.2 →
      AnalyticAt ℂ sheetRoot (graphSpectral (mixedLeft t)) ∧
      1-graphTransfer (mixedLeft t)*graphTransfer (mixedRight t)≠0 := by
  let o : MixedPair := ((p,q),(0,0,0))
  have hl : Continuous mixedLeft := by unfold mixedLeft; fun_prop
  have hr : Continuous mixedRight := by unfold mixedRight; fun_prop
  have h1 := (graph_transfer_continuous_zero p hp).comp_of_eq hl.continuousAt (show mixedLeft o=(p,(0,0)) from rfl)
  have h2 := (graph_transfer_continuous_zero q hq).comp_of_eq hr.continuousAt (show mixedRight o=(q,(0,0)) from rfl)
  have hsheet := (hl.tendsto o).eventually (graph_root_analytic_near hp)
  by_cases h : graphTransfer (mixedLeft o)*graphTransfer (mixedRight o)=1
  · change sheetRoot (graphSpectral (p,(0,0)))*sheetRoot (graphSpectral (q,(0,0)))=1 at h
    rw [graph_zero_spectral,graph_zero_spectral] at h
    obtain ⟨hA,hB⟩ := boundary_reciprocal_roots (w:=p.1-Real.cos p.2.2) (z:=q.1-Real.cos q.2.2)
      (by linarith [hp.1,Real.cos_le_one p.2.2]) (by linarith [hq.1,Real.cos_le_one q.2.2]) h
    have hL := (hl.tendsto o).eventually (graph_endpoint_inside hp hA)
    have hR := (hr.tendsto o).eventually (graph_endpoint_inside hq hB)
    filter_upwards [hL,hR] with t hL hR hv hs hy
    obtain ⟨hA,hB⟩ := hL hv hy.le (add_pos_of_nonneg_of_pos hv hy)
    have hC := (hR hs hy.le (add_pos_of_nonneg_of_pos hs hy)).2
    exact ⟨hA,reciprocal_gap_in_disk hB hC⟩
  · have hh := (h1.mul h2).eventually_ne h
    filter_upwards [hsheet,hh] with t hs hn hv _ hy
    exact ⟨hs hv hy.le (add_pos_of_nonneg_of_pos hv hy),fun he => hn (sub_eq_zero.mp he).symm⟩

theorem compact_mixed_graph {K : Set GraphBase} (hK : IsCompact K) (hA : ∀ p∈K, graphBaseAdmitted p) :
    ∃ ε>0, ∀ p∈K, ∀ q∈K, ∀ v∈Icc 0 ε, ∀ w∈Icc 0 ε, ∀ y∈Ioc 0 ε,
      AnalyticAt ℂ sheetRoot (graphSpectral (p,(v,y))) ∧
      1-graphTransfer (p,(v,y))*graphTransfer (q,(w,y))≠0 := by
  let P := fun s : GraphBase × GraphBase => fun z : MixedControl => 0≤z.1 → 0≤z.2.1 → 0<z.2.2 →
    AnalyticAt ℂ sheetRoot (graphSpectral (s.1,(z.1,z.2.2))) ∧
      1-graphTransfer (s.1,(z.1,z.2.2))*graphTransfer (s.2,(z.2.1,z.2.2))≠0
  obtain ⟨δ,hδ,hbox⟩ := compact_parameter_neighborhood (hK.prod hK) ((0,0,0):MixedControl) P
    (fun s hs => mixed_pair_near (hA s.1 hs.1) (hA s.2 hs.2))
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro p hp q hq v hv w hw y hy
  have hnear : (v,w,y)∈ball ((0,0,0):MixedControl) δ := by
    change dist (v,w,y) ((0,0,0):MixedControl)<δ
    simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff,abs_of_nonneg hv.1,abs_of_nonneg hw.1,abs_of_pos hy.1]
    exact ⟨hv.2.trans_lt (half_lt_self hδ),hw.2.trans_lt (half_lt_self hδ),hy.2.trans_lt (half_lt_self hδ)⟩
  exact hbox (p,q) ⟨hp,hq⟩ (v,w,y) hnear hv.1 hw.1 hy.1

end
end LinIsing.ISO
