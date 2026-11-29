import IsingCommon.UISDCLineEdgeChart
import IsingCommon.UISDCLineBoundary
import IsingCommon.UISDCLineInterior

/-! A neighboring real prime edge is on the actual boundary of the
specified one-complex-dimensional physical domain. -/
noncomputable section
namespace LinIsing.UISDC.Lines
open Set Filter Metric Complex RegularFace Targets
open scoped Topology

theorem oriented_line_continuous (r : ℝ) (sw : Bool) : Continuous (orientedLine r sw) :=
  (orient_continuous sw).comp (continuous_iff_continuousAt.mpr (fun t=>(slice_analytic r t).continuousAt))

theorem original_line_side {r : ℝ} (hr : 0<r) (sw : Bool) (phase : Phase) (t : ℂ) :
    t∈sliceRegion phase r ↔ orientedLine r sw t∈phaseDomain phase := by
  rw [←Profiles.exact_pullbacks hr]
  cases sw
  · rfl
  · exact (swap_phase phase (slice r t)).symm

theorem scalar_oriented_frontier {k : ℝ} (hk : k≠0) :
    frontier {z : ℂ | 0<k*z.im}={z | z.im=0} := by
  rcases lt_or_gt_of_ne hk with hk|hk
  · have h : {z : ℂ | 0<k*z.im}={z | z.im<0} :=
      Set.ext fun z=>⟨fun hz=>neg_of_mul_pos_right hz hk.le,fun hz=>mul_pos_of_neg_of_neg hk hz⟩
    rw [h,Complex.frontier_setOfPred_im_lt]
  · have h : {z : ℂ | 0<k*z.im}={z | 0<z.im} :=
      Set.ext fun _=>mul_pos_iff_of_pos_left hk
    rw [h,Complex.frontier_setOfPred_lt_im]

theorem scalar_side_frontier {D : Set ℂ} {f : ℂ→ℂ} {t v : ℂ} {k : ℝ}
    (hd : HasStrictDerivAt f v t) (hv : v≠0) (hk : k≠0)
    (hside : ∀ᶠ x in 𝓝 t,x∈D ↔ 0<k*(f x).im) :
    ∀ᶠ x in 𝓝 t,x∈frontier D ↔ (f x).im=0 := by
  let der := hd.hasStrictFDerivAt_equiv hv
  let g := der.toOpenPartialHomeomorph f
  have hgs : t∈g.source := der.mem_toOpenPartialHomeomorph_source
  obtain ⟨V,hV,hVo,ht⟩ := _root_.mem_nhds_iff.mp hside
  let g' := g.restr V
  have sg : g'.source=g.source∩V := g.restr_source' _ hVo
  have ht' : t∈g'.source := sg ▸ ⟨hgs,ht⟩
  have hI : g'.IsImage D {w : ℂ | 0<k*w.im} := fun x hx=>(hV ((sg ▸ hx).2)).symm
  filter_upwards [g'.open_source.mem_nhds ht'] with x hx
  have hs := hI.frontier hx
  rw [scalar_oriented_frontier hk] at hs
  exact hs.symm

theorem physical_slice_frontier_chart {r : ℝ} (hr : 0<r) (sw : Bool) {phase : Phase} {t : ℂ} {e a : ℝ}
    (hj : orientedLine r sw t∈frontier (phaseDomain phase)) (hS : S (orientedLine r sw t)≠0)
    (hp : p (orientedLine r sw t)^2≠1) (he : |e|=1) (ha : |a|<1)
    (hB : (Frontier.ratioB (orientedLine r sw t)).im≠0)
    (hrep : represents (orientedLine r sw t) a e) :
    ∀ᶠ u in 𝓝 t,(u∈sliceRegion phase r ↔
        0<e*(Frontier.ratioB (orientedLine r sw t)).im*(physicalLineEdge r sw e u).im) ∧
      (u∈frontier (sliceRegion phase r) ↔ (physicalLineEdge r sw e u).im=0) := by
  let J := orientedLine r sw
  let k := e*(Frontier.ratioB (J t)).im
  obtain ⟨g,ht,hg,_,_,_,R,hR,_,H⟩ := physical_edge_coordinates hj hS hp he ha hB hrep
  have cJ := (oriented_line_continuous r sw).continuousAt (x:=t)
  have ht₁ := cJ.preimage_mem_nhds (g.open_source.mem_nhds ht)
  have ht₂ := ((g.continuousAt ht).comp cJ).preimage_mem_nhds (ball_mem_nhds (g (J t)) hR)
  have hside : ∀ᶠ u in 𝓝 t,u∈sliceRegion phase r ↔ 0<k*(physicalLineEdge r sw e u).im := by
    filter_upwards [ht₁,ht₂] with u h₁ h₂
    have h := (H (g (J u)) h₂).2.1
    rw [g.left_inv h₁] at h
    rw [hg] at h
    exact (original_line_side hr sw phase u).trans h
  have hne : e≠0 := by rintro rfl;norm_num at he
  obtain ⟨_,hd,_,hn⟩ := physical_line_strict hr sw hS he ha hrep
  exact hside.and (scalar_side_frontier hd hn (mul_ne_zero hne hB) hside)

theorem prescribed_prime_boundary {r : ℝ} (hr : 0<r) (sw : Bool) {phase : Phase} {t : ℂ} {e a : ℝ}
    (hj : orientedLine r sw t∈frontier (phaseDomain phase)) (hS : S (orientedLine r sw t)≠0)
    (hp : p (orientedLine r sw t)^2≠1) (he : |e|=1) (ha : |a|<1)
    (hB : (Frontier.ratioB (orientedLine r sw t)).im≠0)
    (hrep : represents (orientedLine r sw t) a e) :
    ∀ U∈𝓝 t,∀ N : ℕ,∃ u∈U,u∈frontier (sliceRegion phase r) ∧
      ∃ q k : ℕ,N<q ∧ q.Prime ∧ Odd q ∧ 1≤k ∧ k≤(q-1)/2 ∧
      physicalLineEdge r sw e u=(Real.cos (2*Real.pi*(k:ℝ)/q):ℂ) := by
  intro U hU N
  have H := physical_slice_frontier_chart hr sw hj hS hp he ha hB hrep
  obtain ⟨u,hu,q,k,hq,hp',ho,hk₁,hk₂,heq⟩ :=
    same_line_prime_values hr sw hS he ha hrep _ (inter_mem hU H) N
  refine ⟨u,hu.1,hu.2.2.mpr ?_,q,k,hq,hp',ho,hk₁,hk₂,heq⟩
  rw [heq]
  exact Complex.ofReal_im _

end LinIsing.UISDC.Lines
