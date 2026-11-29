import IsingCommon.UISDCFlatPhysicalSide
import Mathlib.Analysis.Complex.ReImTopology

noncomputable section
namespace LinIsing.UISDC.RegularFace
open Set Filter Metric Complex
open scoped Topology

theorem oriented_frontier {k : ℝ} (hk : k≠0) :
    frontier {Y : Coupling | 0<k*Y.1.im}={Y | Y.1.im=0} := by
  rcases lt_or_gt_of_ne hk with hk|hk
  · have eq : {Y : Coupling | 0<k*Y.1.im}=Prod.fst ⁻¹' {z : ℂ | z.im<0} := by
      ext Y
      exact ⟨fun h=>neg_of_mul_pos_right h hk.le,fun h=>mul_pos_of_neg_of_neg hk h⟩
    rw [eq,←isOpenMap_fst.preimage_frontier_eq_frontier_preimage continuous_fst,Complex.frontier_setOfPred_im_lt]
    rfl
  · have eq : {Y : Coupling | 0<k*Y.1.im}=Prod.fst ⁻¹' {z : ℂ | 0<z.im} := by
      ext Y
      exact mul_pos_iff_of_pos_left hk
    rw [eq,←isOpenMap_fst.preimage_frontier_eq_frontier_preimage continuous_fst,Complex.frontier_setOfPred_lt_im]
    rfl

theorem edge_frontier_on_ball {g : OpenPartialHomeomorph Coupling Coupling} {K : Coupling}
    {r k : ℝ} (hk : k≠0) (ht : ball (g K) r⊆g.target) {phase : Phase}
    (hside : ∀ X∈ball (g K) r,g.symm X∈phaseDomain phase ↔ 0<k*X.1.im) :
    ∀ X∈ball (g K) r,g.symm X∈frontier (phaseDomain phase) ↔ X.1.im=0 := by
  let f := g.symm.restr (ball (g K) r)
  have hf : f.source=g.target ∩ ball (g K) r := g.symm.restr_source' _ isOpen_ball
  have hi : f.IsImage {X : Coupling | 0<k*X.1.im} (phaseDomain phase) := by
    intro X hX
    exact hside X ((hf ▸ hX).2)
  intro X hx
  have hg : X∈f.source := hf.symm ▸ ⟨ht hx,hx⟩
  have hh := hi.frontier hg
  rw [oriented_frontier hk] at hh
  exact hh

theorem physical_edge_coordinates {phase : Phase} {K : Coupling} {e a : ℝ}
    (hK : K∈frontier (phaseDomain phase)) (hS : S K≠0) (hp : p K^2≠1)
    (he : |e|=1) (ha : |a|<1) (hB : (Frontier.ratioB K).im≠0) (hrep : represents K a e) :
    ∃ g : OpenPartialHomeomorph Coupling Coupling, K∈g.source ∧
      (g : Coupling→Coupling)=edgeChart e ∧ AnalyticAt ℂ g K ∧ AnalyticAt ℂ g.symm (g K) ∧
      g K=((a:ℂ),Frontier.ratioB K) ∧ ∃ r>0,ball (g K) r⊆g.target ∧
      ∀ X∈ball (g K) r,
        (g.symm X∈spectrum ↔ e*(Frontier.ratioB K).im*X.1.im≤0) ∧
        (g.symm X∈phaseDomain phase ↔ 0<e*(Frontier.ratioB K).im*X.1.im) ∧
        (g.symm X∈frontier (phaseDomain phase) ↔ X.1.im=0 ∧ X.1.re∈Ioo (-1:ℝ) 1) := by
  obtain ⟨g,hg,hge,hA,hi,hgK,r,hr,ht,H⟩ := physical_edge_side hK hS hp he ha hB hrep
  have he' : e≠0 := fun h => by simp [h] at he
  have F := edge_frontier_on_ball (mul_ne_zero he' hB) ht (fun X hx=>(H X hx).2.1)
  refine ⟨g,hg,hge,hA,hi,hgK,r,hr,ht,?_⟩
  intro X hX
  refine ⟨(H X hX).1,(H X hX).2.1,?_⟩
  rw [F X hX]
  refine ⟨fun h=>⟨h,?_⟩,And.left⟩
  simpa [freeCoordinate,displacement,h] using (H X hX).2.2
end LinIsing.UISDC.RegularFace
