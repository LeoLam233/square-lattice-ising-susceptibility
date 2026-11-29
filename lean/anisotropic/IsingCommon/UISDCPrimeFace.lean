import IsingCommon.UISDCEdgeFrontier
import IsingCommon.UISDCPrimePhaseMesh

/-! An odd-prime phase moves along the actual face with B held fixed. -/
noncomputable section
namespace LinIsing.UISDC.RegularFace
open Set Filter Metric Real Complex
open scoped Topology

theorem prime_points_first_face {phase : Phase} {K : Coupling} (hK : K∈frontier (phaseDomain phase))
    (hx : (z K).re≠0) (hu : (w K).re≠0) (h₁ : F₁ K=0) (h₂ : F₂ K≠0) :
    ∃ e : ℝ,|e|=1 ∧ (∃ a : ℝ,|a|<1 ∧ represents K a e) ∧ ∀ U∈𝓝 K,∀ N : ℕ,∃ J∈U, ∃ q k : ℕ,
      N<q ∧ q.Prime ∧ Odd q ∧ 1≤k ∧ k≤(q-1)/2 ∧
      J∈frontier (phaseDomain phase) ∧ (z J).re≠0 ∧ (w J).re≠0 ∧ F₁ J=0 ∧ F₂ J≠0 ∧
      Frontier.ratioB J=Frontier.ratioB K ∧
      represents J (Real.cos (2*π*(k:ℝ)/q)) e := by
  obtain ⟨hS,_,_,hp,e,he,a,ha,hrep,_⟩ := regular_first_face K hx hu h₁ h₂
  have hB := noncollinear_on_first hx hu h₂ (abs_le.mp ha.le) he hrep
  obtain ⟨g,hg,hge,_,hA,hgK,r,hr,ht,H⟩ := physical_edge_coordinates hK hS hp he ha hB hrep
  let Y := fun b : ℝ => ((b:ℂ),Frontier.ratioB K)
  have y : Y a=g K := hgK.symm
  have ycont : Continuous Y := by dsimp [Y];fun_prop
  let f := fun b => g.symm (Y b)
  have fa : f a=K := by change g.symm (Y a)=K;rw [y,g.left_inv hg]
  have fc : ContinuousAt f a := by
    apply ContinuousAt.comp (f:=Y)
    · rw [y]; exact hA.continuousAt
    · exact ycont.continuousAt
  refine ⟨e,he,⟨a,ha,hrep⟩,?_⟩
  intro U hU N
  have hu' : ∀ᶠ b in 𝓝 a,f b∈U := fc (fa.symm ▸ hU)
  have huB : ∀ᶠ b in 𝓝 a,Y b∈ball (g K) r := ycont.continuousAt (y.symm ▸ ball_mem_nhds _ hr)
  have hh : ∀ᶠ J in 𝓝 K,(z J).re≠0 ∧ (w J).re≠0 ∧ F₂ J≠0 := by
    have c₁ : ContinuousAt (fun J=> (z J).re) K := by unfold z;fun_prop
    have c₂ : ContinuousAt (fun J=> (w J).re) K := by unfold w;fun_prop
    have c₃ : ContinuousAt F₂ K := by unfold F₂ z w;fun_prop
    exact (c₁.eventually_ne hx).and ((c₂.eventually_ne hu).and (c₃.eventually_ne h₂))
  have hstrict : ∀ᶠ b in 𝓝 a,b∈Ioo (-1:ℝ) 1 := isOpen_Ioo.mem_nhds (abs_lt.mp ha)
  have hcomp : ∀ᶠ b in 𝓝 a,(z (f b)).re≠0 ∧ (w (f b)).re≠0 ∧ F₂ (f b)≠0 := fc (fa.symm ▸ hh)
  have hgood := (hu'.and (huB.and hcomp)).and hstrict
  obtain ⟨d,hd,hdall⟩ := Metric.mem_nhds_iff.mp hgood
  obtain ⟨q,k,hN,hq,ho,hk,hk',hnear⟩ := prime_phase_mesh (abs_lt.mp ha) hd N
  let b := Real.cos (2*π*(k:ℝ)/q)
  have hb : b∈ball a d := by simpa only [mem_ball,Real.dist_eq] using hnear
  have hb' := (hdall hb).1
  have hY : Y b∈ball (g K) r := hb'.2.1
  have hge' : edgeChart e (f b)=Y b := (congrFun hge _).symm.trans (g.right_inv (ht hY))
  have hcf : f b∈frontier (phaseDomain phase) := (H _ hY).2.2.mpr ⟨rfl,(hdall hb).2⟩
  have hqrep : represents (f b) b e := by
    apply (chart_represents e _ _ (nonzero_amplitude hb'.2.2.1)).mpr
    rw [hge'];simp [Y]
  have hcc : (Frontier.ratioB (f b))=Frontier.ratioB K := congrArg Prod.snd hge'
  refine ⟨f b,hb'.1,q,k,hN,hq,ho,hk,hk',hcf,hb'.2.2.1,hb'.2.2.2.1,?_,hb'.2.2.2.2,hcc,hqrep⟩
  exact (first_factor_incidence _).mpr ⟨e,he,b,⟨neg_one_le_cos _,cos_le_one _⟩,hqrep⟩
end LinIsing.UISDC.RegularFace
