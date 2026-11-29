import IsingCommon.UISDCJointNormalSections
import IsingCommon.UISDCLocalUniformJetBound

/-! Restore the joint frontier, including exceptional strata, and exclude
the first exit of an unramified analytic continuation. -/
namespace LinIsing.UISDC.PhysicalBoundary
noncomputable section
open Set Filter Metric Complex Targets RegularFace
open scoped Topology
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem extension_on_flat_preimage {a κ : ℝ} (hκ : κ≠0) {D : Set ℂ} {f G : ℂ→ℂ}
    (hG : AnalyticAt ℂ G (a:ℂ)) (hs : ∀ᶠ z in 𝓝 (a:ℂ),z∈D ↔ 0<κ*z.im)
    (he : ∀ᶠ z in 𝓝 (a:ℂ),z∈D→G z=f z) : Extends D f (a:ℂ) := by
  obtain ⟨r,hr,H⟩:=Metric.mem_nhds_iff.mp (hG.eventually_analyticAt.and (hs.and he))
  let U:=ball (a:ℂ) r
  let S:=D∩U
  have eqS : S=U∩{z : ℂ | 0<κ*z.im} := by
    ext z
    constructor
    · rintro ⟨hd,hu⟩;exact ⟨hu,(H hu).2.1.mp hd⟩
    · rintro ⟨hu,hd⟩;exact ⟨(H hu).2.1.mpr hd,hu⟩
  have hS : IsPreconnected S := by
    rw [eqS]
    have lin : IsLinearMap ℝ (fun z : ℂ=>κ*z.im):=by
      constructor
      · intro x y;simp [mul_add]
      · intro c x;simp;ring
    exact ((convex_ball (a:ℂ) r).inter (convex_halfSpace_gt lin 0)).isPreconnected
  let w:=fun s : ℝ=>(a:ℂ)+((s*κ:ℝ):ℂ)*I
  have hw : Tendsto w (𝓝[>] 0) (𝓝 (a:ℂ)):=by
    simpa [w] using ((show ContinuousAt w 0 by dsimp [w];fun_prop).tendsto.mono_left nhdsWithin_le_nhds)
  have hnear : ∀ᶠ s in 𝓝[>] (0:ℝ),w s∈S := by
    filter_upwards [hw.eventually (ball_mem_nhds _ hr),self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s hu hpos
    rw [eqS]
    refine ⟨hu,?_⟩
    change 0<κ*(w s).im
    simp only [w,add_im,ofReal_im,zero_add,mul_im,ofReal_re,I_im,mul_one,zero_mul,add_zero]
    nlinarith [mul_pos hpos (sq_pos_of_ne_zero hκ)]
  obtain ⟨s,hs'⟩:=hnear.exists
  have hc : connectedComponentIn (D∩U) (w s)=S:=hS.connectedComponentIn hs'
  refine ⟨U,isOpen_ball,mem_ball_self hr,G,fun z hz=>(H hz).1.differentiableAt.differentiableWithinAt,w s,hs',?_,?_⟩
  · rw [hc];exact mem_closure_of_tendsto hw hnear
  · rw [hc];exact fun z hz=>(H hz.2).2.2 hz.1

theorem joint_selected_obstruction {phase : Phase} {sw neg : Bool} {K : Coupling}
    (hf : K∈regularFace phase sw neg) (hs : selectedPhase (edgeH sw neg K).re) :
    ¬Extends (phaseDomain phase) (susceptibility phase) K := by
  let a:=(edgeH sw neg K).re
  obtain ⟨c,κ,hκ,hc,ha,H⟩:=regular_normal_section hf
  have hi : edgeH sw neg∘c=ᶠ[𝓝 (a:ℂ)]id:=H.mono (fun _ h=>h.1)
  have hd : deriv (edgeH sw neg∘c) (a:ℂ)≠0:=by rw [hi.deriv_eq,deriv_id];exact one_ne_zero
  have hX:=selected_curve_obstruction hf hs hc ha hd
  intro ext
  obtain ⟨U,hU,hu,G,hG,hEq⟩:=Components.extension_full_side (Components.joint_components phase) hf.1 ext
  have hn : ∀ᶠ z in 𝓝 (a:ℂ),c z∈U:=ha.continuousAt (hc.symm ▸ hU.mem_nhds hu)
  have hA : AnalyticAt ℂ (G ∘ c) (a:ℂ) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [hn,ha.eventually_analyticAt] with z hz haz
    exact (hG.differentiableAt (hU.mem_nhds hz)).comp z haz.differentiableAt
  apply hX
  apply extension_on_flat_preimage hκ hA (H.mono (fun _ h=>h.2.1))
  exact hn.mono (fun z hU hphys=>hEq ⟨hphys,hU⟩)

def allSelected (phase : Phase) : Set Coupling :=
  {K | ∃ sw neg : Bool,K∈regularFace phase sw neg ∧ selectedPhase (edgeH sw neg K).re}

theorem regular_in_a_face {phase : Phase} {K : Coupling} (hK : K∈frontier (phaseDomain phase))
    (hreg : regularPoint K) : ∃ sw neg : Bool,K∈regularFace phase sw neg := by
  obtain ⟨_,_,_,hp,sw,e,a,he,ha,hrep,_,_,_⟩:=(manuscript_regular_faces phase).2 K hK hreg
  let J:=orient sw K
  have hreg' :=FixedJets.orient_regular sw hreg
  obtain ⟨hS,hT,hArea,_⟩:=structure_of_regular hreg'
  have hB : (Frontier.ratioB J).im≠0:=by rw [physical_area J hS] at hArea;exact right_ne_zero_of_mul hArea
  let neg:Bool:=decide (e= -1)
  have hes : e=1 ∨ e= -1:=by rcases abs_choice e with H|H <;> [left;right] <;> linarith
  have hE : (if neg then -1 else 1 : ℂ)=(e:ℂ):=by rcases hes with rfl|rfl <;> norm_num [neg]
  have hv : edgeH sw neg K=(a:ℂ) := by
    have hd:=congrArg Prod.fst (chart_endpoint hS hrep)
    change (edgeChart e J).1=(a:ℂ) at hd
    change Frontier.ratioC (transfer sw K)-(if neg then -1 else 1:ℂ)*Frontier.ratioB (transfer sw K)=_
    rw [←edge_orientation,hE]
    exact hd
  refine ⟨sw,neg,hK,?_,?_,?_,hp,?_,?_⟩
  · rw [←edge_orientation];exact hS
  · rw [←edge_orientation];exact hT
  · change (Frontier.ratioB (transfer sw K)).im≠0
    rw [←edge_orientation];exact hB
  · rw [hv,ofReal_im]
  · rw [hv,ofReal_re];exact abs_lt.mp ha

theorem full_joint_obstruction (phase : Phase) : naturalBoundary (phaseDomain phase) (susceptibility phase) := by
  apply Components.joint_dense_obstructions phase (S:=allSelected phase)
  · rintro K ⟨sw,neg,hK,_⟩;exact hK.1
  · apply (manuscript_regular_faces phase).1.trans
    apply closure_minimal _ isClosed_closure
    rintro K ⟨hfr,hreg⟩
    obtain ⟨sw,neg,h⟩:=regular_in_a_face hfr hreg
    have sub : {J∈regularFace phase sw neg | selectedPhase (edgeH sw neg J).re} ⊆ allSelected phase :=
      fun J hm=>⟨sw,neg,hm⟩
    exact closure_mono sub (selected_face_dense phase sw neg h)
  · rintro K ⟨sw,neg,hK,hs⟩;exact joint_selected_obstruction hK hs

theorem manuscript_joint_boundary : jointBoundaryTarget := by
  refine ⟨?_,Noncollinear.manuscript_positive_even_periods,Noncollinear.manuscript_noncollinear_budget,Negative.physical_negative_indicator⟩
  intro phase
  have hB:=full_joint_obstruction phase
  have hopen : IsOpen (phaseDomain phase):=by cases phase <;> [exact DomainTopology.high_open;exact DomainTopology.low_open]
  refine ⟨hB,Components.no_unramified_first_exit hopen (InteriorSite.susceptibility_differentiable phase)
    (Components.joint_components phase) hB,?_⟩
  intro sw neg
  exact ⟨selected_face_dense phase sw neg,fun _ h _ _ he ha hd=>selected_curve_obstruction h.1 h.2 he ha hd⟩

end
end LinIsing.UISDC.PhysicalBoundary
