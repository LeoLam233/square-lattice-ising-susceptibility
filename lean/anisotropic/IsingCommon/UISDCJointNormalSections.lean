import IsingCommon.UISDCSelectedCurves
import IsingCommon.UISDCPhysicalPathContinuation

/-! Analytic normal sections of the original physical face keep the
actual anisotropy fixed. Real values give nearby points of the same face. -/
namespace LinIsing.UISDC.PhysicalBoundary
noncomputable section
open Set Filter Metric Complex Targets RegularFace Negative.Transport
open scoped Topology ComplexConjugate
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem edge_orientation (s : Bool) (K : Coupling) : orient s K=transfer s K:=by cases s <;> rfl

theorem oriented_analytic (s : Bool) (K : Coupling) : AnalyticAt ℂ (orient s) K:=by
  cases s
  · exact analyticAt_id
  · exact analyticAt_snd.prod analyticAt_fst

theorem oriented_phase (s : Bool) (phase : Phase) (K : Coupling) : orient s K∈phaseDomain phase ↔ K∈phaseDomain phase:=by
  cases s <;> [rfl;exact swap_phase phase K]

theorem regular_normal_section {phase : Phase} {sw neg : Bool} {K : Coupling}
    (hK : K∈regularFace phase sw neg) :
    let a:=(edgeH sw neg K).re
    ∃ c : ℂ→Coupling,∃ κ : ℝ,κ≠0 ∧ c (a:ℂ)=K ∧ AnalyticAt ℂ c (a:ℂ) ∧
      ∀ᶠ z in 𝓝 (a:ℂ),edgeH sw neg (c z)=z ∧ (c z∈phaseDomain phase ↔ 0<κ*z.im) ∧
        (z.im=0→c z∈regularFace phase sw neg) := by
  intro a
  let J:=orient sw K
  let e:ℝ:=if neg then -1 else 1
  have he : |e|=1:=by cases neg <;> norm_num [e]
  have hcast : (e:ℂ)=Angular.kernelSign neg:=by cases neg <;> simp [e,Angular.kernelSign]
  have hs : S J≠0:=by rw [show J=transfer sw K from edge_orientation _ _];exact hK.2.1
  have ht : T J≠0:=by rw [show J=transfer sw K from edge_orientation _ _];exact hK.2.2.1
  have hB : (Frontier.ratioB J).im≠0:=by rw [show J=transfer sw K from edge_orientation _ _];exact hK.2.2.2.1
  have hfront := (orient_frontier sw phase K).mpr hK.1
  have hp (s : Bool) (k : Coupling) : p (orient s k)=p k:=by cases s <;> [rfl;exact mul_comm _ _]
  have hpi : p J^2≠1:=by rw [hp];exact hK.2.2.2.2.1
  have hh (k : Coupling) : (edgeChart e (orient sw k)).1=edgeH sw neg k:=by
    rw [edge_orientation]
    change Frontier.ratioC _-(e:ℂ)*Frontier.ratioB _=_
    rw [hcast]
    rfl
  have hv : (edgeChart e J).1=(a:ℂ):=by rw [hh];exact Complex.ext rfl (by simpa using hK.2.2.2.2.2.1)
  have hr : represents J a e:=(chart_represents e a e hs).mpr (by simpa only [sub_self,ofReal_zero,mul_zero,add_zero] using hv)
  have ha : a∈Ioo (-1:ℝ) 1:=hK.2.2.2.2.2.2
  obtain ⟨g,hg,hge,_,hA,hbase,R,hR,hT,H⟩:=physical_edge_coordinates hfront hs hpi he (abs_lt.mpr ha) hB hr
  let Y:=fun z : ℂ=>(z,Frontier.ratioB J)
  let W:=g.symm∘Y
  let c:=orient sw∘W
  have hY : Y (a:ℂ)=g J:=hbase.symm
  have hWA : AnalyticAt ℂ W (a:ℂ):=hA.comp_of_eq (analyticAt_id.prod analyticAt_const) hY
  have hW : W (a:ℂ)=J:=(congrArg g.symm hY).trans (g.left_inv hg)
  have hcA : AnalyticAt ℂ c (a:ℂ):=(oriented_analytic sw _).comp hWA
  have hc : c (a:ℂ)=K:=by simp only [c,Function.comp_apply,hW,J,orient_twice]
  have hOY (z : ℂ) : orient sw (c z)=W z:=orient_twice sw _
  have hYnear : ∀ᶠ z in 𝓝 (a:ℂ),Y z∈ball (g J) R:=
    (show Continuous Y from continuous_id.prodMk continuous_const).continuousAt (hY.symm ▸ ball_mem_nhds _ hR)
  obtain ⟨sA,tA,_⟩:=physical_coordinate_analytics J
  have hM := (((sA.comp_of_eq hWA hW).continuousAt.eventually_ne (hW.symm ▸ hs)).and
    ((tA.comp_of_eq hWA hW).continuousAt.eventually_ne (hW.symm ▸ ht))).and
    ((((Branches.product_analytic J).comp_of_eq hWA hW).pow 2).continuousAt.eventually_ne (hW.symm ▸ hpi))
  have hne : e≠0:=by cases neg <;> norm_num [e]
  refine ⟨c,e*(Frontier.ratioB J).im,mul_ne_zero hne hB,hc,hcA,?_⟩
  filter_upwards [hYnear,hM,continuous_re.continuousAt (by simpa only [ofReal_re] using isOpen_Ioo.mem_nhds ha : Ioo (-1:ℝ) 1∈𝓝 (a:ℂ).re)]
    with z hz hm hreal
  have geq : edgeChart e (W z)=Y z:=(congrFun hge _).symm.trans (g.right_inv (hT hz))
  have hzval : edgeH sw neg (c z)=z:=by rw [←hh,hOY];exact congrArg Prod.fst geq
  have hratio : Frontier.ratioB (W z)=Frontier.ratioB J:=congrArg Prod.snd geq
  obtain ⟨_,hside,hbd⟩:=H (Y z) hz
  refine ⟨hzval,(oriented_phase sw phase (W z)).trans hside,?_⟩
  intro h₀
  refine ⟨(orient_frontier sw phase _).mpr (hbd.mpr ⟨h₀,hreal⟩),?_,?_,?_,?_,?_,?_⟩
  · rw [←edge_orientation,hOY];exact hm.1.1
  · rw [←edge_orientation,hOY];exact hm.1.2
  · change (Frontier.ratioB (transfer sw (c z))).im≠0
    rw [←edge_orientation,hOY,hratio];exact hB
  · change p (orient sw (W z))^2≠1
    rw [hp];exact hm.2
  · rwa [hzval]
  · rwa [hzval]

theorem selected_face_dense (phase : Phase) (sw neg : Bool) :
    regularFace phase sw neg⊆closure {K∈regularFace phase sw neg | selectedPhase (edgeH sw neg K).re} := by
  intro K hK
  let a:=(edgeH sw neg K).re
  obtain ⟨c,κ,_,hc,ha,H⟩:=regular_normal_section hK
  have hreg : a∈Ioo (-1:ℝ) 1:=hK.2.2.2.2.2.2
  apply mem_closure_iff_nhds.mpr
  intro U hU
  have hφ : Tendsto (fun s : ℝ=>(s:ℂ)) (𝓝 a) (𝓝 (a:ℂ)):=continuous_ofReal.continuousAt
  have hnear:=hφ.eventually ((ha.continuousAt.eventually (hc.symm ▸ hU)).and H)
  obtain ⟨ε,hε,hm⟩:=Metric.mem_nhds_iff.mp hnear
  obtain ⟨q,k,_,hq,ho,hk,hk',hb⟩:=prime_phase_mesh hreg hε 0
  let b:=Real.cos (2*Real.pi*k/q)
  have hp : b∈ball a ε:=by simpa only [mem_ball,Real.dist_eq] using hb
  obtain ⟨hu,hval,_,hf⟩:=hm hp
  refine ⟨c b,hu,hf (ofReal_im b),q,k,hq,ho,hk,?_,?_⟩
  · have :=hq.two_le;omega
  · rw [hval];rfl

end
end LinIsing.UISDC.PhysicalBoundary
