import IsingCommon.UISDCPhysicalUpperObstruction
import IsingCommon.UISDCUnequalRegularArc

/-! The physical component and its accumulating germs are preserved under
complex conjugation and exchange of the two transfer axes. -/
namespace LinIsing.UISDC.PhysicalBoundary
noncomputable section
open Set Filter Complex Targets EdgeSymmetry
open scoped Topology ComplexConjugate
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem extends_of_eqOn {D : Set ℂ} {f g : ℂ→ℂ} {t : ℂ} (he : EqOn f g D)
    (h : Extends D f t) : Extends D g t := by
  obtain ⟨U,ho,ht,G,hG,v,hv,hcl,hE⟩:=h
  exact ⟨U,ho,ht,G,hG,v,hv,hcl,hE.trans (he.mono ((connectedComponentIn_subset _ _).trans inter_subset_left))⟩

theorem reflected_extension {D : Set ℂ} {f : ℂ→ℂ} {t : ℂ} (h : Extends D f t) :
    Extends (conj ⁻¹' D) (conj∘f∘conj) (conj t) := by
  obtain ⟨U,ho,ht,G,hG,v,hv,hcl,hE⟩:=h
  let e:=conjLIE.toHomeomorph
  have hc (S : Set ℂ) : e '' S=conj ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      simpa only [mem_preimage,e,LinearIsometryEquiv.coe_toHomeomorph,conjLIE_apply,conj_conj] using hw
    · intro h
      exact ⟨conj z,h,conj_conj z⟩
  have hcomp : e '' connectedComponentIn (D∩U) v=
      connectedComponentIn (conj ⁻¹' D∩conj ⁻¹' U) (conj v) := by
    rw [e.image_connectedComponentIn hv,hc,preimage_inter]
    rfl
  refine ⟨conj ⁻¹' U,ho.preimage continuous_conj,by simpa using ht,conj∘G∘conj,?_,
    conj v,by simpa using hv,?_,?_⟩
  · intro x hx
    exact (differentiableAt_conj_conj_iff.mpr ((hG _ hx).differentiableAt (ho.mem_nhds hx))).differentiableWithinAt
  · rw [←hcomp]
    exact mem_closure_image e.continuous.continuousAt hcl
  · rw [←hcomp]
    rintro _ ⟨z,hz,rfl⟩
    change conj (G (conj (conj z)))=conj (f (conj (conj z)))
    rw [conj_conj,hE hz]

theorem reflected_curve_analytic {V : ℂ→Coupling} {t : ℂ} (hv : AnalyticAt ℂ V t) :
    AnalyticAt ℂ (fun z=>reflect (V (conj z))) (conj t) := by
  obtain ⟨U,ht,ha⟩:=hv.exists_mem_nhds_analyticOnNhd
  let W:=conj ⁻¹' U
  have hW : W∈𝓝 (conj t):=continuous_conj.continuousAt (by simpa only [conj_conj] using ht)
  apply DifferentiableOn.analyticAt (s:=W) _ hW
  intro z hz
  have a:=ha (conj z) hz
  exact ((differentiableAt_conj_conj_iff.mpr (analyticAt_fst.comp a).differentiableAt).prodMk
    (differentiableAt_conj_conj_iff.mpr (analyticAt_snd.comp a).differentiableAt)).differentiableWithinAt

theorem unoriented_transverse_obstruction (phase : Phase) (neg : Bool) {q r : ℕ}
    (hq : q.Prime) (ho : Odd q) (hr : 0<r) (hrq : 2*r<q)
    {V : ℂ→Coupling} {t₀ : ℂ} (hv : AnalyticAt ℂ V t₀)
    (hK : V t₀∈frontier (phaseDomain phase)) (hS : S (V t₀)≠0) (hpp : p (V t₀)^2≠1)
    (hi : (Frontier.ratioB (V t₀)).im≠0)
    (he : Frontier.ratioC (V t₀)-Angular.kernelSign neg*Frontier.ratioB (V t₀)=(Real.cos (2*Real.pi*r/q):ℂ))
    (hd : deriv (fun t=>Frontier.ratioC (V t)-Angular.kernelSign neg*Frontier.ratioB (V t)) t₀≠0) :
    ¬Extends (V ⁻¹' phaseDomain phase) (susceptibility phase ∘ V) t₀ := by
  let e:ℝ:=if neg then -1 else 1
  have hn : e≠0:=by cases neg <;> norm_num [e]
  rcases lt_or_gt_of_ne (mul_ne_zero hn hi) with hneg|hpos
  · let W:=fun z=>reflect (V (conj z))
    let h:=fun t=>Frontier.ratioC (V t)-Angular.kernelSign neg*Frontier.ratioB (V t)
    let h':=fun z=>Frontier.ratioC (W z)-Angular.kernelSign neg*Frontier.ratioB (W z)
    have hw : W (conj t₀)=reflect (V t₀):=by simp [W]
    have hcoord : h'=conj∘h∘conj := by
      funext z
      have ⟨hs,ht,ha,_⟩:=reflected_data (V (conj z))
      change A (reflect _)/S (reflect _)-_* (T (reflect _)/S (reflect _))=_
      rw [ha,hs,ht]
      cases neg <;> simp [Function.comp_def,h,Angular.kernelSign,Frontier.ratioC,Frontier.ratioB]
    have hrepr : h' (conj t₀)=(Real.cos (2*Real.pi*r/q):ℂ) := by
      rw [hcoord]
      simp only [Function.comp_apply,conj_conj,h,he,conj_ofReal]
    have hd' : deriv h' (conj t₀)≠0:=by
      rw [hcoord,deriv_conj_conj]
      simpa only [Function.comp_apply,conj_conj,map_ne_zero_iff _ (RingHom.injective _)] using hd
    have hs' : S (W (conj t₀))≠0:=by rw [hw,(reflected_data _).1];exact (map_ne_zero_iff _ (RingHom.injective _)).mpr hS
    have hp' : p (W (conj t₀))^2≠1:=by
      rw [hw,(reflected_data _).2.2.2,←map_pow,←map_one (starRingEnd ℂ)]
      exact fun h=>hpp ((RingHom.injective _) h)
    have hi' : 0<e*(Frontier.ratioB (W (conj t₀))).im:=by rw [hw,FixedJets.reflect_ratio,conj_im,mul_neg];exact neg_pos.mpr hneg
    have H:=upper_transverse_obstruction phase neg hq ho hr hrq (reflected_curve_analytic hv)
      (by change W (conj t₀)∈_;rw [hw];exact FixedJets.reflect_frontier phase hK) hs' hp' hi' hrepr hd'
    intro ext
    apply H
    have ex:=reflected_extension ext
    have hD : W ⁻¹' phaseDomain phase=conj ⁻¹' (V ⁻¹' phaseDomain phase) :=
      Set.ext (fun t=>reflected_domain phase (V (conj t)))
    rw [←hD] at ex
    apply extends_of_eqOn _ ex
    intro t ht
    exact (reflected_susceptibility phase ((reflected_domain phase _).mp ht)).symm
  · exact upper_transverse_obstruction phase neg hq ho hr hrq hv hK hS hpp hpos he hd

theorem selected_curve_obstruction {phase : Phase} {sw neg : Bool} {K : Coupling}
    (hK : K∈regularFace phase sw neg) (hsel : selectedPhase (edgeH sw neg K).re)
    {V : ℂ→Coupling} {t : ℂ} (hV : V t=K) (ha : AnalyticAt ℂ V t)
    (hd : deriv (edgeH sw neg ∘V) t≠0) :
    ¬Extends (V ⁻¹' phaseDomain phase) (susceptibility phase ∘V) t := by
  obtain ⟨q,r,hq,ho,hr,hrq,he⟩:=hsel
  let W:=RegularFace.orient sw ∘V
  have hwt : W t=RegularFace.orient sw K:=by rw [show W t=RegularFace.orient sw (V t) from rfl,hV]
  have eqT (J : Coupling) : RegularFace.orient sw J=transfer sw J:=by cases sw <;> rfl
  have hp (J : Coupling) : p (RegularFace.orient sw J)=p J:=by cases sw <;> [rfl;exact mul_comm _ _]
  have hD (J : Coupling) : RegularFace.orient sw J∈phaseDomain phase ↔ J∈phaseDomain phase:=by cases sw <;> [rfl;exact RegularFace.swap_phase phase J]
  have hH (z : ℂ) : Frontier.ratioC (W z)-Angular.kernelSign neg*Frontier.ratioB (W z)=edgeH sw neg (V z):=by cases sw <;> rfl
  have hW : AnalyticAt ℂ W t:=by cases sw <;> [exact ha;exact (analyticAt_snd.comp ha).prod (analyticAt_fst.comp ha)]
  have heq : Frontier.ratioC (W t)-Angular.kernelSign neg*Frontier.ratioB (W t)=(Real.cos (2*Real.pi*r/q):ℂ) := by
    rw [hH,hV,←he]
    exact Complex.ext rfl (by simpa only [ofReal_im] using hK.2.2.2.2.2.1)
  have H:=unoriented_transverse_obstruction phase neg hq ho hr hrq hW
    (hwt.symm ▸ (RegularFace.orient_frontier sw phase K).mpr hK.1)
    (by rw [hwt,eqT];exact hK.2.1) (by rw [hwt,hp];exact hK.2.2.2.2.1)
    (by rw [hwt,eqT];exact hK.2.2.2.1) heq (by simpa only [hH,Function.comp_def] using hd)
  intro ext
  apply H
  have hDom : W ⁻¹' phaseDomain phase=V ⁻¹' phaseDomain phase:=Set.ext (fun z=>hD (V z))
  rw [hDom]
  apply extends_of_eqOn _ ext
  intro z hz
  cases sw <;> [rfl;exact (swapped_susceptibility phase hz).symm]

end
end LinIsing.UISDC.PhysicalBoundary
