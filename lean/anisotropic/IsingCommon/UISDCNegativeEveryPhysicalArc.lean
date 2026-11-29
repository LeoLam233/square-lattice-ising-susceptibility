import IsingCommon.UISDCNegativePhysicalArcData
import IsingCommon.UISDCSelectedCurves
import IsingCommon.UISDCUnequalPhysicalJets

/-! Lines 263–267, 1760–1778 and 2787–2792. On either orientation at
every regular negative odd point, a single physical chart has all
derivative traces. No phase, head or prime exceptions are removed. -/
namespace LinIsing.UISDC.FixedJets
noncomputable section
open Set Filter Complex Metric Targets Lines EdgeSymmetry PhysicalBoundary
open scoped Topology ComplexConjugate
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

theorem reflected_unit_analytic {u : ℂ→ℂ} {t : ℂ} (hu : AnalyticAt ℂ u (conj t)) :
    AnalyticAt ℂ (conj∘u∘conj) t := by
  obtain ⟨A,hA,H⟩:=hu.exists_mem_nhds_analyticOnNhd
  apply DifferentiableOn.analyticAt (s:=conj ⁻¹' A) _ (continuous_conj.continuousAt.preimage_mem_nhds hA)
  exact fun w hw=>(differentiableAt_conj_conj_iff.mpr (H _ hw).differentiableAt).differentiableWithinAt

theorem negative_energy_reflected (V : ℂ→Coupling) :
    negativeCurveEnergy (fun z=>reflect (V (conj z)))=conj∘negativeCurveEnergy V∘conj := by
  funext w
  obtain ⟨hs,ht,ha,_⟩:=reflected_data (V (conj w))
  simp only [negativeCurveEnergy,Frontier.ratioC,Frontier.ratioB,ha,hs,ht,Function.comp_apply,map_add,map_div₀]

theorem manuscript_negative_curve_all_orders {V : ℂ→Coupling} {t₀ : ℂ} (hv : AnalyticAt ℂ V t₀)
    (hK : V t₀∈frontier domainH) (hs : S (V t₀)≠0) (hp : p (V t₀)^2≠1)
    (hi : (Frontier.ratioB (V t₀)).im≠0) {b : ℝ} (hb : b∈Ioo (-1:ℝ) 1)
    (he : negativeCurveEnergy V t₀=(b:ℂ)) (hd : deriv (negativeCurveEnergy V) t₀≠0)
    (weight : ℂ→ℂ) (hweight : AnalyticAt ℂ weight t₀) :
    allOrderArcAt (fun t=>weight t*susceptibility .high (V t)) (V ⁻¹' domainH) t₀ := by
  let h:=negativeCurveEnergy V
  have hh:=negative_curve_energy_analytic hv hs
  have hI:=curve_physical_interior hv
  rcases lt_or_gt_of_ne hi with hneg|hpos
  · obtain ⟨ρ,hρ,u,g,hu,hu₀,hjets,hside,hobs⟩:=negative_upper_physical_data hv hK hs hp hneg hb he hd
    exact all_order_physical_normalization hI hh he hd hu hu₀ hside hobs hρ hjets weight hweight
  · let W:=fun z=>reflect (V (conj z))
    have hw (z : ℂ) : W (conj z)=reflect (V z):=by simp only [W,conj_conj]
    have hrefl:=negative_energy_reflected V
    have hconj (z : ℂ) : negativeCurveEnergy W (conj z)=conj (h z) := by
      change negativeCurveEnergy (fun z=>reflect (V (conj z))) (conj z)=_
      rw [hrefl]
      simp only [Function.comp_apply,conj_conj,h]
    have hs' : S (W (conj t₀))≠0:=by
      rw [hw,(reflected_data _).1];exact (map_ne_zero_iff _ (RingHom.injective _)).mpr hs
    have hp' : p (W (conj t₀))^2≠1:=by
      rw [hw,(reflected_data _).2.2.2,←map_pow,←map_one (starRingEnd ℂ)]
      exact fun h=>hp ((RingHom.injective _) h)
    have hi' : (Frontier.ratioB (W (conj t₀))).im<0:=by rw [hw,reflect_ratio,conj_im];exact neg_lt_zero.mpr hpos
    have hb' : negativeCurveEnergy W (conj t₀)=(b:ℂ):=by simpa only [h,he,conj_ofReal] using hconj t₀
    have hd' : deriv (negativeCurveEnergy W) (conj t₀)≠0:=by
      change deriv (negativeCurveEnergy (fun z=>reflect (V (conj z)))) (conj t₀)≠0
      rw [hrefl,deriv_conj_conj]
      simpa only [Function.comp_apply,conj_conj,map_ne_zero_iff _ (RingHom.injective _)] using hd
    obtain ⟨ρ,hρ,u,g,hu,hu₀,hjets,hside,hobs⟩:=negative_upper_physical_data (reflected_curve_analytic hv)
      (by change W (conj t₀)∈_;rw [hw];exact reflect_frontier .high hK) hs' hp' hi' hb hb' hd'
    change ∀ᶠ z in 𝓝 (conj t₀),W z∈domainH ↔ 0<(negativeCurveEnergy W z).im at hside
    change ∀ᶠ z in 𝓝 (conj t₀),W z∈domainH → susceptibility .high (W z)=u z*g (negativeCurveEnergy W z) at hobs
    have newh : AnalyticAt ℂ (fun t=> -h t) t₀:=hh.neg
    have newder : deriv (fun t=> -h t) t₀≠0:=by
      have hdn : HasDerivAt (fun t=> -h t) (-deriv h t₀) t₀:=hh.differentiableAt.hasDerivAt.neg
      rw [hdn.deriv]
      exact neg_ne_zero.mpr hd
    have newunit : (conj∘u∘conj) t₀≠0:=(map_ne_zero_iff _ (RingHom.injective _)).mpr hu₀
    have hD (z : ℂ) : W (conj z)∈domainH ↔ V z∈domainH:=by rw [hw];exact reflected_domain .high _
    refine all_order_physical_normalization hI newh (b:= -b) (by simp only [h,he,ofReal_neg])
      newder (reflected_unit_analytic hu) newunit ?_ ?_ hρ (all_upper_jets_reflected hjets) weight hweight
    · filter_upwards [continuous_conj.continuousAt.tendsto.eventually hside] with z hz
      exact (hD z).symm.trans (by simpa only [hconj,conj_im,neg_im] using hz)
    · filter_upwards [continuous_conj.continuousAt.tendsto.eventually hobs] with z hz hD'
      have eq:=hz ((hD z).mpr hD')
      have H:=congrArg conj eq
      rw [hw,reflected_susceptibility .high hD',conj_conj,map_mul,hconj] at H
      simpa only [Function.comp_apply,EqualRatio.reflectedEnergy,map_neg,neg_neg] using H

theorem all_order_arc_congr {D : Set ℂ} {f g : ℂ→ℂ} {t : ℂ}
    (he : EqOn f g D) (H : allOrderArcAt f D t) : allOrderArcAt g D t := by
  obtain ⟨a,ha,ψ,ht,hA,hI,hd,hO,hIn,hFr,hjets⟩:=H
  let U:=ball (0:ℂ) a
  let P:=Targets.upperHalf U
  have hop : IsOpen P:=isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hP : P⊆U:=inter_subset_left
  have hψP:=Radial.Chart.analytic_chart_image_open hop (hA.mono hP) (fun z hz=>hd z (hP hz))
  have hsub : ψ '' P⊆D:=by rw [show ψ '' P=D∩ψ '' U from hIn];exact inter_subset_left
  refine ⟨a,ha,ψ,ht,hA,hI,hd,hO,hIn,hFr,?_⟩
  intro j
  obtain ⟨T,hT,hE⟩:=hjets j
  refine ⟨T,hT,fun x hx=>(hE hx).trans (Filter.EventuallyEq.iteratedDeriv_eq j ?_)⟩
  exact Filter.eventually_of_mem (hψP.mem_nhds hx) (fun _ hy=>he (hsub hy))

theorem manuscript_negative_temperature_all_orders {r : ℝ} (hr : 0<r) (sw : Bool) {t₀ : ℂ}
    (hK : orientedLine r sw t₀∈frontier domainH) (hs : S (orientedLine r sw t₀)≠0)
    (hp : p (orientedLine r sw t₀)^2≠1) (hi : (Frontier.ratioB (orientedLine r sw t₀)).im≠0)
    {b : ℝ} (hb : b∈Ioo (-1:ℝ) 1) (he : negativeCurveEnergy (orientedLine r sw) t₀=(b:ℂ))
    (hd : deriv (negativeCurveEnergy (orientedLine r sw)) t₀≠0) :
    allOrderArcAt (lineSusceptibility .high r) (sliceRegion .high r) t₀ ∧
    ∀ J : ℝ,0<J → allOrderArcAt (energySusceptibility .high r J) (sliceRegion .high r) t₀ := by
  have H:=manuscript_negative_curve_all_orders (oriented_line_analytic r sw t₀) hK hs hp hi hb he hd
  have hdom : orientedLine r sw ⁻¹' domainH=sliceRegion .high r:=Set.ext fun t=>(original_line_side hr sw .high t).symm
  have heq (w : ℂ→ℂ) : EqOn (fun t=>w t*susceptibility .high (orientedLine r sw t))
      (fun t=>w t*lineSusceptibility .high r t) (sliceRegion .high r) :=
    fun z hz=>congrArg (w z*·) (oriented_line_susceptibility hr sw .high hz).symm
  rw [hdom] at H
  constructor
  · simpa only [one_mul] using all_order_arc_congr (heq (fun _=>1)) (H _ analyticAt_const)
  · intro J _
    exact all_order_arc_congr (heq (fun t=>t/(2*(J:ℂ)))) (H _ analyticAt_id.div_const)

end
end LinIsing.UISDC.FixedJets
