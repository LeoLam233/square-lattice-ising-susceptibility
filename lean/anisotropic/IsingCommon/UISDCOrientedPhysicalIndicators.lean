import IsingCommon.UISDCOrientationTargets
import IsingCommon.UISDCSelectedCurves
import IsingCommon.UISDCLocalNamedSusceptibility
import IsingCommon.ISOSignedJets

/-! Both transfer axes, both physical sides, and the named temperature and energy-field functions (manuscript §§7.2, 9.4). Integrated from R3/OrientationWitness.lean and R3’s strictly compiled energy specialization. -/
namespace LinIsing.UISDC.Orientation
noncomputable section
open Set Filter Complex Targets Negative Negative.Transport EdgeSymmetry
open scoped Topology ComplexConjugate

private theorem side_ne_of_indicator {f : ℂ→ℂ} {D : Set ℂ} {t : ℂ} {c : ℝ}
    (hc : 0<c) (h : physicalJetGrowth f D t c) : (𝓝[D] t).NeBot := by
  by_contra hneg
  have hb := Filter.not_neBot.mp hneg
  let v := Filter.lim (⊥ : Filter ℂ)
  have same (j : ℕ) : Quantitative.transportedJet f D t j=v := by
    change Filter.lim (Filter.map _ (𝓝[D] t))=v
    rw [hb,Filter.map_bot]
  have bound (j : ℕ) : ‖Quantitative.transportedJet f D t j‖ ≤ (‖v‖+1)*(1:ℝ)^j := by
    rw [same,one_pow,mul_one];linarith
  have z := (weightedRoot_tendsto_zero_of_geometric_bound _ (show 0<‖v‖+1 by positivity)
    (show 0≤(1:ℝ) by norm_num) bound).limsup_eq
  have hzero : indicator (Quantitative.transportedJet f D t)=0 := (indicator_real_eq _).trans z
  exact hc.ne' (h.2.1.symm.trans hzero)

theorem reflected_physical_growth {f g : ℂ→ℂ} {D E : Set ℂ} {t c₀ : ℂ} {c : ℝ}
    (hc : 0<c) (ht : c₀=conj t) (hD : ∀ z, z∈D ↔ conj z∈E)
    (hopen : ∀ᶠ z in 𝓝 t,z∈D → D∈𝓝 z)
    (hfg : f=ᶠ[𝓝[D] t] (conj∘g∘conj)) (H : physicalJetGrowth g E c₀ c) :
    physicalJetGrowth f D t c := by
  subst c₀
  have fwd : Tendsto conj (𝓝[D] t) (𝓝[E] (conj t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_conj.tendsto t).mono_left nhdsWithin_le_nhds,
      Filter.mem_of_superset (self_mem_nhdsWithin (s:=D)) (fun z hz=>(hD z).mp hz)⟩
  have rev : Tendsto conj (𝓝[E] (conj t)) (𝓝[D] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Filter.mem_of_superset (self_mem_nhdsWithin (s:=E)) (fun z hz => (hD (conj z)).mpr (by simpa using hz))⟩
    simpa only [conj_conj] using (continuous_conj.tendsto (conj t)).mono_left (nhdsWithin_le_nhds (s:=E))
  let _ : (𝓝[E] (conj t)).NeBot := side_ne_of_indicator hc H
  let _ : (𝓝[D] t).NeBot := rev.neBot
  let a := Quantitative.transportedJet g E (conj t)
  let R := conj∘g∘conj
  have eqj (j : ℕ) (z : ℂ) : jetAt R z j = conj (jetAt g (conj z) j) := by
    change iteratedDeriv j (conj∘g∘conj) z/(j.factorial:ℂ)=conj (iteratedDeriv j g (conj z)/(j.factorial:ℂ))
    rw [ISO.iterated_conjugated,map_div₀]
    simp
  have hj (j : ℕ) : Tendsto (fun z=>jetAt R z j) (𝓝[D] t) (𝓝 (conj (a j))) := by
    simpa only [eqj,Function.comp_def] using (continuous_conj.tendsto (a j)).comp ((H.1 j).comp fwd)
  have hactual (j : ℕ) : Quantitative.transportedJet R D t j=conj (a j) := (hj j).limUnder_eq
  have hi : Negative.indicator (Quantitative.transportedJet R D t)=c := by
    rw [←H.2.1]
    simp only [Negative.indicator,hactual,norm_conj,a]
  apply transfer_sided_obstruction hc (Filter.EventuallyEq.rfl : D=ᶠ[𝓝 t] D) hopen hfg _ hi
  intro j
  rw [hactual]
  exact hj j

theorem reflected_scalar {u : ℂ→ℂ} {z : ℂ} (h : AnalyticAt ℂ u z) :
    AnalyticAt ℂ (conj∘u∘conj) (conj z) := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have h' : ∀ᶠ x in 𝓝 (conj (conj z)), DifferentiableAt ℂ u x := by
    simpa only [conj_conj] using h.eventually_analyticAt.mono (fun _ hx=>hx.differentiableAt)
  filter_upwards [(continuous_conj.tendsto (conj z)).eventually h'] with x hx
  exact differentiableAt_conj_conj_iff.mpr hx

/-- Paper lines 194–203, 279–285, 1758–1763 and 2666–2678. This test retains
the full weighted-root equality and the original particle-denominator range
when the regular physical edge is viewed in the conjugate orientation. -/
theorem both_physical_orientations {den num : ℕ}
    (hp : 3≤den) (ho : Odd den) (hr : 0<num) (hr' : 2*num<den) (hc : num.Coprime den)
    {V : ℂ→Coupling} {z₀ : ℂ} (hv : AnalyticAt ℂ V z₀)
    (hK : V z₀∈frontier domainH) (hs : S (V z₀)≠0) (hpp : p (V z₀)^2≠1)
    (hi : (Frontier.ratioB (V z₀)).im≠0)
    (he : Frontier.ratioC (V z₀)+Frontier.ratioB (V z₀)=(Real.cos (2*Real.pi*num/den):ℂ))
    (hd : deriv (fun z=>Frontier.ratioC (V z)+Frontier.ratioB (V z)) z₀≠0)
    {unit : ℂ→ℂ} (hu : AnalyticAt ℂ unit z₀) (hu₀ : unit z₀≠0) :
    physicalJetGrowth (fun z=>unit z*susceptibility .high (V z)) (V ⁻¹' domainH) z₀
      (indicatorConstant*‖deriv (fun z=>Frontier.ratioC (V z)+Frontier.ratioB (V z)) z₀/Frontier.ratioB (V z₀)‖) := by
  rcases lt_or_gt_of_ne hi with hneg | hpos
  · exact physical_coupling_indicator hp ho hr hr' hc hv hK hs hpp hneg he hd hu hu₀
  let W := fun z=>reflect (V (conj z))
  let h := fun z=>Frontier.ratioC (V z)+Frontier.ratioB (V z)
  let h' := fun z=>Frontier.ratioC (W z)+Frontier.ratioB (W z)
  let u := conj∘unit∘conj
  have hw : W (conj z₀)=reflect (V z₀) := by simp [W]
  have hcoord : h'=conj∘h∘conj := by
    funext z
    obtain ⟨hS,hT,hA,_⟩ := reflected_data (V (conj z))
    simp [h',h,W,Frontier.ratioB,Frontier.ratioC,Function.comp_apply,hA,hS,hT]
  have he' : h' (conj z₀)=(Real.cos (2*Real.pi*num/den):ℂ) := by
    rw [hcoord];simp only [Function.comp_apply,conj_conj,h,he,conj_ofReal]
  have heder : deriv h' (conj z₀)=conj (deriv h z₀) := by
    rw [hcoord,deriv_conj_conj];simp
  have hd' : deriv h' (conj z₀)≠0 := by rw [heder];exact (map_ne_zero_iff _ (RingHom.injective _)).mpr hd
  have hK' : W (conj z₀)∈frontier domainH := by rw [hw];exact FixedJets.reflect_frontier .high hK
  obtain ⟨hS,_,_,hP⟩ := reflected_data (V z₀)
  have hs' : S (W (conj z₀))≠0 := by rw [hw,hS];exact (map_ne_zero_iff _ (RingHom.injective _)).mpr hs
  have hpp' : p (W (conj z₀))^2≠1 := by
    rw [hw,hP,←map_pow,←map_one (starRingEnd ℂ)]
    exact fun H=>hpp ((RingHom.injective _) H)
  have hb' : Frontier.ratioB (W (conj z₀))=conj (Frontier.ratioB (V z₀)) := by
    rw [hw,FixedJets.reflect_ratio]
  have hi' : (Frontier.ratioB (W (conj z₀))).im<0 := by rw [hb',conj_im];exact neg_lt_zero.mpr hpos
  have hu' : u (conj z₀)≠0 := by simpa [u] using hu₀
  have H:=physical_coupling_indicator hp ho hr hr' hc (PhysicalBoundary.reflected_curve_analytic hv)
    hK' hs' hpp' hi' he' hd' (reflected_scalar hu) hu'
  change physicalJetGrowth (fun z=>u z*susceptibility .high (W z)) (W ⁻¹' domainH) (conj z₀)
    (indicatorConstant*‖deriv h' (conj z₀)/Frontier.ratioB (W (conj z₀))‖) at H
  rw [heder,hb',←map_div₀,norm_conj] at H
  have hBn : Frontier.ratioB (V z₀)≠0 := fun hz=>hi (by rw [hz,Complex.zero_im])
  apply reflected_physical_growth
    (mul_pos (show 0 < indicatorConstant by unfold indicatorConstant;positivity) (norm_pos_iff.mpr (div_ne_zero hd hBn)))
    rfl _ _ _ H
  · intro z
    change V z∈domainH ↔ reflect (V (conj (conj z)))∈domainH
    rw [conj_conj]
    exact (reflected_domain .high _).symm
  · exact hv.eventually_analyticAt.mono fun z hz hVz=>hz.continuousAt (DomainTopology.high_open.mem_nhds hVz)
  · filter_upwards [self_mem_nhdsWithin (s:=V ⁻¹' domainH)] with z hz
    change unit z*susceptibility .high (V z)=conj (u (conj z)*susceptibility .high (W (conj z)))
    simp [W,u,reflected_susceptibility .high hz]


/-- Physical curve in the original coupling axes, with either allowed transfer
axis. The unit may be the physical energy-field factor wherever nonvanishing. -/
theorem every_negative_regular_face {den num : ℕ} (sw : Bool)
    (hp : 3≤den) (ho : Odd den) (hr : 0<num) (hr' : 2*num<den) (hc : num.Coprime den)
    {V : ℂ→Coupling} {z₀ : ℂ} (hv : AnalyticAt ℂ V z₀)
    (hK : V z₀∈regularFace .high sw true)
    (he : edgeH sw true (V z₀)=(Real.cos (2*Real.pi*num/den):ℂ))
    (hd : deriv (edgeH sw true∘V) z₀≠0)
    {unit : ℂ→ℂ} (hu : AnalyticAt ℂ unit z₀) (hu₀ : unit z₀≠0) :
    physicalJetGrowth (fun z=>unit z*susceptibility .high (V z)) (V ⁻¹' domainH) z₀
      (indicatorConstant*‖deriv (edgeH sw true∘V) z₀/edgeB sw (V z₀)‖) := by
  let W:=RegularFace.orient sw ∘V
  have hW : AnalyticAt ℂ W z₀ := by
    cases sw <;> [exact hv;exact (analyticAt_snd.comp hv).prod (analyticAt_fst.comp hv)]
  have eqT (K : Coupling) : RegularFace.orient sw K=transfer sw K := by cases sw <;> rfl
  have eqP (K : Coupling) : p (RegularFace.orient sw K)=p K := by cases sw <;> [rfl;exact mul_comm _ _]
  have eqH : (fun z=>Frontier.ratioC (W z)+Frontier.ratioB (W z))=edgeH sw true∘V := by
    funext z
    change Frontier.ratioC (RegularFace.orient sw (V z))+Frontier.ratioB (RegularFace.orient sw (V z))=_
    rw [eqT];simp [edgeH,edgeB,Frontier.ratioB,Frontier.ratioC]
  have eqB (z : ℂ) : Frontier.ratioB (W z)=edgeB sw (V z) := by cases sw <;> rfl
  have hS : S (W z₀)≠0 := by change S (RegularFace.orient sw (V z₀))≠0;rw [eqT];exact hK.2.1
  have hp' : p (W z₀)^2≠1 := by change p (RegularFace.orient sw (V z₀))^2≠1;rw [eqP];exact hK.2.2.2.2.1
  have hi : (Frontier.ratioB (W z₀)).im≠0 := by rw [eqB];exact hK.2.2.2.1
  have he' : Frontier.ratioC (W z₀)+Frontier.ratioB (W z₀)=(Real.cos (2*Real.pi*num/den):ℂ) := by
    exact (congrFun eqH z₀).trans he
  have hd' : deriv (fun z=>Frontier.ratioC (W z)+Frontier.ratioB (W z)) z₀≠0 := by rw [eqH];exact hd
  have H:=both_physical_orientations hp ho hr hr' hc hW ((RegularFace.orient_frontier sw .high (V z₀)).mpr hK.1)
    hS hp' hi he' hd' hu hu₀
  rw [eqH,eqB] at H
  have hBn : edgeB sw (V z₀)≠0 := fun hz=>hK.2.2.2.1 (by rw [hz,Complex.zero_im])
  have hD (z : ℂ) : W z∈domainH ↔ V z∈domainH := by
    cases sw <;> [rfl;exact RegularFace.swap_phase .high (V z)]
  have domains : V ⁻¹' domainH=W ⁻¹' domainH := Set.ext fun z=>(hD z).symm
  apply transfer_sided_obstruction
    (mul_pos (show 0 < indicatorConstant by unfold indicatorConstant;positivity) (norm_pos_iff.mpr (div_ne_zero hd hBn)))
    (by rw [domains]) (hv.eventually_analyticAt.mono fun z hz hzD=>hz.continuousAt (DomainTopology.high_open.mem_nhds hzD)) _ H.1 H.2.1
  filter_upwards [self_mem_nhdsWithin (s:=V ⁻¹' domainH)] with z hz
  cases sw <;> [rfl;exact congrArg ((unit z) * ·) (swapped_susceptibility .high hz).symm]



/-- For an arbitrary fixed positive coupling ratio and either transfer axis,
the named reduced and energy-field line functions have the same exact physical
indicator at every selected nonramified negative regular face. -/
theorem selected_line_reduced_and_energy {den num : ℕ} (sw : Bool) {ratio Jx : ℝ} {z₀ : ℂ}
    (hp : 3≤den) (ho : Odd den) (hr : 0<num) (hr' : 2*num<den) (hc : num.Coprime den)
    (hratio : 0<ratio) (hJ : 0<Jx) (hz : z₀≠0)
    (hK : slice ratio z₀∈regularFace .high sw true)
    (he : edgeH sw true (slice ratio z₀)=(Real.cos (2*Real.pi*num/den):ℂ))
    (hd : deriv (edgeH sw true∘slice ratio) z₀≠0) :
    let scale:=indicatorConstant*‖deriv (edgeH sw true∘slice ratio) z₀/edgeB sw (slice ratio z₀)‖
    physicalJetGrowth (lineSusceptibility .high ratio) (Targets.sliceRegion .high ratio) z₀ scale ∧
    physicalJetGrowth (energySusceptibility .high ratio Jx) (Targets.sliceRegion .high ratio) z₀ scale := by
  have hD : slice ratio ⁻¹' domainH=Targets.sliceRegion .high ratio:=Profiles.exact_pullbacks hratio .high
  rw [←hD]
  constructor
  · have H:=every_negative_regular_face sw hp ho hr hr' hc (Lines.slice_analytic ratio z₀)
      hK he hd (analyticAt_const (v:=(1:ℂ))) one_ne_zero
    have obs : (fun z:ℂ=>(1:ℂ)*susceptibility .high (slice ratio z))=lineSusceptibility .high ratio := by
      funext z
      exact one_mul _
    rw [obs] at H
    exact H
  · exact every_negative_regular_face sw hp ho hr hr' hc (Lines.slice_analytic ratio z₀) hK he hd
      (analyticAt_id.div_const (c:=2*(Jx:ℂ))) (div_ne_zero hz (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hJ.ne')))


end
end LinIsing.UISDC.Orientation
