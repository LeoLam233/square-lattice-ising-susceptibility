import IsingCommon.UISDCAllOrderPhysicalChart
import IsingCommon.UISDCPhysicalUpperObstruction

/-! Lines 263–267, 1299–1308, 1760–1778 and 2787–2792. No prime or
finite-head restrictions occur at a negative odd endpoint. The true
complete odd angular sum has all its traces on one entire chosen disk. -/
namespace LinIsing.UISDC.FixedJets
noncomputable section
open Set Filter Complex Metric Targets PhysicalBoundary Negative.Transport
open scoped Topology ComplexConjugate

def allUpperJets (g : ℂ→ℂ) (b ρ : ℝ) : Prop :=
  ∀ j : ℕ,∃ T : ℂ→ℂ,ContinuousOn T (ball (b:ℂ) ρ∩{z | 0≤z.im}) ∧
    EqOn T (iteratedDeriv j g) (ball (b:ℂ) ρ∩ISO.openUpper)

theorem negative_odd_disk {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    (hn : F.negativeEndpoint=true) {η : Fin d→ℂ} (hη : η∈closure (Collar.parameterSet F))
    {b : ℝ} (hb : b∈Ioo F.a F.b) :
    ∃ ρ>0,allUpperJets (fun z=>Collar.mixedTail F 1 z η) b ρ := by
  obtain ⟨y,hy,H⟩:=Noncollinear.complete_negative_odd_trace F hF hn
  obtain ⟨ρ,hρ,sub⟩:=Radial.Chart.disk_in_closed_energy_strip hb.1 hb.2 hy
  refine ⟨ρ,hρ,fun j=>⟨_,(H η hη j).1.mono sub,?_⟩⟩
  exact fun z hz=>(H η hη j).2 ⟨sub ⟨hz.1,show 0≤z.im from hz.2.le⟩,hz.2⟩

theorem all_upper_jets_reflected {g : ℂ→ℂ} {b ρ : ℝ} (H : allUpperJets g b ρ) :
    allUpperJets (fun w=>conj (g (EqualRatio.reflectedEnergy w))) (-b) ρ := by
  have hc : Continuous EqualRatio.reflectedEnergy:=continuous_conj.neg
  have hcenter : EqualRatio.reflectedEnergy ((-b:ℝ):ℂ)=(b:ℂ):=by simp [EqualRatio.reflectedEnergy]
  have hball {z : ℂ} (hz : z∈ball ((-b:ℝ):ℂ) ρ) : EqualRatio.reflectedEnergy z∈ball (b:ℂ) ρ := by
    rwa [mem_ball,←hcenter,EqualRatio.reflected_energy_norm]
  intro j
  obtain ⟨T,hT,he⟩:=H j
  refine ⟨fun z=>(-1:ℂ)^j*conj (T (EqualRatio.reflectedEnergy z)),continuousOn_const.mul
    (continuous_conj.continuousOn.comp (hT.comp hc.continuousOn ?_) (mapsTo_univ _ _)),?_⟩
  · intro z hz
    exact ⟨hball hz.1,by simpa [EqualRatio.reflectedEnergy] using hz.2⟩
  · intro z hz
    rw [EqualRatio.reflected_energy_jet]
    exact congrArg (fun c : ℂ=>(-1:ℂ)^j*conj c) (he ⟨hball hz.1,by simpa [EqualRatio.reflectedEnergy,ISO.openUpper] using hz.2⟩)

def negativeCurveEnergy (V : ℂ→Coupling) (t : ℂ) : ℂ :=
  Frontier.ratioC (V t)+Frontier.ratioB (V t)

theorem curve_physical_interior {V : ℂ→Coupling} {t₀ : ℂ} (hv : AnalyticAt ℂ V t₀) :
    ∀ᶠ t in 𝓝 t₀, V t∈domainH → V ⁻¹' domainH∈𝓝 t ∧ AnalyticAt ℂ (susceptibility .high∘V) t := by
  filter_upwards [hv.eventually_analyticAt] with t ht hK
  have ho:=DomainTopology.high_open
  have hpre:=ht.continuousAt.preimage_mem_nhds (ho.mem_nhds hK)
  obtain ⟨U,hU,hA⟩:=ht.exists_mem_nhds_analyticOnNhd
  refine ⟨hpre,DifferentiableOn.analyticAt (s:=U∩V ⁻¹' domainH) ?_ (inter_mem hU hpre)⟩
  intro z hz
  exact (((InteriorSite.susceptibility_differentiable .high).differentiableAt
    (ho.mem_nhds hz.2)).comp z (hA z hz.1).differentiableAt).differentiableWithinAt

theorem negative_curve_energy_analytic {V : ℂ→Coupling} {t₀ : ℂ} (hv : AnalyticAt ℂ V t₀)
    (hs : S (V t₀)≠0) : AnalyticAt ℂ (negativeCurveEnergy V) t₀ := by
  obtain ⟨sa,ta,aa⟩:=physical_coordinate_analytics (V t₀)
  exact ((aa.div sa hs).comp hv).add ((ta.div sa hs).comp hv)

theorem negative_upper_physical_data {V : ℂ→Coupling} {t₀ : ℂ} (hv : AnalyticAt ℂ V t₀)
    (hK : V t₀∈frontier domainH) (hs : S (V t₀)≠0) (hp : p (V t₀)^2≠1)
    (hi : (Frontier.ratioB (V t₀)).im<0) {b : ℝ} (hb : b∈Ioo (-1:ℝ) 1)
    (he : negativeCurveEnergy V t₀=(b:ℂ)) (hd : deriv (negativeCurveEnergy V) t₀≠0) :
    ∃ ρ>0,∃ u g : ℂ→ℂ,AnalyticAt ℂ u t₀ ∧ u t₀≠0 ∧ allUpperJets g b ρ ∧
      (∀ᶠ t in 𝓝 t₀,V t∈domainH ↔ 0<(negativeCurveEnergy V t).im) ∧
      ∀ᶠ t in 𝓝 t₀,V t∈domainH → susceptibility .high (V t)=u t*g (negativeCurveEnergy V t) := by
  let B:=Frontier.ratioB∘V
  have ⟨sA,tA,_⟩:=physical_coordinate_analytics (V t₀)
  have hB : AnalyticAt ℂ B t₀:=(tA.div sA hs).comp hv
  have hh:=negative_curve_energy_analytic hv hs
  obtain ⟨F,hF,hn,_,hbF,hP,hchart⟩:=oriented_curve_family true 0 hb hB hh he hd (by simpa [B] using hi)
  let η : Fin 0→ℂ:=Fin.elim0
  obtain ⟨ρ,hρ,hjets⟩:=negative_odd_disk F hF hn (subset_closure (hP η)) hbF
  obtain ⟨hU,hU₀⟩:=angular_factor_unit (phase:=.high) hK hs hp hi.ne F.logSheet
  have hT : T (V t₀)≠0:=fun hh=>hi.ne (by change (T _/S _).im=0;rw [hh,zero_div,zero_im])
  refine ⟨ρ,hρ,angularFactor .high F.logSheet∘V,_,hU.comp hv,hU₀,hjets,?_,?_⟩
  · simpa only [negativeCurveEnergy,sub_im,ofReal_im,sub_zero] using
      physical_negative_half_side hv.continuousAt hK hs hp (abs_lt.mpr hb) hi he
  · filter_upwards [hchart η,(sA.comp hv).continuousAt.eventually_ne hs,
      (tA.comp hv).continuousAt.eventually_ne hT] with t hBt hs' ht' ht
    exact actual_coupling_full_sum F η .high ht hs' ht' (by simp [hn,negativeCurveEnergy,Angular.kernelSign]) hBt

end
end LinIsing.UISDC.FixedJets
