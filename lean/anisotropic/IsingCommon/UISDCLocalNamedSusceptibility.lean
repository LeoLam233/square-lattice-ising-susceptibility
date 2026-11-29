import IsingCommon.UISDCLocalCouplingSide
import IsingCommon.UISDCLocalCouplingGerm
import IsingCommon.UISDCComplexAngularSite
import IsingCommon.UISDCLineInterior

/-! UISDC 2665–2678. The original full-lattice HT susceptibility
and the original energy-field normalization in the transverse curve
parameter, on the actual inverse image of the physical domain. -/
namespace LinIsing.UISDC.Negative.Transport
noncomputable section
open Set Filter Complex Metric
open scoped Topology ENNReal

def physicalJetGrowth (f : ℂ→ℂ) (D : Set ℂ) (z₀ : ℂ) (c : ℝ) : Prop :=
  (∀ j,Tendsto (fun z=>jetAt f z j) (𝓝[D] z₀) (𝓝 (Quantitative.transportedJet f D z₀ j))) ∧
  indicator (Quantitative.transportedJet f D z₀)=c ∧
  (FormalMultilinearSeries.ofScalars ℂ (Quantitative.transportedJet f D z₀)).radius=0 ∧
  ¬Targets.Extends D f z₀

theorem physical_coupling_indicator {den num : ℕ}
    (hp : 3≤den) (ho : Odd den) (hr : 0<num) (hr' : 2*num<den) (hc : num.Coprime den)
    {V : ℂ→Coupling} {z₀ : ℂ} (hv : AnalyticAt ℂ V z₀)
    (hK : V z₀∈frontier domainH) (hs : S (V z₀)≠0) (hpp : p (V z₀)^2≠1)
    (hi : (Frontier.ratioB (V z₀)).im<0)
    (he : Frontier.ratioC (V z₀)+Frontier.ratioB (V z₀)=(Real.cos (2*Real.pi*num/den):ℂ))
    (hd : deriv (fun z=>Frontier.ratioC (V z)+Frontier.ratioB (V z)) z₀≠0)
    {unit : ℂ→ℂ} (hu : AnalyticAt ℂ unit z₀) (hu₀ : unit z₀≠0) :
    physicalJetGrowth (fun z=>unit z*susceptibility .high (V z)) (V ⁻¹' domainH) z₀
      (indicatorConstant*‖deriv (fun z=>Frontier.ratioC (V z)+Frontier.ratioB (V z)) z₀/Frontier.ratioB (V z₀)‖) := by
  let B:=fun z=>Frontier.ratioB (V z)
  let C:=fun z=>Frontier.ratioC (V z)
  obtain ⟨hS,hT,hA⟩:=physical_coordinate_analytics (V z₀)
  have hB : AnalyticAt ℂ B z₀ := (hT.div hS hs).comp hv
  have hC : AnalyticAt ℂ C z₀ := (hA.div hS hs).comp hv
  have hbne : B z₀≠0 := fun h=>by
    change (B z₀).im<0 at hi
    rw [h,Complex.zero_im] at hi
    exact hi.false
  have hTne : T (V z₀)≠0 := fun h=>hbne (by change T _/S _=0;rw [h,zero_div])
  obtain ⟨F,hF,hden,hnum,_,hAll,hg⟩:=curve_produces_family hp ho hr hr' hc (0:ℤ) hB hC hi he hd
  let u : Fin 0→ℂ:=Fin.elim0
  obtain ⟨hB₀,hchart⟩:=hg u
  let b : ℂ:=Real.cos (phase F)
  let ψ:=fun z=>(C z+B z-b)/B z
  have he' : C z₀+B z₀=b := by simpa only [b,phase,hden,hnum] using he
  have hsheet : B z₀∈Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hi.ne)
  obtain ⟨hpre,hpre₀,_⟩:=physical_high_unit hK hs hpp hsheet F.logSheet
  let pref:=fun z=>unit z*highAngularFactor F.logSheet (V z)
  have hpA : AnalyticAt ℂ pref z₀:=hu.mul (hpre.comp hv)
  have hp₀ : pref z₀≠0:=mul_ne_zero hu₀ hpre₀
  obtain ⟨R,hR,hlim,htype,_⟩:=physical_curve_obstruction hF (hAll u) hB hC hpA hp₀
    (analyticAt_const (v:=(0:ℂ))) hB₀.symm he' hd hchart
  let D:=V ⁻¹' domainH
  let E:=ψ ⁻¹' inwardDomain F u R
  have hDE : D=ᶠ[𝓝 z₀]E:=negative_family_side hv hK hs hpp hF (hAll u) hB₀.symm he' hchart hR
  have hopen : ∀ᶠ z in 𝓝 z₀,z∈D → D∈𝓝 z :=
    hv.eventually_analyticAt.mono fun z hva hz=>hva.continuousAt (DomainTopology.high_open.mem_nhds hz)
  let f:=fun z=>unit z*susceptibility .high (V z)
  let g:=Quantitative.transportedPhysical (full F u) pref ψ (fun _=>0)
  have hfg : f=ᶠ[𝓝[D] z₀]g := by
    filter_upwards [hchart.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=D),
      ((hS.comp hv).continuousAt.eventually_ne hs).filter_mono nhdsWithin_le_nhds,
      ((hT.comp hv).continuousAt.eventually_ne hTne).filter_mono nhdsWithin_le_nhds] with z hz hVz hSz hTz
    have H:=sum_coupling_from_angular_sites F u (V z) hSz hTz (ψ z) rfl hz.symm
      (fun k=>RealLattice.complex_angular_site .high hVz hSz (2*k+1) (by omega))
    change unit z*susceptibility .high (V z)=unit z*highAngularFactor F.logSheet (V z)*full F u (ψ z)+0
    rw [H,add_zero,mul_assoc]
  exact transfer_sided_obstruction
    (mul_pos (show 0 < indicatorConstant by unfold indicatorConstant;positivity) (norm_pos_iff.mpr (div_ne_zero hd hbne)))
    hDE hopen hfg hlim htype

theorem full_reduced_coupling_indicator {den num : ℕ}
    (hp : 3≤den) (ho : Odd den) (hr : 0<num) (hr' : 2*num<den) (hc : num.Coprime den)
    {V : ℂ→Coupling} {z₀ : ℂ} (hv : AnalyticAt ℂ V z₀)
    (hK : V z₀∈frontier domainH) (hs : S (V z₀)≠0) (hpp : p (V z₀)^2≠1)
    (hi : (Frontier.ratioB (V z₀)).im<0)
    (he : Frontier.ratioC (V z₀)+Frontier.ratioB (V z₀)=(Real.cos (2*Real.pi*num/den):ℂ))
    (hd : deriv (fun z=>Frontier.ratioC (V z)+Frontier.ratioB (V z)) z₀≠0) :
    physicalJetGrowth (fun z=>susceptibility .high (V z)) (V ⁻¹' domainH) z₀
      (indicatorConstant*‖deriv (fun z=>Frontier.ratioC (V z)+Frontier.ratioB (V z)) z₀/Frontier.ratioB (V z₀)‖) := by
  simpa only [one_mul] using physical_coupling_indicator hp ho hr hr' hc hv hK hs hpp hi he hd
    (analyticAt_const (v:=(1:ℂ))) one_ne_zero

theorem energy_field_slice_indicator {den num : ℕ} {ratio Jx : ℝ} {z₀ : ℂ}
    (hp : 3≤den) (ho : Odd den) (hr : 0<num) (hr' : 2*num<den) (hc : num.Coprime den)
    (hratio : 0<ratio) (hJ : 0<Jx) (hz : z₀≠0)
    (hK : slice ratio z₀∈frontier domainH) (hs : S (slice ratio z₀)≠0) (hpp : p (slice ratio z₀)^2≠1)
    (hi : (Frontier.ratioB (slice ratio z₀)).im<0)
    (he : Frontier.ratioC (slice ratio z₀)+Frontier.ratioB (slice ratio z₀)=(Real.cos (2*Real.pi*num/den):ℂ))
    (hd : deriv (fun z=>Frontier.ratioC (slice ratio z)+Frontier.ratioB (slice ratio z)) z₀≠0) :
    let scale:=indicatorConstant*‖deriv (fun z=>Frontier.ratioC (slice ratio z)+Frontier.ratioB (slice ratio z)) z₀/Frontier.ratioB (slice ratio z₀)‖
    physicalJetGrowth (lineSusceptibility .high ratio) (Targets.sliceRegion .high ratio) z₀ scale ∧
    physicalJetGrowth (energySusceptibility .high ratio Jx) (Targets.sliceRegion .high ratio) z₀ scale := by
  have hD : slice ratio ⁻¹' domainH=Targets.sliceRegion .high ratio:=Profiles.exact_pullbacks hratio .high
  rw [←hD]
  refine ⟨full_reduced_coupling_indicator hp ho hr hr' hc (Lines.slice_analytic ratio z₀) hK hs hpp hi he hd,?_⟩
  exact physical_coupling_indicator hp ho hr hr' hc (Lines.slice_analytic ratio z₀) hK hs hpp hi he hd
    (analyticAt_id.div_const (c:=2*(Jx:ℂ))) (div_ne_zero hz (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hJ.ne')))

end
end LinIsing.UISDC.Negative.Transport
