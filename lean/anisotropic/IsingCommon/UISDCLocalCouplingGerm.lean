import IsingCommon.UISDCLocalCouplingFactor
import IsingCommon.UISDCLocalTransportObstruction

/-! Actual angle-by-angle negative-edge energy and passage from equality
of physical functions inside their open side to equality of all jets. -/
namespace LinIsing.UISDC.Negative.Transport
noncomputable section
open Set Filter Complex Metric
open scoped Topology ENNReal

theorem negative_particle_coupling_energy {d : ℕ} (F : Family d) (η : Fin d→ℂ)
    (K : Coupling) (hS : S K≠0) (hT : T K≠0)
    (t : ℂ) (ht : t=(Frontier.ratioC K+Frontier.ratioB K-(Real.cos (phase F):ℂ))/Frontier.ratioB K)
    (hb : F.chart t η=Frontier.ratioB K) (n : ℕ) :
    Angular.negativeCoefficient n (phase F) (fun u=>F.chart u η)
      (fun u=>chosenLog F.logSheet (F.chart u η)) t =
      Angular.coefficient n false (chosenLog F.logSheet (Frontier.ratioB K)) (angularEnergy K) := by
  unfold Angular.negativeCoefficient Angular.noncollinearCoefficient
  dsimp only
  rw [hb]
  congr 1
  funext q
  have hb₀ : Frontier.ratioB K≠0:=div_ne_zero hT hS
  have ht' : Frontier.ratioB K*t=Frontier.ratioC K+Frontier.ratioB K-(Real.cos (phase F):ℂ) := by rw [ht];field_simp
  rw [ht']
  rw [show Angular.kernelSign true=(-1:ℂ) from rfl]
  unfold Frontier.ratioC Frontier.ratioB angularEnergy angularNumerator
  field_simp
  ring

theorem sum_coupling_from_angular_sites {d : ℕ} (F : Family d) (η : Fin d→ℂ)
    (K : Coupling) (hS : S K≠0) (hT : T K≠0)
    (t : ℂ) (ht : t=(Frontier.ratioC K+Frontier.ratioB K-(Real.cos (phase F):ℂ))/Frontier.ratioB K)
    (hb : F.chart t η=Frontier.ratioB K)
    (hsite : ∀ k : ℕ,S K^(2*k+1)*fullSiteSum K (2*k+1)=
      Frontier.ratioB K^(ISO.pairCount (2*k+1))*Angular.coefficient (2*k+1) false 0 (angularEnergy K)) :
    susceptibility .high K=highAngularFactor F.logSheet K*full F η t := by
  change (∑' k,globalParticle .high k K)=
    highAngularFactor F.logSheet K*∑' k : ℕ,Angular.negativeCoefficient (2*k+1) (phase F)
      (fun u=>F.chart u η) (fun u=>chosenLog F.logSheet (F.chart u η)) t
  rw [←tsum_mul_left]
  apply tsum_congr
  intro k
  rw [negative_particle_coupling_energy F η K hS hT t ht hb]
  exact global_odd_from_angular_site hS hT k F.logSheet (hsite k)

theorem all_jets_of_sided_equality {D E : Set ℂ} {z₀ : ℂ} {f g : ℂ→ℂ}
    (hDE : D=ᶠ[𝓝 z₀] E)
    (hopen : ∀ᶠ z in 𝓝 z₀,z∈D → D∈𝓝 z) (hfg : f=ᶠ[𝓝[D] z₀]g) :
    (∀ j,(fun z=>jetAt f z j)=ᶠ[𝓝[D] z₀](fun z=>jetAt g z j)) ∧
      Quantitative.transportedJet f D z₀=Quantitative.transportedJet g E z₀ := by
  have he : ∀ᶠ z in 𝓝 z₀,z∈D → f z=g z := eventually_nhdsWithin_iff.mp hfg
  have hloc : ∀ᶠ z in 𝓝[D] z₀,f=ᶠ[𝓝 z]g := by
    filter_upwards [he.eventually_nhds.filter_mono nhdsWithin_le_nhds,
      hopen.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=D)] with z h hg hz
    filter_upwards [h,hg hz] with u hu hdu
    exact hu hdu
  have jets (j : ℕ) : (fun z=>jetAt f z j)=ᶠ[𝓝[D] z₀](fun z=>jetAt g z j) := by
    filter_upwards [hloc] with z h
    exact congrArg (fun u : ℂ=>u/(j.factorial:ℂ)) (h.iteratedDeriv_eq j)
  refine ⟨jets,?_⟩
  funext j
  have H:=Filter.map_congr (jets j)
  rw [nhdsWithin_eq_iff_eventuallyEqSet.mpr hDE] at H
  change Filter.lim (Filter.map (fun z=>jetAt f z j) (𝓝[D] z₀))=
    Filter.lim (Filter.map (fun z=>jetAt g z j) (𝓝[E] z₀))
  rw [nhdsWithin_eq_iff_eventuallyEqSet.mpr hDE,H]

theorem transfer_sided_obstruction {D E : Set ℂ} {z₀ : ℂ} {f g : ℂ→ℂ} {c : ℝ}
    (hc : 0<c) (hDE : D=ᶠ[𝓝 z₀] E)
    (hopen : ∀ᶠ z in 𝓝 z₀,z∈D → D∈𝓝 z) (hfg : f=ᶠ[𝓝[D] z₀]g)
    (hlim : ∀ j,Tendsto (fun z=>jetAt g z j) (𝓝[E] z₀) (𝓝 (Quantitative.transportedJet g E z₀ j)))
    (hi : indicator (Quantitative.transportedJet g E z₀)=c) :
    (∀ j,Tendsto (fun z=>jetAt f z j) (𝓝[D] z₀) (𝓝 (Quantitative.transportedJet f D z₀ j))) ∧
    indicator (Quantitative.transportedJet f D z₀)=c ∧
    (FormalMultilinearSeries.ofScalars ℂ (Quantitative.transportedJet f D z₀)).radius=0 ∧
    ¬ExtendsOnComponent f D z₀ := by
  obtain ⟨hj,hcoe⟩:=all_jets_of_sided_equality hDE hopen hfg
  have htype:=congrArg indicator hcoe |>.trans hi
  have pos:=htype.symm ▸ hc
  have H (j : ℕ) : Tendsto (fun z=>jetAt f z j) (𝓝[D] z₀) (𝓝 (Quantitative.transportedJet f D z₀ j)) := by
    rw [hcoe]
    have hl := hlim j
    rw [← nhdsWithin_eq_iff_eventuallyEqSet.mpr hDE] at hl
    exact hl.congr' (hj j).symm
  exact ⟨H,htype,zero_radius_of_positive_indicator pos,analytic_extension_test hopen _ H pos⟩

end
end LinIsing.UISDC.Negative.Transport
