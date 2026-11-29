import IsingCommon.UISDCLocalCollarTraceApplication
import IsingCommon.UISDCLocalUniformJetBound

/-! The actual normalized inward jets in any nonramified transverse
coordinate.  The boundary limits come from the full negative odd collar trace.
The physical energy chart determines the boundary coefficients and the transverse derivative. -/

namespace LinIsing.UISDC.Negative.Transport
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators ENNReal

theorem indicator_real_eq (a : ℕ→ℂ) : indicator a=limsup (weightedRoot a) atTop := by
  change limsup (fun n : ℕ=>Real.log n/(n:ℝ)*‖a n‖^(1/(n:ℝ))) atTop=
    limsup (fun n : ℕ=>Real.log n/(n:ℝ)*‖a n‖^((n:ℝ)⁻¹)) atTop
  simp only [one_div]

theorem transport_indicator_combined (a : ℕ→ℂ) {c : ℝ} (hc : 0<c)
    (hi : indicator a=c) {ψ pref reg : ℂ→ℂ} {z : ℂ}
    (hψ : AnalyticAt ℂ ψ z) (hψ' : deriv ψ z≠0) (hp : AnalyticAt ℂ pref z)
    (hp₀ : pref z≠0) (hr : AnalyticAt ℂ reg z) :
    let b := composeCoefficients a (analyticTaylorCoefficient (recentered ψ z))
    indicator (fun j=>cauchyProduct b (jetAt pref z) j+jetAt reg z j)=c*‖deriv ψ z‖ := by
  rw [indicator_real_eq] at hi
  have h := extended_of_real_positive a (hi.symm ▸ hc)
  rw [hi] at h
  let q := recentered ψ z
  let p := fun v : ℂ=>pref (z+v)
  let R := fun v : ℂ=>reg (z+v)
  have hq : AnalyticAt ℂ q 0 := recentered_analytic hψ
  have hq₀ : q 0=0 := by simp [q,recentered]
  have hqd : deriv q 0=deriv ψ z := by
    simpa [analyticTaylorCoefficient,jetAt,q] using recentered_taylor hψ 1
  have hpa : AnalyticAt ℂ p 0 := hp.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
  have hRa : AnalyticAt ℂ R 0 := hr.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
  have hp₀' : p 0≠0 := by simpa only [p,add_zero] using hp₀
  let b := composeCoefficients a (analyticTaylorCoefficient q)
  have hcompose : logarithmicIndicator b=ENNReal.ofReal (‖deriv ψ z‖*c) := by
    have H := analytic_coordinate_exact a hq hq₀ (hqd.symm ▸ hψ') hc.le h
    simpa only [hqd] using H
  have hnonneg := mul_nonneg (norm_nonneg (deriv ψ z)) hc.le
  have hprod := analytic_unit_exact b hpa hp₀' hnonneg hcompose
  obtain ⟨C,L,hC,hL,hbound⟩ := analyticTaylorCoefficient_geometric hRa
  have hadd := logarithmicIndicator_add_geometric (cauchyProduct b (analyticTaylorCoefficient p))
    (analyticTaylorCoefficient R) hC hL hbound
  have hlim := real_limsup_eq_of_indicator_eq _ hnonneg (hadd.trans hprod)
  rw [show analyticTaylorCoefficient p=jetAt pref z from translated_taylor pref z,
    show analyticTaylorCoefficient R=jetAt reg z from translated_taylor reg z] at hlim
  change indicator (fun j=>cauchyProduct b (jetAt pref z) j+jetAt reg z j)=c*‖deriv ψ z‖
  rw [indicator_real_eq,mul_comm c]
  exact hlim

theorem nonramified_coordinate {B C : ℂ→ℂ} {z₀ b : ℂ} (hB : AnalyticAt ℂ B z₀)
    (hC : AnalyticAt ℂ C z₀) (hB₀ : B z₀≠0) (hh : C z₀+B z₀=b) :
    let ψ := fun z=>(C z+B z-b)/B z
    AnalyticAt ℂ ψ z₀ ∧ ψ z₀=0 ∧ deriv ψ z₀=deriv (fun z=>C z+B z) z₀ / B z₀ := by
  have hsum : AnalyticAt ℂ (fun z=>C z+B z) z₀ := hC.add hB
  have ha : AnalyticAt ℂ (fun z=>(C z+B z-b)/B z) z₀ := (hsum.sub (analyticAt_const (v:=b))).div hB hB₀
  refine ⟨ha,by change (C z₀+B z₀-b)/B z₀=0;rw [hh,sub_self,zero_div],?_⟩
  have hd := ((hsum.differentiableAt.hasDerivAt.sub_const b).div hB.differentiableAt.hasDerivAt hB₀).deriv
  change deriv (fun z=>(C z+B z-b)/B z) z₀=(deriv (fun z=>C z+B z) z₀*B z₀-(C z₀+B z₀-b)*deriv B z₀)/(B z₀)^2 at hd
  rw [hh,sub_self,zero_mul,sub_zero] at hd
  exact hd.trans (by field_simp)

theorem preimage_side_neBot {ψ : ℂ→ℂ} {z₀ : ℂ} (hψ : AnalyticAt ℂ ψ z₀)
    (h₀ : ψ z₀=0) (hd : deriv ψ z₀≠0) {S : Set ℂ}
    (hray : ∀ᶠ ε : ℝ in 𝓝[>] 0,-(ε:ℂ)∈S) : (𝓝[ψ ⁻¹' S] z₀).NeBot := by
  let H := hψ.hasStrictDerivAt
  let φ := H.localInverse _ _ _ hd
  have hφ : AnalyticAt ℂ φ 0 := h₀ ▸ hψ.analyticAt_localInverse hd
  have hz : φ 0=z₀ := by simpa only [h₀] using (H.eventually_left_inverse hd).self_of_nhds
  have hright : ∀ᶠ w in 𝓝 (0:ℂ),ψ (φ w)=w := h₀ ▸ H.eventually_right_inverse hd
  let ray := fun ε : ℝ=>-(ε:ℂ)
  have hrt : Tendsto ray (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (show ContinuousAt ray (0:ℝ) from Complex.continuous_ofReal.continuousAt.neg).tendsto
    change Tendsto ray (𝓝 0) (𝓝 (-(0:ℂ))) at h
    simpa only [neg_zero] using h.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hcφ : Tendsto φ (𝓝 (0:ℂ)) (𝓝 z₀) := by simpa only [hz] using hφ.continuousAt.tendsto
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] 0,(φ∘ray) ε∈ψ ⁻¹' S := by
    filter_upwards [hray,hrt.eventually hright] with ε he hψφ
    show ψ (φ (ray ε))∈S
    rwa [hψφ]
  exact (tendsto_nhdsWithin_iff.mpr ⟨hcφ.comp hrt,hmem⟩).neBot

theorem physical_transport :
    Quantitative.physicalTransportTarget := by
  intro s F hF η hη z₀ B C pref reg hB hC hp hp₀ hr hB₀ hsum hd
  let b : ℂ := Real.cos (phase F)
  let ψ := fun z=>(C z+B z-b)/B z
  have hBne : B z₀≠0 := hB₀.symm ▸ Complex.slitPlane_ne_zero (admissible_chart_slit hF hη)
  obtain ⟨hψ,hzero,hder⟩ := nonramified_coordinate hB hC hBne hsum
  have hreg : deriv ψ z₀≠0 := hder.symm ▸ div_ne_zero hd hBne
  change (∀ᶠ z in 𝓝 z₀,B z=F.chart (ψ z) η) → _
  intro hchart
  obtain ⟨r,hr',hana,hray,hfull⟩ := whole_side_jets_of_collar hF hη
  let S := inwardDomain F η r
  let D := ψ ⁻¹' S
  let l := 𝓝[D] z₀
  have : l.NeBot := preimage_side_neBot hψ hzero hreg hray
  have hψzero : Tendsto ψ (𝓝 z₀) (𝓝 0) := by simpa only [hzero] using hψ.continuousAt.tendsto
  have hψS : Tendsto ψ l (𝓝[S] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hψzero.mono_left nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s:=D)⟩
  have hphys : ∀ᶠ z in 𝓝 z₀,(C z+B z-b)=F.chart (ψ z) η*ψ z := by
    filter_upwards [hchart,hB.continuousAt.eventually_ne hBne] with z hz hne
    change C z+B z-b=F.chart (ψ z) η*((C z+B z-b)/B z)
    rw [←hz]
    field_simp
  let f := Quantitative.transportedPhysical (full F η) pref ψ reg
  let a := boundaryJet F η
  let bφ := composeCoefficients a (analyticTaylorCoefficient (recentered ψ z₀))
  let w := fun j=>cauchyProduct bφ (jetAt pref z₀) j+jetAt reg z₀ j
  let physicalSide := {z : ℂ | 0<(C z+B z-b).im}
  have hsmall := hψzero.eventually (ball_mem_nhds (0:ℂ) hr')
  have hfilter : l=𝓝[physicalSide] z₀ := by
    apply nhdsWithin_eq_iff_eventuallyEqSet.mpr
    apply eventuallyEqSet_iff.mpr
    filter_upwards [hphys,hsmall] with z he hz
    change (‖ψ z‖<r ∧ 0<(F.chart (ψ z) η*ψ z).im) ↔ 0<(C z+B z-b).im
    rw [he]
    exact and_iff_right (mem_ball_zero_iff.mp hz)
  have hpSide : Tendsto ψ (𝓝[physicalSide] z₀) (𝓝[S] (0:ℂ)) := hfilter ▸ hψS
  have hG := hpSide.eventually hana
  have physicalLimits (j : ℕ) : Tendsto (fun z=>jetAt f z j) (𝓝[physicalSide] z₀) (𝓝 (w j)) :=
    sided_physical_normalization nhdsWithin_le_nhds hψ hp hr hG (fun m=>(hfull m).comp hpSide) j
  have ht (j : ℕ) : Tendsto (fun z=>jetAt f z j) l (𝓝 (w j)) := hfilter.symm ▸ physicalLimits j
  have hT : Quantitative.transportedJet f D z₀=w := funext (fun j=>(ht j).limUnder_eq)
  refine ⟨r,hr',?_,?_⟩
  · intro j
    rw [show Quantitative.transportedJet f D z₀ j=w j from congrFun hT j]
    exact ht j
  · rw [hT]
    have hconstant : 0 < indicatorConstant := by unfold indicatorConstant;positivity
    have he := transport_indicator_combined a hconstant (physical_indicator_individual hF hη) hψ hreg hp hp₀ hr
    change indicator w=_
    rw [hder] at he
    exact he

end
end LinIsing.UISDC.Negative.Transport
