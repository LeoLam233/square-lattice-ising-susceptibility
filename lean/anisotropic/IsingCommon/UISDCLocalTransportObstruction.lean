import IsingCommon.UISDCLocalPhysicalTransport

/-! The formal Taylor radius in the physical coordinate, and the precise
componentwise obstruction on its actual side (2673–2678). -/
namespace LinIsing.UISDC.Negative.Transport
noncomputable section
open Set Filter Complex Metric
open scoped Topology ENNReal

theorem zero_radius_of_positive_indicator {a : ℕ→ℂ} (hi : 0 < indicator a) :
    (FormalMultilinearSeries.ofScalars ℂ a).radius=0 := by
  by_contra hne
  have hpos := pos_iff_ne_zero.mpr hne
  obtain ⟨R,hR₀,hR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  have hr : 0<R := by exact_mod_cast hR₀
  obtain ⟨C,hC,hbound⟩ := (FormalMultilinearSeries.ofScalars ℂ a).norm_le_div_pow_of_pos_of_lt_radius hr hR
  have hg : ∀ j,‖a j‖≤C*((R:ℝ)⁻¹)^j := by
    intro j
    simpa only [FormalMultilinearSeries.ofScalars_norm,div_eq_mul_inv,inv_pow] using hbound j
  have hz := (weightedRoot_tendsto_zero_of_geometric_bound a hC (inv_nonneg.mpr R.coe_nonneg) hg).limsup_eq
  rw [indicator_real_eq,hz] at hi
  exact lt_irrefl _ hi

theorem analytic_extension_test {f : ℂ→ℂ} {D : Set ℂ} {z₀ : ℂ}
    (hopen : ∀ᶠ z in 𝓝 z₀,z∈D → D∈𝓝 z) (a : ℕ→ℂ)
    (hjets : ∀ j,Tendsto (fun z=>jetAt f z j) (𝓝[D] z₀) (𝓝 (a j)))
    (hi : 0 < indicator a) : ¬ExtendsOnComponent f D z₀ := by
  rintro ⟨U,hU,hu,g,hg,x,_,hcl,heq⟩
  let C := connectedComponentIn (D∩U) x
  have : (𝓝[C] z₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hsub : C⊆D∩U := connectedComponentIn_subset _ _
  have hCD : 𝓝[C] z₀≤𝓝[D] z₀ := nhdsWithin_mono _ (hsub.trans inter_subset_left)
  have ha : AnalyticAt ℂ g z₀ := hg.analyticAt (hU.mem_nhds hu)
  have hloc : ∀ᶠ z in 𝓝[C] z₀,g=ᶠ[𝓝 z] f := by
    filter_upwards [hopen.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=C)] with z hloc hz
    have hzu := hsub hz
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (hloc hzu.1) (hU.mem_nhds hzu.2))
    have hball := (convex_ball z r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr) hb
    rw [←connectedComponentIn_eq hz] at hball
    exact Filter.eventually_of_mem (ball_mem_nhds z hr) (fun y hy=>heq (hball hy))
  have hcoef : a=jetAt g z₀ := by
    funext j
    have h := ((jetAt_continuous ha j).tendsto.mono_left (show 𝓝[C] z₀≤𝓝 z₀ from nhdsWithin_le_nhds)).congr' (by
      filter_upwards [hloc] with z hz
      exact congrArg (fun x : ℂ=>x/(j.factorial:ℂ)) (hz.iteratedDeriv_eq j))
    exact tendsto_nhds_unique ((hjets j).mono_left hCD) h
  obtain ⟨M,R,hM,hR,hbound⟩ := analyticTaylorCoefficient_geometric
    (ha.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero z₀))
  change ∀ n,‖analyticTaylorCoefficient (fun u=>g (z₀+u)) n‖≤M*R^n at hbound
  rw [translated_taylor,←hcoef] at hbound
  have hz := (weightedRoot_tendsto_zero_of_geometric_bound a hM hR hbound).limsup_eq
  rw [indicator_real_eq,hz] at hi
  exact lt_irrefl _ hi

theorem physical_curve_obstruction {s : ℕ} {F : Family s}
    (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) {z₀ : ℂ} {B C pref reg : ℂ→ℂ}
    (hB : AnalyticAt ℂ B z₀) (hC : AnalyticAt ℂ C z₀) (hp : AnalyticAt ℂ pref z₀)
    (hp₀ : pref z₀≠0) (hr : AnalyticAt ℂ reg z₀)
    (hb₀ : B z₀=F.chart 0 η) (hh : C z₀+B z₀=(Real.cos (phase F):ℂ))
    (hd : deriv (fun z=>C z+B z) z₀≠0) :
    let b : ℂ := Real.cos (phase F)
    let ψ := fun z=>(C z+B z-b)/B z
    (∀ᶠ z in 𝓝 z₀,B z=F.chart (ψ z) η) →
    ∃ r>0,let D := ψ ⁻¹' inwardDomain F η r
      let f := Quantitative.transportedPhysical (full F η) pref ψ reg
      (∀ j,Tendsto (fun z=>jetAt f z j) (𝓝[D] z₀) (𝓝 (Quantitative.transportedJet f D z₀ j))) ∧
      indicator (Quantitative.transportedJet f D z₀)=indicatorConstant*‖deriv (fun z=>C z+B z) z₀/B z₀‖ ∧
      (FormalMultilinearSeries.ofScalars ℂ (Quantitative.transportedJet f D z₀)).radius=0 ∧
      ¬ExtendsOnComponent f D z₀ := by
  let b : ℂ := Real.cos (phase F)
  let ψ := fun z=>(C z+B z-b)/B z
  have hBne : B z₀≠0 := hb₀.symm ▸ Complex.slitPlane_ne_zero (admissible_chart_slit hF hη)
  have hψ := (nonramified_coordinate hB hC hBne hh).1
  change (∀ᶠ z in 𝓝 z₀,B z=F.chart (ψ z) η) → _
  intro hchart
  obtain ⟨r,hR,hlim,htype⟩ := physical_transport s F hF η hη z₀ B C pref reg hB hC hp hp₀ hr hb₀ hh hd hchart
  let D := ψ ⁻¹' inwardDomain F η r
  let f := Quantitative.transportedPhysical (full F η) pref ψ reg
  let a := Quantitative.transportedJet f D z₀
  have hi : 0 < indicator a := htype.symm ▸ (mul_pos (show 0 < indicatorConstant by unfold indicatorConstant;positivity)
    (norm_pos_iff.mpr (div_ne_zero hd hBne)))
  have hchartnear := hchart.eventually_nhds
  have hopen : ∀ᶠ z in 𝓝 z₀,z∈D → D∈𝓝 z := by
    filter_upwards [hψ.eventually_analyticAt,hB.eventually_analyticAt,hchartnear] with z haz hBz heq hz
    have hcont : ContinuousAt (fun w=>(B w*ψ w).im) z := Complex.continuous_im.continuousAt.comp (hBz.continuousAt.mul haz.continuousAt)
    have hz' : 0<(B z*ψ z).im := heq.self_of_nhds.symm ▸ hz.2
    have hnorm := haz.continuousAt.eventually (isOpen_ball.mem_nhds (show ψ z∈ball (0:ℂ) r from mem_ball_zero_iff.mpr hz.1))
    filter_upwards [hnorm,hcont.eventually (Ioi_mem_nhds hz'),heq] with u hru hiu hBu
    exact ⟨mem_ball_zero_iff.mp hru,hBu ▸ hiu⟩
  refine ⟨r,hR,hlim,htype,zero_radius_of_positive_indicator hi,?_⟩
  exact analytic_extension_test hopen a hlim hi

end
end LinIsing.UISDC.Negative.Transport
