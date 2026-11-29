import IsingCommon.ISOBirationalRelation
import IsingCommon.ISOSeriesOrigin
import IsingCommon.ISOSeparantReflection
import IsingCommon.ISOPhysicalSum

/-! Complete normalized high- and low-temperature germs. A relation at
w=0 on either series gives a nonzero E-jet relation at a genuine
positive real initial temperature on its own physical sheet. -/
namespace LinIsing.ISO
noncomputable section
open Filter Set Complex Metric MvPolynomial
open scoped Topology BigOperators

theorem normalized_reduced_formula (p : Phase) {s : ℂ} (hs : s≠0) (he : energy s≠0) :
    reduced p s=prefactor p s*normalizedSeries p (seriesReciprocal (energy s)) := by
  rw [normalizedSeries,ite_eq_right (fun h => (reciprocal_nonzero he h).elim)]
  change reduced p s=prefactor p s*fullEnergy p .plus (seriesReciprocal (seriesReciprocal (energy s)))
  simp [reciprocal_involutive,reduced,hs]

theorem normalized_statistical_identity (hpub : PublishedSiteExpansion) {p : Phase} {x : ℝ} (hx : x∈realInterval p) :
    (realSusceptibility p x:ℂ)=prefactor p (x:ℂ)*normalizedSeries p (seriesReciprocal (energy (x:ℂ))) := by
  have hpos : 0<x := by cases p with
    | high => exact hx.1
    | low => exact zero_lt_one.trans hx
  obtain ⟨he,_,_⟩ := original_physical_coordinate hx .particles
  have hn : energy (x:ℂ)≠0 := by
    intro h
    have hr := (positive_region_slit he).2
    rw [h] at hr; exact (lt_irrefl _ hr)
  exact (physical_reduced_identification hpub p x hx).2.trans (normalized_reduced_formula p (Complex.ofReal_ne_zero.mpr hpos.ne') hn)

theorem positive_temperature_at_small_reciprocal (p : Phase) {δ : ℝ} (hδ : 0<δ) :
    ∃ x∈realInterval p,seriesReciprocal (energy (x:ℂ))∈Metric.ball 0 δ := by
  let t := min 1 δ/2
  have ht : 0<t := half_pos (lt_min zero_lt_one hδ)
  have h₁ : t<1 := (half_lt_self (lt_min zero_lt_one hδ)).trans_le (min_le_left _ _)
  have h₂ : t<δ := (half_lt_self (lt_min zero_lt_one hδ)).trans_le (min_le_right _ _)
  let w := t/(2*(1+t^2))
  have hw : 0<w := by dsimp [w]; positivity
  have hw' : w<δ := (div_le_self ht.le (by nlinarith [sq_nonneg t] : 1≤2*(1+t^2))).trans_lt h₂
  have hc : seriesReciprocal (energy (t:ℂ))=(w:ℂ) := by
    have htc : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hE : energy (t:ℂ)=(1+(t:ℂ)^2)/(t:ℂ) := by
      unfold energy
      field_simp [htc]
      ring
    calc
      seriesReciprocal (energy (t:ℂ))=(2*((1+(t:ℂ)^2)/(t:ℂ)))⁻¹ := by rw [hE]; rfl
      _=(t:ℂ)/(2*(1+(t:ℂ)^2)) := by rw [←mul_div_assoc,inv_div]
      _=(w:ℂ) := by simp [w]
  have hB : seriesReciprocal (energy (t:ℂ))∈Metric.ball 0 δ := by simpa [hc,abs_of_pos hw] using hw'
  cases p with
  | high => exact ⟨t,⟨ht,h₁⟩,hB⟩
  | low =>
    refine ⟨t⁻¹,one_lt_inv_iff₀.mpr ⟨ht,h₁⟩,?_⟩
    simpa only [Complex.ofReal_inv,energy,inv_inv,add_comm] using hB

theorem normalized_no_germ_relation (p : Phase) : ¬hasGermRelation (normalizedSeries p) 0 := by
  rintro ⟨r,P,hP,hg⟩
  let G := normalizedSeries p
  let F := fullEnergy p .plus
  have hg₀ := (normalized_series_analytic_zero p).1
  have hg' : ∀ᶠ w in 𝓝 (0:ℂ),AnalyticAt ℂ G w ∧ eval (jetArguments r G w) P=0 := hg₀.eventually_analyticAt.and hg
  obtain ⟨δ,hδ,hU⟩ := Metric.mem_nhds_iff.mp hg'
  obtain ⟨x,hx,hw⟩ := positive_temperature_at_small_reciprocal p hδ
  let E := energy (x:ℂ)
  obtain ⟨he,_,_⟩ := original_physical_coordinate hx .particles
  have he0 : E≠0 := by
    intro h; have hr := (positive_region_slit he).2
    change 0<E.re at hr; rw [h] at hr; exact (lt_irrefl _ hr)
  have hf : AnalyticAt ℂ F E := fullEnergy_analytic p .plus E (positive_region_slit he).1
  obtain ⟨d,Q,hQ⟩ := clear_reciprocal_relation P
  have hne := reciprocal_relation_nonzero hQ hP
  apply (physical_no_germ_relation .particles (J:=1) zero_lt_one hx)
  refine ⟨r,Q,hne,?_⟩
  have hmap := (reciprocal_analytic he0).continuousAt.tendsto
  filter_upwards [eventually_ne_nhds he0,hf.eventually_analyticAt,hmap.eventually (isOpen_ball.mem_nhds hw)] with z hz hF hzU
  have hcomp : (fun u => G (seriesReciprocal u))=ᶠ[𝓝 z] F := by
    filter_upwards [eventually_ne_nhds hz] with u hu
    change normalizedSeries p (seriesReciprocal u)=F u
    rw [normalizedSeries,ite_eq_right (fun h => (reciprocal_nonzero hu h).elim)]
    exact congrArg F (reciprocal_involutive u)
  change eval (jetArguments r F z) Q=0
  rw [hQ G F z hz hF (hU hzU).1 hcomp,(hU hzU).2,mul_zero]

theorem physical_series_germ : SeriesGermContract :=
  fun p => ⟨(normalized_series_analytic_zero p).1,(normalized_series_analytic_zero p).2,normalized_no_germ_relation p⟩

theorem physical_series_dt : SeriesDTContract := fun p => (physical_series_germ p).2.2

end
end LinIsing.ISO
