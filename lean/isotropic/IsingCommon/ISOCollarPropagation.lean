import IsingCommon.ISOPositiveTemperatureChart
import IsingCommon.ISOProlongation

/-! Continue analytic jet polynomials from the original real-temperature
germ to the upper positive-energy collar on its fixed physical sheet,
and conversely return a zero germ by the same identity theorem. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MvPolynomial
open scoped Topology BigOperators

def positiveEnergyRegion : Set ℂ := {z | 2<z.re}∪({z | 0<z.re}∩openUpper)

theorem positive_region_geometry : IsOpen positiveEnergyRegion ∧ IsPreconnected positiveEnergyRegion := by
  let A : Set ℂ := {z | 2<z.re}
  let B : Set ℂ := {z | 0<z.re}∩openUpper
  have hA : Convex ℝ A := convex_halfSpace_re_gt _
  have hB : Convex ℝ B := (convex_halfSpace_re_gt _).inter (convex_halfSpace_im_gt _)
  have hz : (3+I:ℂ)∈A∩B := by norm_num [A,B,openUpper,Complex.add_re,Complex.add_im]
  exact ⟨(isOpen_lt continuous_const continuous_re).union ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)),IsPreconnected.union _ hz.1 hz.2 hA.isPreconnected hB.isPreconnected⟩

theorem positive_region_slit {E : ℂ} (h : E∈positiveEnergyRegion) : E∈slitEnergySet ∧ 0<E.re := by
  rcases h with h|h
  · exact ⟨Or.inr ((show 2<E.re from h).trans_le (le_abs_self _)),by linarith [show 2<E.re from h]⟩
  · exact ⟨Or.inl (show 0<E.im from h.2).ne',h.1⟩

theorem high_beta_analytic_right (J : ℝ) {s : ℂ} (hs : 0<s.re) : AnalyticAt ℂ (highBeta J) s := by
  have hsl : 1+s^2∈Complex.slitPlane := by
    by_cases hi : s.im=0
    · left; simp [pow_two,Complex.add_re,Complex.mul_re,hi]; positivity
    · right; simp [pow_two,Complex.add_im,Complex.mul_im]; rw [show s.re*s.im+s.im*s.re=(s.re+s.re)*s.im by ring]; exact mul_ne_zero (by linarith : s.re+s.re≠0) hi
  have ha : AnalyticAt ℂ highExponential s := analyticAt_id.add ((analyticAt_const.add (analyticAt_id.pow 2)).cpow analyticAt_const hsl)
  have hL : highExponential s∈Complex.slitPlane := by
    by_cases hi : s.im=0
    · have hr : s=(s.re:ℂ) := Complex.ext rfl hi
      left
      change 0<(s+betaRadical s).re
      rw [hr,real_beta_radical,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re]
      linarith [Real.sqrt_nonneg (1+s.re^2)]
    · exact (nonreal_exponential_data hi (high_exp_equation s)).2.2
  exact (ha.clog hL).div_const

theorem energy_positive_re {s : ℂ} (h : 0<(energy s).re) : 0<s.re := by
  have he : (energy s).re=s.re*(1+(Complex.normSq s)⁻¹) := by simp [energy,Complex.inv_re,div_eq_mul_inv]; ring
  rw [he] at h
  exact pos_of_mul_pos_left h (by linarith [inv_nonneg.mpr (Complex.normSq_nonneg s)])

theorem coordinate_on_region (p : Phase) (o : Observable) (J : ℝ) {E : ℂ} (hE : E∈positiveEnergyRegion) :
    AnalyticAt ℂ (collarCoordinate p o) E ∧ AnalyticAt ℂ (susceptibilityGerm p J o) (collarCoordinate p o E) := by
  obtain ⟨hs,hpos⟩ := positive_region_slit hE
  obtain ⟨ha,hd,he,_⟩ := physical_temperature_chart hs p
  have hre : 0<(temperatureChart p E).re := energy_positive_re (by rw [he]; exact hpos)
  cases o with
  | particles => exact ⟨analyticAt_id,fullEnergy_analytic p .plus E hs⟩
  | reduced => exact ⟨ha,(physical_domains.1 p) _ hd⟩
  | physical => exact ⟨ha,(high_beta_analytic_right J hre).mul ((physical_domains.1 p) _ hd)⟩

theorem chart_recovers_temperature {p : Phase} {s : ℂ} (hd : s∈complexDomain p) (hn : s≠0) :
    temperatureChart p (energy s)=s := by
  have h1 : ‖s‖≠1 := by cases p with
    | high => exact (show ‖s‖<1 from hd).ne
    | low => exact (show 1<‖s‖ from hd).ne'
  have hs := half_energy_off_segment (energy_mem_slit hn h1)
  have hu : solvesDispersion (energy s/2) s := dispersion_of_sum hn (by unfold energy; ring)
  cases p with
  | high => exact diskRoot_unique hs hu hd
  | low =>
    change (diskRoot (energy s/2))⁻¹=s
    rw [diskRoot_unique hs (dispersion_inverse hu) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (show 1<‖s‖ from hd)),inv_inv]

theorem original_physical_coordinate {p : Phase} {x : ℝ} (hx : x∈realInterval p) (o : Observable) :
    energy (x:ℂ)∈positiveEnergyRegion ∧ collarCoordinate p o (energy (x:ℂ))=initialCoordinate x o ∧
      (initialCoordinate x o∈Set.range (collarCoordinate p o)) := by
  have hpos : 0<x := by cases p with
    | high => exact hx.1
    | low => exact zero_lt_one.trans hx
  have hxD : (x:ℂ)∈complexDomain p := by cases p with
    | high => change ‖(x:ℂ)‖<1; simpa [abs_of_pos hpos] using hx.2
    | low => change 1<‖(x:ℂ)‖; simpa [abs_of_pos hpos] using (show 1<x from hx)
  have he : energy (x:ℂ)∈positiveEnergyRegion := Or.inl (by
    change 2<(energy (x:ℂ)).re
    rw [show energy (x:ℂ)=((x+x⁻¹:ℝ):ℂ) by simp [energy],Complex.ofReal_re]
    exact energy_real_gt_two hx)
  have hcoord : collarCoordinate p o (energy (x:ℂ))=initialCoordinate x o := by
    cases o with
    | particles => rfl
    | reduced | physical => exact chart_recovers_temperature hxD (Complex.ofReal_ne_zero.mpr hpos.ne')
  exact ⟨he,hcoord,_,hcoord⟩

theorem carry_zero_to_collar {p : Phase} (o : Observable) {x : ℝ} (hx : x∈realInterval p) {F : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ (fun E => F (collarCoordinate p o E)) positiveEnergyRegion)
    (h : F=ᶠ[𝓝 (initialCoordinate x o)] fun _ => 0) :
    EqOn (fun E => F (collarCoordinate p o E)) (fun _ => 0) positiveEnergyRegion := by
  obtain ⟨he,hh,_⟩ := original_physical_coordinate hx o
  have hf := (coordinate_on_region p o 1 he).1.continuousAt.tendsto
  rw [hh] at hf
  exact ha.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) positive_region_geometry.2 he (hf.eventually h)

theorem zero_collar_returns {p : Phase} (o : Observable) {x : ℝ} (hx : x∈realInterval p) {F : ℂ → ℂ}
    (h : EqOn (fun E => F (collarCoordinate p o E)) (fun _ => 0) positiveEnergyRegion) :
    F=ᶠ[𝓝 (initialCoordinate x o)] fun _ => 0 := by
  obtain ⟨he,_,_⟩ := original_physical_coordinate hx o
  have hpos : 0<x := by cases p with
    | high => exact hx.1
    | low => exact zero_lt_one.trans hx
  have hn : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hdom : (x:ℂ)∈complexDomain p := by cases p with
    | high => change ‖(x:ℂ)‖<1; simpa [abs_of_pos hpos] using hx.2
    | low => change 1<‖(x:ℂ)‖; simpa [abs_of_pos hpos] using (show 1<x from hx)
  have hmap : Tendsto energy (𝓝 (x:ℂ)) (𝓝 (energy (x:ℂ))) := ((analyticAt_id.add (analyticAt_id.inv hn) : AnalyticAt ℂ energy (x:ℂ))).continuousAt.tendsto
  cases o with
  | particles => exact Filter.eventually_of_mem (positive_region_geometry.1.mem_nhds he) (fun _ hs => h hs)
  | reduced | physical =>
    filter_upwards [hmap.eventually (positive_region_geometry.1.mem_nhds he),(temperature_domain_open p).mem_nhds hdom,eventually_ne_nhds hn] with s hE hd hn
    have hh : F (temperatureChart p (energy s))=0 := h hE
    rwa [chart_recovers_temperature hd hn] at hh

end
end LinIsing.ISO
