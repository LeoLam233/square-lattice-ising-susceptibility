import IsingCommon.ISOExteriorContinuation
import IsingCommon.ISORegularEnergyTrace

/-! The actual inverse temperature coordinate E↦s on the positive slit.
The upper root gives one analytic representative across each interior
point of the cut, with the correct physical sheet on its upper side. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators ComplexConjugate

def upperTemperatureChart (p : Phase) (E : ℂ) : ℂ :=
  match p with
  | .high => upperRoot (E/2)
  | .low => (upperRoot (E/2))⁻¹

theorem half_energy_off_segment {E : ℂ} (hE : E∈slitEnergySet) : offSegment (E/2) := by
  rcases hE with hi|hr
  · left; simpa using hi
  · right; simp only [Complex.div_ofNat_re,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith

theorem physical_temperature_chart {E : ℂ} (hE : E∈slitEnergySet) (p : Phase) :
    AnalyticAt ℂ (temperatureChart p) E ∧ temperatureChart p E∈complexDomain p ∧ energy (temperatureChart p E)=E ∧ temperatureChart p E≠0 := by
  let u := diskRoot (E/2)
  have hw := half_energy_off_segment hE
  obtain ⟨hs,hu⟩ := diskRoot_spec hw
  have hn : u≠0 := dispersion_ne_zero hs
  have htr : u+u⁻¹=E := (dispersion_sum hs).trans (by ring)
  have ha : AnalyticAt ℂ (fun E : ℂ => diskRoot (E/2)) E := (diskRoot_analytic_offSegment hw).comp (f:=fun t : ℂ => t/2) analyticAt_id.div_const
  cases p with
  | high => exact ⟨ha,hu,htr,hn⟩
  | low => exact ⟨ha.inv hn,by change 1<‖u⁻¹‖; rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hn)).mpr hu,
        by change u⁻¹+(u⁻¹)⁻¹=E; rw [inv_inv,add_comm,htr],inv_ne_zero hn⟩

theorem inverse_off_axes_from_energy {x : ℝ} {s : ℂ} (h₀ : 0<x) (h₂ : x<2) (hs : ‖s‖=1) (he : energy s=(x:ℂ)) : offUnitAxes s := by
  have hn : s≠0 := by intro h; norm_num [h] at hs
  refine ⟨hs,?_⟩
  intro h
  have hp : (s^2-1)*(s^2+1)=0 := by linear_combination h
  rcases mul_eq_zero.mp hp with hh|hh
  · have hp' : (s-1)*(s+1)=0 := by linear_combination hh
    rcases mul_eq_zero.mp hp' with h|h
    · rw [sub_eq_zero.mp h] at he
      have hr := congrArg Complex.re he; norm_num [energy] at hr; linarith
    · have hh : s=-1 := by linear_combination h
      rw [hh] at he; have hr := congrArg Complex.re he; norm_num [energy] at hr; linarith
  · have hI : s⁻¹= -s := by field_simp; linear_combination hh
    have h0 : energy s=0 := by simp [energy,hI]
    have hx : x=0 := Complex.ofReal_eq_zero.mp (he.symm.trans h0)
    linarith

theorem upper_temperature_chart_germ (p : Phase) {x : ℝ} (hx : 0<x) (h₂ : x<2) :
    AnalyticAt ℂ (upperTemperatureChart p) (x:ℂ) ∧ offUnitAxes (upperTemperatureChart p (x:ℂ)) ∧
    energy (upperTemperatureChart p (x:ℂ))=(x:ℂ) ∧
    upperTemperatureChart p=ᶠ[𝓝[openUpper] (x:ℂ)] temperatureChart p := by
  let ψ := Real.arccos (x/2)
  have hψ₀ : 0<ψ := Real.arccos_pos.mpr (by linarith)
  have hψπ : ψ<Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hcos : (Real.cos ψ:ℂ)=(x:ℂ)/2 := by rw [show Real.cos ψ=x/2 from Real.cos_arccos (by linarith) (by linarith)]; push_cast; rfl
  let u := upperRoot ((x:ℂ)/2)
  have hs := upperRoot_solves ((x:ℂ)/2)
  have hn : u≠0 := dispersion_ne_zero hs
  have htr : energy u=(x:ℂ) := (dispersion_sum hs).trans (by ring)
  have hnorm : ‖u‖=1 := by
    dsimp [u]; rw [←hcos,upperRoot_at_angle_exp hψ₀ hψπ,Complex.exp_neg,norm_inv,Complex.norm_exp_ofReal_mul_I,inv_one]
  have ha := upperRoot_analyticAt_angle hψ₀ hψπ
  rw [hcos] at ha
  have hz : AnalyticAt ℂ (fun E : ℂ => upperRoot (E/2)) (x:ℂ) := ha.comp (f:=fun t : ℂ => t/2) analyticAt_id.div_const
  have hg := upperRoot_eq_diskRoot_near_angle hψ₀ hψπ
  rw [hcos] at hg
  have hmap : Tendsto (fun E : ℂ => E/2) (𝓝[openUpper] (x:ℂ)) (𝓝 ((x:ℂ)/2)) :=
    (continuous_id.div_const (2:ℂ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun E : ℂ => upperRoot (E/2))=ᶠ[𝓝[openUpper] (x:ℂ)] fun E => diskRoot (E/2) := by
    filter_upwards [hmap.eventually hg,self_mem_nhdsWithin (s:=openUpper)] with E hh hu
    apply hh
    have hi : 0<E.im := hu
    simp [hi]
  cases p with
  | high => exact ⟨hz,inverse_off_axes_from_energy hx h₂ hnorm htr,htr,heq⟩
  | low =>
    have htr' : energy u⁻¹=(x:ℂ) := by simpa only [energy,inv_inv,add_comm] using htr
    exact ⟨hz.inv hn,inverse_off_axes_from_energy hx h₂ (by change ‖u⁻¹‖=1; rw [norm_inv,hnorm,inv_one]) htr',htr',heq.inv⟩

end
end LinIsing.ISO
