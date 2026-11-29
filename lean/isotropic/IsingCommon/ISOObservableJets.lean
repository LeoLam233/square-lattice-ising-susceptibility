import IsingCommon.ISOCollarPropagation

/-! On the upper positive-energy collar, the temperature-coordinate
derivatives of X and βX are evaluated in the physical s coordinate.
They are not derivatives of the inverse-coordinate composition. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def particleMultiplier (p : Phase) (J : ℝ) (field : Bool) (s : ℂ) : ℂ :=
  if field then highBeta J s*prefactor p s else prefactor p s

def temperatureObservable (p : Phase) (J : ℝ) (field : Bool) (s : ℂ) : ℂ :=
  if field then highBeta J s*reduced p s else reduced p s

theorem physical_prefactor_analytic_domain (p : Phase) {s : ℂ} (hd : s∈complexDomain p) (hn : s≠0) :
    AnalyticAt ℂ (prefactor p) s := by
  cases p with
  | high => exact (high_root_factor_analytic (show ‖s‖<1 from hd)).div analyticAt_id hn
  | low => exact (high_root_factor_analytic (s:=s⁻¹) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (show 1<‖s‖ from hd))).comp (f:=fun z : ℂ => z⁻¹) (analyticAt_id.inv hn)

theorem observable_multiplier_eq (p : Phase) (J : ℝ) (field : Bool) {s : ℂ} (hn : s≠0) :
    temperatureObservable p J field=ᶠ[𝓝 s] (fun z => particleMultiplier p J field z*fullEnergy p .plus (energy z)) := by
  filter_upwards [eventually_ne_nhds hn] with w hw
  cases field <;> simp [temperatureObservable,particleMultiplier,reduced,hw,mul_assoc]

theorem multiplier_unit (p : Phase) {J : ℝ} (hJ : 0<J) (field : Bool) {s : ℂ} (hs : offUnitAxes s) :
    AnalyticAt ℂ (particleMultiplier p J field) s ∧ particleMultiplier p J field s≠0 := by
  obtain ⟨ha,hb⟩ := physical_prefactor_unit p hs
  cases field with
  | false => exact ⟨ha,hb⟩
  | true =>
    obtain ⟨hc,hd⟩ := high_beta_unit hJ hs
    exact ⟨hc.mul ha,mul_ne_zero hd hb⟩

theorem physical_observable_jet (p : Phase) (J : ℝ) (field : Bool) {E : ℂ} (hE : E∈positiveEnergyRegion) (j : ℕ) :
    iteratedDeriv j (temperatureObservable p J field) (temperatureChart p E)=
      ∑ i∈Finset.range (j+1),chainCoefficient (particleMultiplier p J field) energy j i (temperatureChart p E)*iteratedDeriv i (fullEnergy p .plus) E := by
  obtain ⟨hs,hp⟩ := positive_region_slit hE
  obtain ⟨_,hd,he,hn⟩ := physical_temperature_chart hs p
  have h0 := physical_prefactor_analytic_domain p hd hn
  have ha : AnalyticAt ℂ (particleMultiplier p J field) (temperatureChart p E) := by
    cases field with
    | false => exact h0
    | true => exact (high_beta_analytic_right J (energy_positive_re (by rw [he]; exact hp))).mul h0
  have hF : AnalyticAt ℂ (fullEnergy p .plus) (energy (temperatureChart p E)) := by rw [he]; exact fullEnergy_analytic p .plus E hs
  rw [(observable_multiplier_eq p J field hn).iteratedDeriv_eq j,analytic_product_chain_jet (particleMultiplier p J field) energy (fullEnergy p .plus) j ha (analyticAt_id.add (analyticAt_id.inv hn)) hF,he]

theorem upper_positive_region {x : ℝ} (hx : 0<x) : ∀ᶠ E in 𝓝[openUpper] (x:ℂ),E∈positiveEnergyRegion := by
  have hr : ∀ᶠ E : ℂ in 𝓝 (x:ℂ),0<E.re := continuousAt_const.eventually_lt continuous_re.continuousAt hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds hr,self_mem_nhdsWithin] with E hp hi
  exact Or.inr ⟨hp,hi⟩

theorem temperature_chart_upper_limit (p : Phase) {x : ℝ} (hx : 0<x) (h₂ : x<2) :
    Tendsto (temperatureChart p) (𝓝[openUpper] (x:ℂ)) (𝓝 (upperTemperatureChart p (x:ℂ))) := by
  obtain ⟨ha,_,_,he⟩ := upper_temperature_chart_germ p hx h₂
  exact (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he

theorem physical_observable_traces (p : Phase) {J : ℝ} (hJ : 0<J) (r : ℕ) :
    ∃ a b : ℝ,0<a ∧ a<b ∧ b<2 ∧ ∀ (o : Observable) (j : ℕ),j≤r → ∃ T : ℝ → ℂ,
      ContinuousOn T (Ioo a b) ∧ ∀ x∈Ioo a b,Tendsto (fun E => iteratedDeriv j (susceptibilityGerm p J o) (collarCoordinate p o E))
        (𝓝[openUpper] (x:ℂ)) (𝓝 (T x)) := by
  classical
  obtain ⟨a,b,ha,hab,hb,hT⟩ := physical_regular_energy_traces p r
  have H (j : ℕ) : ∃ f : ℝ → ℂ,j≤r → realJetTrace (fullEnergy p .plus) j a b f := by
    by_cases h : j≤r
    · obtain ⟨f,hf⟩ := hT j h; exact ⟨f,fun _ => hf⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose T hT using H
  let S := fun x : ℝ => upperTemperatureChart p (x:ℂ)
  have hf (field : Bool) (j : ℕ) (hj : j≤r) : ∃ t : ℝ → ℂ,ContinuousOn t (Ioo a b) ∧
      ∀ x∈Ioo a b,Tendsto (fun E => iteratedDeriv j (temperatureObservable p J field) (temperatureChart p E)) (𝓝[openUpper] (x:ℂ)) (𝓝 (t x)) := by
    let C := chainCoefficient (particleMultiplier p J field) energy j
    let t := fun x => ∑ i∈Finset.range (j+1),C i (S x)*T i x
    have hA {x : ℝ} (hx : x∈Ioo a b) i : AnalyticAt ℂ (C i) (S x) := by
      have hs := (upper_temperature_chart_germ p (ha.trans hx.1) (hx.2.trans hb)).2.1
      exact chain_coefficient_analytic (multiplier_unit p hJ field hs).1 (energy_derivative_nonzero hs).1 j i
    refine ⟨t,?_,?_⟩
    · apply continuousOn_finsetSum
      intro i hi
      apply ContinuousOn.mul _ (hT i (by have := Finset.mem_range.mp hi; omega)).1
      intro x hx
      exact ((hA hx i).continuousAt.comp ((upper_temperature_chart_germ p (ha.trans hx.1) (hx.2.trans hb)).1.continuousAt.comp continuous_ofReal.continuousAt)).continuousWithinAt
    · intro x hx
      have h₀ := ha.trans hx.1
      have h₂ := hx.2.trans hb
      have hlim (i : ℕ) (hi : i∈Finset.range (j+1)) :=
        ((hA hx i).continuousAt.tendsto.comp (temperature_chart_upper_limit p h₀ h₂)).mul ((hT i (by have := Finset.mem_range.mp hi; omega)).2 x hx)
      apply (tendsto_finsetSum _ hlim).congr'
      exact (upper_positive_region h₀).mono (fun E he => (physical_observable_jet p J field he j).symm)
  refine ⟨a,b,ha,hab,hb,?_⟩
  intro o j hj
  cases o with
  | particles => exact ⟨T j,hT j hj⟩
  | reduced => exact hf false j hj
  | physical => exact hf true j hj

end
end LinIsing.ISO
