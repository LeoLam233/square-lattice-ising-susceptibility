import IsingCommon.ISOUnitGridDensity
import IsingCommon.ISOPullbackGrowth
import IsingCommon.ISOExteriorBeta

/-! Transport the actual divergent derivative and all lower bounded ones
inside each physical temperature domain. Exclude extension at every
unit-circle point, including the four omitted axes, by density. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem temperature_domain_open (p : Phase) : IsOpen (complexDomain p) := by
  cases p with
  | high => exact isOpen_lt continuous_norm continuous_const
  | low => exact isOpen_lt continuous_const continuous_norm

theorem local_equality_inside_open {D : Set ℂ} (hD : IsOpen D) {z : ℂ} {f g : ℂ → ℂ} (h : f=ᶠ[𝓝[D] z] g) :
    ∀ᶠ w in 𝓝[D] z,f=ᶠ[𝓝 w] g := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhdsWithin_iff.mp h
  let V := ball z r ∩ D
  have hv : IsOpen V := isOpen_ball.inter hD
  exact Filter.eventually_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr)) self_mem_nhdsWithin)
    (fun w (hw : w∈V) => Filter.eventually_of_mem (hv.mem_nhds hw) (fun _ hu => he hu))

theorem extension_neighborhood {D : Set ℂ} {z : ℂ} {f : ℂ → ℂ} (h : extendsThrough D f z) :
    ∃ U : Set ℂ,IsOpen U ∧ z∈U ∧ ∀ w∈U,extendsThrough D f w := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhdsWithin_iff.mp he
  obtain ⟨t,ht,hT⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  let U := ball z r ∩ ball z t
  refine ⟨U,isOpen_ball.inter isOpen_ball,⟨mem_ball_self hr,mem_ball_self ht⟩,?_⟩
  intro w hw
  refine ⟨g,hT hw.2,Filter.eventually_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hw.1)) self_mem_nhdsWithin) (fun _ hv => hR hv)⟩

theorem grid_temperature_growth {p : Phase} {s : ℂ} {x : ℝ} {neg : Bool} (hs : offUnitAxes s)
    (hx : admittedGridEnergy p (criticalCharacter p neg) x) (hE : energy s=(signedBoundaryEnergy neg x:ℂ))
    {a f : ℂ → ℂ} (ha : AnalyticAt ℂ a s) (ha₀ : a s≠0)
    (hid : (fun u => a u*fullEnergy p .plus (energy u))=ᶠ[𝓝[complexDomain p] s] f) :
    ∃ n,leastResonantOrder p (criticalCharacter p neg) x n ∧ ∃ γ : ℝ → ℂ,
      Tendsto γ (𝓝[>] (0:ℝ)) (𝓝[complexDomain p] s) ∧ jetGrowth f γ (criticalOrder n) := by
  obtain ⟨ψ,hψ,hψ₀,hψE,hψD⟩ := inverse_energy_chart hs
  let u := physicalHalf p s
  obtain ⟨n,hn,ε,he,hν,hG⟩ := signed_resonance_growth p neg u hx
  let ν := fun t => signedPoint neg u (ray x ε t)
  let γ := fun t => ψ (ν t)
  have hν' : Tendsto ν (𝓝[>] (0:ℝ)) (𝓝[energyHalf u] (energy s)) := hE ▸ hν
  have hν₀ := hν'.mono_right nhdsWithin_le_nhds
  have hγ₀ : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 s) := hψ₀ ▸ hψ.continuousAt.tendsto.comp hν₀
  have hγ : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝[complexDomain p] s) := tendsto_nhdsWithin_iff.mpr ⟨hγ₀,hν'.eventually (hψD p)⟩
  have hright : (fun t => energy (γ t))=ᶠ[𝓝[>] (0:ℝ)] ν := hν₀.eventually hψE
  have hf : ∀ᶠ t in 𝓝[>] (0:ℝ),AnalyticAt ℂ (fullEnergy p .plus) (energy (γ t)) := by
    filter_upwards [hright,hν'.eventually (self_mem_nhdsWithin : energyHalf u∈𝓝[energyHalf u] (energy s))] with t ht hu
    rw [ht]
    apply fullEnergy_analytic p .plus
    apply Or.inl
    cases h : u
    · have hneg : (ν t).im<0 := by simpa [energyHalf,h] using hu
      exact hneg.ne
    · have hpos : 0<(ν t).im := by simpa [energyHalf,h] using hu
      exact hpos.ne'
  obtain ⟨hA,hA'⟩ := energy_derivative_nonzero hs
  have hv := unit_pullback_growth ha hA ha₀ hA' hγ₀ hf (jetGrowth_congr_path hright.symm hG)
  exact ⟨n,hn,γ,hγ,jetGrowth_congr_germs (hγ.eventually (local_equality_inside_open (temperature_domain_open p) hid)) hv⟩

theorem reduced_boundary_formula (p : Phase) {s : ℂ} (hs : offUnitAxes s) :
    (fun w => prefactor p w*fullEnergy p .plus (energy w))=ᶠ[𝓝 s] reduced p := by
  filter_upwards [eventually_ne_nhds (off_axes_ne_zero hs)] with w hw
  simp [reduced,hw]

theorem physical_reduced_boundary : ReducedBoundaryContract := by
  intro p s hs h
  obtain ⟨U,hU,hsU,he⟩ := extension_neighborhood h
  obtain ⟨z,hz,hax,neg,x,hgrid,hE⟩ := true_grid_in_unit_neighborhood p hs hU hsU
  obtain ⟨ha,h₀⟩ := physical_prefactor_unit p hax
  obtain ⟨n,_,γ,hγ,hg⟩ := grid_temperature_growth hax hgrid hE ha h₀
    ((reduced_boundary_formula p hax).filter_mono nhdsWithin_le_nhds)
  exact jetGrowth_obstructs_extension (temperature_domain_open p) hγ hg (he z hz)

theorem physical_field_boundary : PhysicalBoundaryContract := by
  intro J hJ
  constructor
  · intro s hs h
    obtain ⟨U,hU,hsU,he⟩ := extension_neighborhood h
    obtain ⟨z,hz,hax,neg,x,hgrid,hE⟩ := true_grid_in_unit_neighborhood .high hs hU hsU
    obtain ⟨ha,h₀⟩ := physical_prefactor_unit .high hax
    obtain ⟨hb,hb₀⟩ := high_beta_unit hJ hax
    have heq : (fun u => (highBeta J u*prefactor .high u)*fullEnergy .high .plus (energy u))=ᶠ[𝓝[complexDomain .high] z]
        (fun u => highBeta J u*reduced .high u) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (reduced_boundary_formula .high hax)] with u hu
      rw [mul_assoc,←hu]
    obtain ⟨n,_,γ,hγ,hg⟩ := grid_temperature_growth hax hgrid hE (hb.mul ha) (mul_ne_zero hb₀ h₀) heq
    exact jetGrowth_obstructs_extension (temperature_domain_open .high) hγ hg (he z hz)
  · intro s hs r hr β hβ h
    obtain ⟨U,hU,hsU,he⟩ := extension_neighborhood h
    obtain ⟨z,hz,hax,neg,x,hgrid,hE⟩ := true_grid_in_unit_neighborhood .low hs (hU.inter isOpen_ball)
      (show s∈U∩ball s r from ⟨hsU,mem_ball_self hr⟩)
    obtain ⟨b,hb,hb₀,hbβ⟩ := exterior_beta_unit_germ hJ hax isOpen_ball hz.2 hβ
    obtain ⟨ha,h₀⟩ := physical_prefactor_unit .low hax
    have heq : (fun u => (b u*prefactor .low u)*fullEnergy .low .plus (energy u))=ᶠ[𝓝[complexDomain .low] z]
        (fun u => β u*reduced .low u) := by
      filter_upwards [hbβ,mem_nhdsWithin_of_mem_nhds (reduced_boundary_formula .low hax)] with u hu hv
      rw [hu,mul_assoc,←hv]
    obtain ⟨n,_,γ,hγ,hg⟩ := grid_temperature_growth hax hgrid hE (hb.mul ha) (mul_ne_zero hb₀ h₀) heq
    exact jetGrowth_obstructs_extension (temperature_domain_open .low) hγ hg (he z hz.1)

end
end LinIsing.ISO
