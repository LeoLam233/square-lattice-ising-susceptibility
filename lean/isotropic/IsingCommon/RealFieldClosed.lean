import IsingCommon.RealExpansion

/-! Physical units: the inverse-temperature factor multiplies the connected
sum. The low-temperature derivative is from nonnegative magnetic fields. -/
namespace LinIsing.UISDC.RealSpin
noncomputable section
open RealPlane BoundaryJets.Physical Filter External MeasureTheory EnergyField Set
open scoped BigOperators Topology

theorem physical_magnetic_response
    (phase : Phase) {β Jx Jy : ℝ} (hβ : 0<β) (hx : 0<Jx) (hy : 0<Jy)
    (hph : realPhase phase (β*Jx) (β*Jy)) :
    let m:=thermalMagnetization β Jx Jy
    let χ:=β*(∑' v,realConnected phase (β*Jx) (β*Jy) v)
    (∀ u,Tendsto (boxMean β Jx Jy (fun _=>u) 0) atTop (𝓝 (m u))) ∧
    susceptibility phase (((β*Jx:ℝ):ℂ),((β*Jy:ℝ):ℂ)) =
      ((∑' v,realConnected phase (β*Jx) (β*Jy) v:ℝ):ℂ) ∧
    match phase with
    | .high => HasDerivAt m χ 0
    | .low => HasDerivWithinAt m χ (Ici 0) 0 :=
  EnergyField.energy_field_derivative real_spin_identification Four.finite_graph_ghs phase hβ hx hy hph

theorem physical_temperature_slice
    (phase : Phase) {t J r : ℝ} (ht : 0<t) (hJ : 0<J) (hr : 0<r)
    (hph : realPhase phase (t/2) (r*t/2)) :
    let β:=t/(2*J)
    let m:=thermalMagnetization β J (r*J)
    let χ:=β*∑' v,realConnected phase (t/2) (r*t/2) v
    (∀ u,Tendsto (boxMean β J (r*J) (fun _=>u) 0) atTop (𝓝 (m u))) ∧
      energySusceptibility phase r J (t:ℂ)=(χ:ℂ) ∧
      match phase with
      | .high => HasDerivAt m χ 0
      | .low => HasDerivWithinAt m χ (Ici 0) 0 :=
  EnergyField.temperature_slice_energy real_spin_identification Four.finite_graph_ghs phase ht hJ hr hph

end
end LinIsing.UISDC.RealSpin

