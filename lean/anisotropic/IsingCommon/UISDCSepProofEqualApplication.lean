import IsingCommon.UISDCSepProofScalarApplication
import IsingCommon.UISDCEqualProofTemperatureBoundary

/-! UISDC 2690–2738. Every equal-coupling normalized disk or exterior
germ, and every germ in the two physical temperature sheets with its
energy-field multiplier, is differentially transcendental. -/
namespace LinIsing.UISDC.SeparantProof
noncomputable section
open Set Filter Complex Targets Radial.Chart EqualRatio
open scoped Topology
set_option maxHeartbeats 800000

theorem equal_temperature_holomorphic (p : Phase) :
    AnalyticOnNhd ℂ (lineSusceptibility p 1) (sliceRegion p 1) ∧
    ∀ J : ℝ,AnalyticOnNhd ℂ (energySusceptibility p 1 J) (sliceRegion p 1) := by
  have h (t : ℂ) (ht : t∈sliceRegion p 1) : AnalyticAt ℂ (isoReduced p ∘ Complex.sinh) t := by
    have hs : Complex.sinh t∈ISO.complexDomain (shortPhase p):=by rw [←physical_scalar_image];exact ⟨t,ht,rfl⟩
    exact ((physical_equal_forms p).1 _ hs).comp analyticAt_sinh
  constructor
  · intro t ht
    exact (h t ht).congr (Filter.eventually_of_mem ((equal_line_open p).mem_nhds ht) (fun v hv => ((physical_equal_forms p).2.1 v hv).symm))
  · intro J t ht
    have ha : AnalyticAt ℂ (fun z : ℂ => z/(2*(J:ℂ))*(isoReduced p ∘ Complex.sinh) z) t:=
      analyticAt_id.div_const.mul (h t ht)
    exact ha.congr (Filter.eventually_of_mem ((equal_line_open p).mem_nhds ht) (fun v hv => ((physical_equal_forms p).2.2 J v hv).symm))

theorem manuscript_equal_temperature_germs (p : Phase) {t : ℂ} (ht : t∈sliceRegion p 1) :
    (differentialTranscendentalAt (lineSusceptibility p 1) t ∧ ¬ISO.hasRationalGermRelation (lineSusceptibility p 1) t) ∧
    ∀ J : ℝ,0<J → differentialTranscendentalAt (energySusceptibility p 1 J) t ∧ ¬ISO.hasRationalGermRelation (energySusceptibility p 1 J) t := by
  have hc:=(Lines.slice_topology one_pos p).1
  have hA:=equal_temperature_holomorphic p
  have hN:=manuscript_equal_temperature_boundary p
  exact ⟨differential_at_of_physical_arcs (equal_line_open p) hc hA.1.differentiableOn hN.1
    (fun r => (manuscript_equal_temperature_jets p r).1) ht,fun J hJ =>
    differential_at_of_physical_arcs (equal_line_open p) hc (hA.2 J).differentiableOn (hN.2 J hJ)
      (fun r => (manuscript_equal_temperature_jets p r).2 J hJ) ht⟩

end
end LinIsing.UISDC.SeparantProof
