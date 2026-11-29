import IsingCommon.UISDCFiberRegularDensity
import IsingCommon.UISDCFaceSwap

noncomputable section
namespace LinIsing.UISDC.RegularFace
open Set Filter Metric Real Complex
open scoped Topology
namespace Fiber

def rawPhase : Phase → Set Coupling
  | .high => highDomain
  | .low => lowDomain

theorem raw_phase_frontier_swap (phase : Phase) (U : Coupling) :
    U.swap∈frontier (rawPhase phase) ↔ U∈frontier (rawPhase phase) := by
  let f := Homeomorph.prodComm ℂ ℂ
  have he : f ⁻¹' rawPhase phase=rawPhase phase := by
    ext U
    cases phase <;> change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _) <;> tauto
  have h := f.preimage_frontier (rawPhase phase)
  rw [he] at h
  exact Set.ext_iff.mp h U

theorem swap_regular (U : Coupling) (h : regular U) : regular U.swap := by
  rcases h with ⟨hx,hu,h₁|h₂⟩
  · exact ⟨hu,hx,Or.inr h₁⟩
  · exact ⟨hu,hx,Or.inl h₂⟩

theorem return_from_swap (phase : Phase) (U : Coupling)
    (h : U.swap∈closure (frontier (rawPhase phase) ∩ {J | regular J})) :
    U∈closure (frontier (rawPhase phase) ∩ {J | regular J}) := by
  have hm : MapsTo (@Prod.swap ℂ ℂ) (frontier (rawPhase phase) ∩ {J | regular J})
      (frontier (rawPhase phase) ∩ {J | regular J}) :=
    fun J hJ=> ⟨(raw_phase_frontier_swap phase J).mpr hJ.1,swap_regular J hJ.2⟩
  simpa only [Prod.swap_swap] using hm.closure continuous_swap h

theorem raw_density (phase : Phase) (U : Coupling) (hU : U∈frontier (rawPhase phase)) :
    U∈closure (frontier (rawPhase phase) ∩ {J | regular J}) := by
  cases phase with
  | high =>
    rcases high_boundary_active_face hU with h|h
    · exact high_first_density hU h
    · exact return_from_swap .high U (high_first_density ((raw_phase_frontier_swap .high U).mpr hU) h)
  | low =>
    rcases low_boundary_active_face hU with h|h
    · exact low_first_density hU h
    · exact return_from_swap .low U (low_first_density ((raw_phase_frontier_swap .low U).mpr hU) h)

theorem phase_coordinates (phase : Phase) : rawPhase phase=halveMap ⁻¹' phaseDomain phase := by
  cases phase
  · exact raw_high_eq
  · exact raw_low_eq

end Fiber

def regularPoint (K : Coupling) := (z K).re≠0 ∧ (w K).re≠0 ∧
    ((F₁ K=0 ∧ F₂ K≠0) ∨ (F₂ K=0 ∧ F₁ K≠0))

theorem physical_regular_density (phase : Phase) :
    frontier (phaseDomain phase)⊆closure (frontier (phaseDomain phase) ∩ {K | regularPoint K}) := by
  let f := doubleHomeo.symm
  have hf : Fiber.rawPhase phase=f ⁻¹' phaseDomain phase := Fiber.phase_coordinates phase
  have hfr : f ⁻¹' frontier (phaseDomain phase)=frontier (Fiber.rawPhase phase) := by rw [f.preimage_frontier,hf]
  have hm : MapsTo f (frontier (Fiber.rawPhase phase) ∩ {U | Fiber.regular U})
      (frontier (phaseDomain phase) ∩ {K | regularPoint K}) := by
    intro U hU
    refine ⟨(Set.ext_iff.mp hfr U).mpr hU.1,?_⟩
    change regularPoint (halveMap U)
    have hreg : Fiber.regular U := hU.2
    simpa only [regularPoint,F₁,F₂,Fiber.halve_z,Fiber.halve_w,Fiber.regular,Fiber.F1,Fiber.F2,WholeSpectrum.factor] using hreg
  intro K hK
  have hi : doubleHomeo K∈frontier (Fiber.rawPhase phase) := by
    rw [←hfr]
    change doubleHomeo.symm (doubleHomeo K)∈frontier (phaseDomain phase)
    simpa using hK
  have h := hm.closure f.continuous (Fiber.raw_density phase _ hi)
  simpa only [f,Homeomorph.symm_apply_apply] using h
end LinIsing.UISDC.RegularFace
