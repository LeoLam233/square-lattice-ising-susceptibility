import IsingCommon.UISDCEqualProofPhysicalSeed
import IsingCommon.UISDCManuscriptFieldResponse

/-! UISDC 1068–1145, 1151–1221 and the equal-coupling energy response.
Specialize the actual all-coupling plus-box field differentiation with
the unreduced energy field. The diagonal Hamiltonian identities identify
the identical finite laws, infinite magnetization and lattice sum. -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Filter Set Complex
open _root_.BoundaryJets.Physical
open scoped Topology
set_option maxHeartbeats 1200000

theorem equal_connected_lattice {phase : Phase} {s : ℝ} (hs : s∈ISO.realInterval (shortPhase phase)) :
    realConnected phase (ISO.reducedCoupling s) (ISO.reducedCoupling s)=ISO.realConnected (shortPhase phase) s := by
  let x:=ISO.reducedCoupling s
  have hm:=(diagonal_spectral_data hs).2.2.2.2
  funext z
  have hp : realTwoSpin x x z=ISO.infinitePair s z := by
    unfold realTwoSpin ISO.infinitePair
    rw [show finiteTwoSpin x x z=ISO.finitePair s z from funext fun L => (diagonal_finite_pair s z L).symm]
  change realTwoSpin x x z-realSquaredMagnetization phase (External.realP x x)=_
  rw [hp,hm]
  rfl

theorem equal_temperature_field {phase : Phase} {s J : ℝ} (hJ : 0<J)
    (hs : s∈ISO.realInterval (shortPhase phase)) (ongp : External.publishedONGP)
    (ghs : Graph.publishedFiniteGraphGHS) :
    let β:=ISO.realBeta J s
    let χ:=β*ISO.realSusceptibility (shortPhase phase) s
    (∀ u,Tendsto (ISO.finiteMagnetization J s u) atTop (𝓝 (ISO.infiniteMagnetization J s u))) ∧
      energySusceptibility phase 1 J (Real.arsinh s:ℝ)= (χ:ℂ) ∧
      match phase with
      | .high => HasDerivAt (ISO.infiniteMagnetization J s) χ 0
      | .low => HasDerivWithinAt (ISO.infiniteMagnetization J s) χ (Ici 0) 0 := by
  let β:=ISO.realBeta J s
  let t:=Real.arsinh s
  let x:=ISO.reducedCoupling s
  obtain ⟨hs₀,hdom,_⟩:=diagonal_interval hs
  have ht : 0<t := Real.arsinh_pos_iff.mpr hs₀
  have hph : realPhase phase (t/2) (1*t/2) := by
    simpa only [one_mul] using real_diagonal_data hs₀ phase hdom
  have hh:=EnergyField.temperature_slice_energy ongp ghs phase (r:=1) ht hJ zero_lt_one hph
  have hseq (u : ℝ) : boxMean β J J (fun _=>u) 0=ISO.finiteMagnetization J s u := by
    funext L
    exact (diagonal_finite_field s J u hJ.ne' L).symm
  have hm : EnergyField.thermalMagnetization β J J=ISO.infiniteMagnetization J s := by
    funext u
    exact congrArg (limUnder atTop) (hseq u)
  have hχ : (∑' z,realConnected phase x x z)=ISO.realSusceptibility (shortPhase phase) s := by
    rw [show realConnected phase x x=ISO.realConnected (shortPhase phase) s from equal_connected_lattice hs]
    rfl
  dsimp only at hh ⊢
  simp only [one_mul] at hh
  change (∀ u,Tendsto (boxMean β J J (fun _=>u) 0) atTop (𝓝 (EnergyField.thermalMagnetization β J J u))) ∧
    energySusceptibility phase 1 J (t:ℂ)=((β*∑' z,realConnected phase x x z:ℝ):ℂ) ∧ _ at hh
  rw [hm,hχ] at hh
  simp_rw [hseq] at hh
  refine ⟨hh.1,hh.2.1,?_⟩
  have hD:=hh.2.2
  cases phase with
  | high =>
    change HasDerivAt (EnergyField.thermalMagnetization β J J) (β*∑' z,realConnected .high x x z) 0 at hD
    rw [hm,hχ] at hD
    exact hD
  | low =>
    change HasDerivWithinAt (EnergyField.thermalMagnetization β J J)
      (β*∑' z,realConnected .low x x z) (Ici 0) 0 at hD
    rw [hm,hχ] at hD
    exact hD

theorem field_from_long_input (ongp : External.publishedONGP) (ghs : Graph.publishedFiniteGraphGHS) :
    ISO.PublishedEnergyResponse := by
  intro J hJ p s hs
  cases p with
  | high =>
    have h:=equal_temperature_field (phase:=.high) hJ hs ongp ghs
    exact ⟨Eventually.of_forall fun u => ⟨_,h.1 u⟩,h.2.2⟩
  | low =>
    have h:=equal_temperature_field (phase:=.low) hJ hs ongp ghs
    exact ⟨Eventually.of_forall fun u => ⟨_,h.1 u⟩,h.2.2⟩

theorem actual_equal_physical_seeds (ongp : External.publishedONGP) (ghs : Graph.publishedFiniteGraphGHS) :
    ISO.PublishedSiteExpansion ∧ ISO.PublishedEnergyResponse :=
  ⟨published_equal_seed ongp,field_from_long_input ongp ghs⟩

end
end LinIsing.UISDC.EqualRatio
