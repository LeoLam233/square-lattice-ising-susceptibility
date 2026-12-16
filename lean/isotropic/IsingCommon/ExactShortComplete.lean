import IsingCommon.ExactSuppress
import IsingCommon.RealIsotropicClosed
import IsingCommon.ISORationalPhysical

/-! One unconditional entry point for the revised short manuscript.
All contracts below are transparent conclusions; none is a source argument. -/
namespace LinIsing.ISO.Sharp
noncomputable section
open Complex Filter Set Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped Topology Real
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def ExactFirst : Prop :=
  ∀ (p : Phase) (σ : Sign) (x : ℝ) (n : ℕ), 0<x → x<2 →
    leastResonantOrder p σ x n → NoEndpoint p σ x →
    0<amplitude σ x n ∧
    (∀ j<criticalOrder n, ∃ L : ℂ,Tendsto
      (fun z=>iteratedDeriv j (fullEnergy p σ) ((x:ℂ)+z)) (𝓝[openUpper] 0) (𝓝 L)) ∧
    (∀ ε : ℝ,0<ε →
    (Odd n → (fun t : ℝ=>iteratedDeriv (criticalOrder n) (fullEnergy p σ) (ray x ε t) +
      ((criticalOrder n).factorial:ℂ) * (amplitude σ x n:ℂ) * (Real.log (1/t):ℂ))
      =O[𝓝[>] 0] (fun _=>(1:ℝ))) ∧
    (Even n → (fun t : ℝ=>iteratedDeriv (criticalOrder n) (fullEnergy p σ) (ray x ε t) +
      I*((criticalOrder n).factorial:ℂ)*(1+(ε:ℂ)*I)⁻¹ * (amplitude σ x n:ℂ) *
        ((t^(-(1/2):ℝ):ℝ):ℂ)) =O[𝓝[>] 0] (fun t=>Real.log (Real.exp 1/t)))) ∧
    (Odd n → (fun z : ℂ=>upperValue (iteratedDeriv (criticalOrder n) (fullEnergy p σ)) ((x:ℂ)+z) +
       ((criticalOrder n).factorial:ℂ)*(amplitude σ x n:ℂ)*(Real.log (1/‖z‖):ℂ))
       =O[𝓝[physicalSide] 0] (fun _=>(1:ℝ)))

theorem exact_first : ExactFirst := by
  intro p σ x n h₁ h₂ h₃ h₄
  obtain ⟨hp,hl,hu⟩ := proposition6 h₁ h₂ h₃ h₄
  exact ⟨hp,hl,hu,proposition6_uniform h₁ h₂ h₃ h₄⟩

def FiveParticleAndFull : Prop :=
  (∀ f : ℂ→ℂ, f=Five.fifth ∨ f=(fun z=>normalizedSeries .high (-1+z)) →
    Expansion openUpper f 11 ((-8/(86625*Real.sqrt 5*π^2):ℝ):ℂ) ∧
    Expansion Five.lowerHalf f 11 ((-8/(86625*Real.sqrt 5*π^2):ℝ):ℂ)) ∧
  (Five.realExpansion Five.radialFifth Five.radialCoeff ∧
   Five.realExpansion Five.radialFull Five.radialCoeff ∧
   Five.realExpansion Five.radialPhysical Five.BStar) ∧
  |Five.BStar.re-10.60054551|<0.000000005 ∧ |Five.BStar.im-6.05595138|<0.000000005

theorem five_particle_and_full : FiveParticleAndFull :=
  ⟨fun _ h=>Five.appendixB_both h,Five.physical_radial,Five.B_rounding⟩

theorem revised_isotropic :
    PublishedSiteExpansion ∧ PublishedEnergyResponse ∧
    (∀ p s, s ∈ realInterval p → Summable (realConnected p s) ∧
      (realSusceptibility p s : ℂ) = reduced p s) ∧
    (∀ J : ℝ, 0<J → ∀ p s, s ∈ realInterval p →
      (realFieldResponse p J s : ℂ) = highBeta J s * reduced p s) ∧
    MainContract ∧
    (∀ p J x, (0:ℝ)<J → x∈realInterval p →
      ¬hasRationalGermRelation (reduced p) (x:ℂ) ∧
      ¬hasRationalGermRelation (fun z=>highBeta J z * reduced p z) (x:ℂ)) ∧
    (∀ p,¬hasRationalGermRelation (normalizedSeries p) 0) ∧
    ExactFirst ∧ FiveParticleAndFull := by
  obtain ⟨h₁,h₂⟩ := UISDC.RealSpin.isotropic_sites_and_response
  obtain ⟨h₃,h₄,h₅⟩ := UISDC.RealSpin.manuscript_isotropic
  exact ⟨h₁,h₂,h₃,h₄,h₅,fun _ _ _ hJ hx=>
    ⟨physical_transcendence_over_rational_functions .reduced hJ hx,
     physical_transcendence_over_rational_functions .physical hJ hx⟩,
    series_transcendence_over_rational_functions,exact_first,five_particle_and_full⟩

end
end LinIsing.ISO.Sharp

