import IsingCommon.RealFieldClosed
import IsingCommon.RealShortReduction

/-! Original short physical root, with every source parameter discharged. -/
namespace LinIsing.UISDC.RealSpin
noncomputable section
open IsotropicResponse
open scoped BigOperators Topology

theorem isotropic_sites_and_response : ISO.PublishedSiteExpansion ∧ ISO.PublishedEnergyResponse :=
  physical_identifications (iso_ff scalar_expansion) (iso_boundary scalar_expansion)
    Four.simple_graph_ghs

theorem manuscript_isotropic :
    (∀ p s, s ∈ ISO.realInterval p → Summable (ISO.realConnected p s) ∧
      (ISO.realSusceptibility p s : ℂ) = ISO.reduced p s) ∧
    (∀ J : ℝ, 0<J → ∀ p s, s ∈ ISO.realInterval p →
      (ISO.realFieldResponse p J s : ℂ) = ISO.highBeta J s * ISO.reduced p s) ∧
    ISO.MainContract :=
  IsotropicResponse.manuscript_from_sources (iso_ff scalar_expansion) (iso_boundary scalar_expansion) Four.simple_graph_ghs


end
end LinIsing.UISDC.RealSpin

