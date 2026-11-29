import IsingCommon.UISDCEqualProofSharpManuscript
import IsingCommon.UISDCLocalPhysicalTransport

/-! Theorem 2.1(vii), lines 268–285. Section 8 supplies the sharp radial
asymptotics. Section 9 supplies the negative odd edge indicator and its
transformation under the original transverse coordinate and analytic unit. -/
namespace LinIsing.UISDC.Quantitative

theorem physical_sharp_asymptotics : unifiedVIITarget :=
  ⟨Radial.Chart.manuscript_sharp_radial, Negative.physical_negative_indicator,
    Negative.Transport.physical_transport⟩

end LinIsing.UISDC.Quantitative
