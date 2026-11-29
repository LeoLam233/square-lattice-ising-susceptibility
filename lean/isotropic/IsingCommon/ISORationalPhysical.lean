import IsingCommon.ISORationalGerms
import IsingCommon.ISOSeriesTranscendence
import IsingCommon.ISOPhysicalMain

/-! The manuscript's rational coefficient fields ℂ(E), ℂ(s), ℂ(w)
are actual rational-function fields. The earlier cleared contracts
therefore give the stated rational differential transcendence. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex
open scoped Topology

theorem physical_transcendence_over_rational_functions {p : Phase} (o : Observable) {J x : ℝ}
    (hJ : 0<J) (hx : x∈realInterval p) :
    ¬hasRationalGermRelation (susceptibilityGerm p J o) (initialCoordinate x o) := by
  obtain ⟨hE,he,_⟩ := original_physical_coordinate hx o
  have ha : AnalyticAt ℂ (susceptibilityGerm p J o) (initialCoordinate x o) := by
    rw [←he]; exact (coordinate_on_region p o J hE).2
  exact fun h => physical_no_germ_relation o hJ hx ((rational_germ_iff_cleared ha).mp h)

theorem series_transcendence_over_rational_functions (p : Phase) :
    ¬hasRationalGermRelation (normalizedSeries p) 0 := by
  obtain ⟨ha,_,hn⟩ := physical_series_germ p
  exact fun h => hn ((rational_germ_iff_cleared ha).mp h)

end
end LinIsing.ISO
