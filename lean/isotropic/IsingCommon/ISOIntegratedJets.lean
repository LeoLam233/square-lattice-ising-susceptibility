import IsingCommon.ISOWeightedGraphIntegral
import IsingCommon.ISOPole

/-! Actual differentiation of the constrained, compact weighted angular
integral to every energy order on its domain of joint analyticity. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators

theorem iterated_weighted_graph_derivative {n d : ℕ} {T : Set (Fin n → ℝ)} (hT : IsCompact T)
    {J : (Fin n → ℝ) → (Fin d → ℂ)} (hJ : Continuous J) {B : (Fin n → ℝ) → ℂ}
    (hB : AEStronglyMeasurable B (volume.restrict T)) {L : ℝ} (hL : 0≤L)
    (hBa : ∀ᵐ a ∂volume.restrict T,‖B a‖≤L) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (j : ℕ) (G : ChartParam d → ℂ) (hG : ∀ E∈Ω,∀ a∈T,AnalyticAt ℂ G (E,J a)) {E : ℂ} (hE : E∈Ω) :
    iteratedDeriv j (fun z => ∫ a in T,B a*G (z,J a)) E=∫ a in T,B a*iteratedDeriv j (fun z => G (z,J a)) E := by
  induction j generalizing G E with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
    have hd (z : ℂ) (hz : z∈Ω) := (weighted_compact_graph_hasDerivAt hT hJ hB hL hBa hΩ G hG hz).deriv
    have he : deriv (fun z => ∫ a in T,B a*G (z,J a)) =ᶠ[𝓝 E] (fun z => ∫ a in T,B a*energyPartial G (z,J a)) :=
      Filter.eventually_of_mem (hΩ.mem_nhds hE) hd
    rw [iteratedDeriv_succ',he.iteratedDeriv_eq j,ih (energyPartial G) (fun z hz a ha => energyPartial_analytic (hG z hz a ha)) hE]
    apply setIntegral_congr_fun hT.measurableSet
    intro a ha
    have hp : deriv (fun z => G (z,J a)) =ᶠ[𝓝 E] (fun z => energyPartial G (z,J a)) :=
      Filter.eventually_of_mem (hΩ.mem_nhds hE) (fun z hz => (energyPartial_hasDerivAt (hG z hz a ha)).deriv)
    simp only [iteratedDeriv_succ',hp.iteratedDeriv_eq j]

end
end LinIsing.ISO
