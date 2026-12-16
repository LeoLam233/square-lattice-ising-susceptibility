import IsingCommon.UISDCLocalMidpointSupport
import IsingCommon.UISDCLocalNegativeBranch
import IsingCommon.UISDCLocalGridLoss

/-! The midpoint formula (2571–2597) for the manuscript's original
complex coefficients in its actual lower-imaginary chart and log sheet. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Filter Set Complex
open scoped Topology

theorem physical_model_integer_identification {d : ℕ} {F : Family d} (hF : Admissible F)
    {η : Fin d → ℂ} (hη : η∈parameterSet F) :
    ∀ᶠ n : ℕ in atTop, Odd n → ∀ j : ℕ,
      model F η n j=IsingBulk.Anisotropic.NegativeDominance.physicalModel
        (fun t => F.chart t η) (fun t => chartRoot F.logSheet (F.chart t η)) (phase F) n j := by
  have hB := (admissible_chart_analytic hF hη).continuousAt.eventually_ne
    (Complex.slitPlane_ne_zero (admissible_chart_slit hF hη))
  have hseq := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.eventually hB
  filter_upwards [hseq] with n hn ho j
  exact prefactor_integral_powers F η ho j hn (sub_nonneg.mpr (Real.cos_le_one _))

/-- The error constant is common to all sufficiently large odd m
and all allowed derivative orders; the positive integer half-spacing
is arbitrary, in particular the paper's fixed odd denominator p. -/
theorem physical_adjacent_model_midpoint {d : ℕ} {F : Family d} (hF : Admissible F)
    {η : Fin d → ℂ} (hη : η∈parameterSet F) (p : ℕ) (hp : 0<p) :
    ∃ E>0, ∀ᶠ m : ℕ in atTop, Odd m → ∀ j : ℕ,
      1≤j → 2*integerShape (m+2*p)≤j → (j:ℝ)≤(m:ℝ)^3 →
      |(logModel F η (m+2*p) j-logModel F η m j)/(2*p)-
          realSlope (centerConstant F η) j ((m:ℝ)+p)|≤E := by
  let B := fun t : ℂ => F.chart t η
  let root := fun t : ℂ => chartRoot F.logSheet (B t)
  have hB : AnalyticAt ℂ B 0 := admissible_chart_analytic hF hη
  have hB0 : B 0≠0 := Complex.slitPlane_ne_zero (admissible_chart_slit hF hη)
  have hroot : ContinuousAt root 0 := admissible_root_continuous hF hη
  have hroot0 : root 0≠0 := chartRoot_ne _ _
  have hsq : ∀ᶠ t in 𝓝 (0:ℂ),root t^2=B t := admissible_root_square hF hη
  have hs := admissible_sine_pos hF
  obtain ⟨E,hE,he⟩ := BoundaryJets.NegativeEdge.physical_model_midpoint_bounded
    B root (phase F) hB hB0 hroot hroot0 hsq hs.ne' p hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp (physical_model_integer_identification hF hη)
  have hc : BoundaryJets.NegativeEdge.manuscriptCstar (B 0) (Real.sin (phase F))=centerConstant F η := by
    unfold BoundaryJets.NegativeEdge.manuscriptCstar centerConstant
    rw [abs_of_pos hs]
    dsimp only [B]
    ring
  refine ⟨E,hE,?_⟩
  filter_upwards [he,eventually_ge_atTop N] with m hm hmN ho j hj hA hu
  have hh := hm ho j hj hA hu
  rw [hc] at hh
  unfold logModel
  rw [hN m hmN ho j,hN (m+2*p) (by omega) (ho.add_even (even_two_mul p)) j]
  exact hh

end
end LinIsing.UISDC.Negative
