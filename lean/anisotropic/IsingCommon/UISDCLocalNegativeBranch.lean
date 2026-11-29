import IsingCommon.UISDCLocalModelIntegerPowers
import Mathlib.Analysis.Complex.CauchyIntegral

/-! At the negative endpoint the actual admissible angular phase lies in (0,π).
The bounded chart and its prescribed square root give the local analytic
inputs to the adjacent-particle model expansion. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Filter Set Complex
open scoped Topology

theorem admissible_phase_bounds {d : ℕ} {F : Family d} (hF : Admissible F) :
    0<phase F ∧ phase F<Real.pi := by
  obtain ⟨hp,_,ha,hab,_⟩ := hF
  have hp' : (0:ℝ)<F.denominator := by exact_mod_cast (by omega : 0<F.denominator)
  have ha' : (0:ℝ)<F.numerator := by exact_mod_cast ha
  have hab' : 2*(F.numerator:ℝ)<F.denominator := by exact_mod_cast hab
  unfold phase
  refine ⟨by positivity,(div_lt_iff₀ hp').mpr ?_⟩
  nlinarith [mul_lt_mul_of_pos_left hab' Real.pi_pos]

theorem admissible_sine_pos {d : ℕ} {F : Family d} (hF : Admissible F) : 0<Real.sin (phase F) :=
  Real.sin_pos_of_pos_of_lt_pi (admissible_phase_bounds hF).1 (admissible_phase_bounds hF).2

theorem admissible_chart_analytic {d : ℕ} {F : Family d} (hF : Admissible F)
    {η : Fin d → ℂ} (hη : η∈parameterSet F) :
    AnalyticAt ℂ (fun t => F.chart t η) 0 := by
  obtain ⟨_,_,_,_,_,hr,_,hhol,_⟩ := hF
  have hop : IsOpen ((Metric.ball (0:ℂ) F.radius) ×ˢ parameterSet F) :=
    Metric.isOpen_ball.prod (parameterSet_isOpen F)
  have hslice : DifferentiableOn ℂ (fun t => F.chart t η) (Metric.ball 0 F.radius) := by
    intro t ht
    have hmem : (t,η)∈(Metric.ball (0:ℂ) F.radius) ×ˢ parameterSet F := ⟨ht,hη⟩
    have h : DifferentiableAt ℂ (fun z : ℂ × (Fin d→ℂ) => F.chart z.1 z.2) (t,η) :=
      hhol.differentiableAt (hop.mem_nhds hmem)
    have htη : DifferentiableAt ℂ (fun s : ℂ => (s,η)) t :=
      (hasFDerivAt_prodMk_left (𝕜:=ℂ) t η).differentiableAt
    exact (h.comp (f:=fun s : ℂ => (s,η)) t htη).differentiableWithinAt
  exact hslice.analyticAt (Metric.ball_mem_nhds _ hr)

theorem admissible_chart_slit {d : ℕ} {F : Family d} (hF : Admissible F)
    {η : Fin d → ℂ} (hη : η∈parameterSet F) : F.chart 0 η∈Complex.slitPlane := by
  obtain ⟨_,_,_,_,_,_,_,_,_,β,hβ,hmargin⟩ := hF
  exact Complex.mem_slitPlane_iff.mpr (Or.inr ((hmargin η hη).trans_lt (neg_lt_zero.mpr hβ)).ne)

theorem admissible_root_continuous {d : ℕ} {F : Family d} (hF : Admissible F)
    {η : Fin d → ℂ} (hη : η∈parameterSet F) :
    ContinuousAt (fun t => chartRoot F.logSheet (F.chart t η)) 0 := by
  have h := (chart_continuousAt_zero hF hη).clog (admissible_chart_slit hF hη)
  exact ((h.add_const _).div_const _).cexp

theorem admissible_root_square {d : ℕ} {F : Family d} (hF : Admissible F)
    {η : Fin d → ℂ} (hη : η∈parameterSet F) :
    ∀ᶠ t in 𝓝 (0:ℂ), chartRoot F.logSheet (F.chart t η)^2=F.chart t η := by
  have h := (chart_continuousAt_zero hF hη).eventually_ne
    (Complex.slitPlane_ne_zero (admissible_chart_slit hF hη))
  filter_upwards [h] with t ht using chartRoot_sq F.logSheet ht

end
end LinIsing.UISDC.Negative
