import IsingCommon.UISDCSpectrumFaceDerivative
import IsingCommon.UISDCSpectrumSet
import IsingCommon.UISDCLineEdgeChart

open Filter Set Asymptotics
open scoped Topology

namespace LinIsing.UISDC.SliceSpectrum

open Lines Targets RegularFace

noncomputable def edgeEquation (r : ℝ) (sw : Bool) (b : ℝ) (v t : ℂ) : ℂ :=
  A (orientedLine r sw t) - S (orientedLine r sw t) * (b : ℂ) - T (orientedLine r sw t) * v

private theorem oriented_analytic (r : ℝ) (sw : Bool) (t₀ : ℂ) :
    AnalyticAt ℂ (fun t => A (orientedLine r sw t)) t₀ ∧
    AnalyticAt ℂ (fun t => S (orientedLine r sw t)) t₀ ∧
    AnalyticAt ℂ (fun t => T (orientedLine r sw t)) t₀ := by
  have hS (c : ℝ) : AnalyticAt ℂ (fun t : ℂ => Complex.sinh ((c : ℂ) * t)) t₀ :=
    Complex.analyticAt_sinh.comp (analyticAt_const.mul analyticAt_id)
  have hC (c : ℝ) : AnalyticAt ℂ (fun t : ℂ => Complex.cosh ((c : ℂ) * t)) t₀ :=
    Complex.analyticAt_cosh.comp (analyticAt_const.mul analyticAt_id)
  have h₁ (t : ℂ) := (oriented_axes r sw t).1
  have h₂ (t : ℂ) := (oriented_axes r sw t).2
  simp only [A, S, T, h₁, h₂]
  exact ⟨(hC _).mul (hC _), hS _, hS _⟩

private theorem oriented_pullback (r : ℝ) (sw : Bool) :
    (orientedLine r sw) ⁻¹' spectrum = locus r := by
  cases sw
  · rfl
  · ext t
    exact WholeSpectrum.swap_spectral (slice r t)

/-- The root stays in the interior of this same fixed-ratio spectrum. The
normal derivative and the displaced root are both derived from the selected
negative regular face. -/
theorem negative_face_displacement {r : ℝ} (hr : 0 < r) (sw : Bool) {b : ℝ} {t₀ : ℂ}
    (hs₀ : S (orientedLine r sw t₀) ≠ 0) (hi : (Frontier.ratioB (orientedLine r sw t₀)).im ≠ 0)
    (hb : |b| < 1) (hrep : RegularFace.represents (orientedLine r sw t₀) b (-1)) :
    deriv (edgeEquation r sw b (-1)) t₀ ≠ 0 ∧
    ∃ roots : ℕ → ℂ, Tendsto roots atTop (𝓝 t₀) ∧
      (fun n : ℕ => roots n - t₀ - (T (orientedLine r sw t₀) /
        deriv (edgeEquation r sw b (-1)) t₀) * ((Real.pi : ℂ) ^ 2 / (2 * (n : ℂ) ^ 2)))
        =O[atTop] (fun n : ℕ => (1 / (n : ℝ)) ^ 4) ∧
      ∀ᶠ n : ℕ in atTop, roots n ∈ interior (locus r) ∧
        (Frontier.ratioB (orientedLine r sw (roots n))).im ≠ 0 ∧
        edgeEquation r sw b (-(Real.cos (Real.pi / n) : ℂ)) (roots n) = 0 := by
  let J := orientedLine r sw
  have hs : S (J t₀) ≠ 0 := hs₀
  have ht : T (J t₀) ≠ 0 := by
    intro h
    apply hi
    change (T (J t₀) / S (J t₀)).im = 0
    simp [h]
  obtain ⟨hA, hS, hT⟩ := oriented_analytic r sw t₀
  obtain ⟨hval, hder, _, hne⟩ := physical_line_strict hr sw hs₀ (e := (-1 : ℝ)) (by norm_num) hb hrep
  have hedge : physicalLineEdge r sw (-1) = (fun t => A (J t) / S (J t) + T (J t) / S (J t)) := by
    funext t
    simp [physicalLineEdge, edgeChart, shear, Frontier.ratioC, Frontier.ratioB, J]
  rw [hedge] at hval hder hne
  obtain ⟨hzero, _, hD⟩ :=
    SpectralDisplacement.negative_face_derivative hS hs hval hder hne
  have hfun : edgeEquation r sw b (-1) = (fun t => A (J t) - S (J t) * (b : ℂ) + T (J t)) := by
    funext t
    simp [edgeEquation, J]
  rw [hfun]
  refine ⟨hD, ?_⟩
  obtain ⟨roots, hlim, hO, hroots⟩ := SpectralDisplacement.sampled_negative_inverse
    (hA.sub (hS.mul analyticAt_const)) hT ht hzero hD
  refine ⟨roots, hlim, hO, ?_⟩
  have hratio : ContinuousAt (fun t => (Frontier.ratioB (J t)).im) t₀ :=
    Complex.continuous_im.continuousAt.comp (hT.div hS hs).continuousAt
  have hJ : Continuous J := (orient_continuous sw).comp (by unfold slice; fun_prop)
  filter_upwards [hlim.eventually (hS.continuousAt.eventually_ne hs₀),
    hlim.eventually (hratio.eventually_ne hi), hroots, Filter.eventually_ge_atTop 2] with n hsn hin hroot hn
  have hv := SpectralDisplacement.adjacent_value_strict (n := n) (by omega)
  change A (J (roots n)) - S (J (roots n)) * (b : ℂ) -
    T (J (roots n)) * (-(Real.cos (Real.pi / n) : ℂ)) = 0 at hroot
  have hp : RegularFace.represents (J (roots n)) b (-Real.cos (Real.pi / n)) := by
    change A (J (roots n)) = S (J (roots n)) * (b : ℂ) + T (J (roots n)) * _
    rw [Complex.ofReal_neg]
    linear_combination hroot
  have hI := Frontier.rank_two_interior hsn hin (abs_lt.mp hb) (abs_lt.mp hv) hp
  have hpre := preimage_interior_subset_interior_preimage (t := spectrum) hJ hI
  rw [show J ⁻¹' spectrum = locus r from oriented_pullback r sw] at hpre
  exact ⟨hpre, hin, hroot⟩

end LinIsing.UISDC.SliceSpectrum
