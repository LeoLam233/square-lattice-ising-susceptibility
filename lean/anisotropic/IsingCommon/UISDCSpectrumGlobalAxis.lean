import IsingCommon.UISDCSpectrumOriginLift
import IsingCommon.UISDCSpectrumAxesLift
import IsingCommon.UISDCSpectrumBranchUniqueness

open Set Filter
open scoped Topology

namespace LinIsing.UISDC.SpectralLens

/-- The quotient with the common simple zero removed. -/
noncomputable def normalizedAxisRatio (c d : ℝ) (w : ℂ) : ℂ :=
  if w = 0 then ((d / c : ℝ) : ℂ) else axisRatio c d w

noncomputable def normalizedAxisRoot (c d : ℝ) (w : ℂ) : ℂ :=
  principalHalf (normalizedAxisRatio c d w)

theorem global_axis_root {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {U : Set ℂ}
    (hstrip : ∀ z ∈ U, |c * z.im| ≤ Real.pi / 2 ∧ |d * z.im| ≤ Real.pi / 2) :
    (∀ z ∈ U, AnalyticAt ℂ (normalizedAxisRoot c d) z ∧
      0 < (normalizedAxisRoot c d z).re ∧
      normalizedAxisRoot c d z ^ 2 = normalizedAxisRatio c d z) ∧
    (∀ x : ℝ, 0 < x → normalizedAxisRoot c d (x : ℂ) =
      (Real.sqrt (Real.sinh (d * x) / Real.sinh (c * x)) : ℂ)) ∧
    (IsPreconnected U → ∀ (g : ℂ → ℂ), ContinuousOn g U →
      (∀ z ∈ U, g z ^ 2 = normalizedAxisRatio c d z) → ∀ x ∈ U,
      0 < (g x).re → EqOn g (normalizedAxisRoot c d) U) := by
  obtain ⟨G, hGEq, hG₀, _, hGroot, _⟩ := ratio_normalization hc hd
  have hG : G = normalizedAxisRatio c d := by
    funext z
    by_cases hz : z = 0
    · simpa [hz, normalizedAxisRatio] using hG₀
    · simpa [normalizedAxisRatio, axisRatio, hz] using hGEq (show z ∈ ({0} : Set ℂ)ᶜ from hz)
  have H (z : ℂ) (hz : z ∈ U) :
      AnalyticAt ℂ (normalizedAxisRoot c d) z ∧ 0 < (normalizedAxisRoot c d z).re ∧
      normalizedAxisRoot c d z ^ 2 = normalizedAxisRatio c d z := by
    refine ⟨?_, ?_, principalHalf_sq _⟩
    · by_cases hzero : z = 0
      · subst z
        change AnalyticAt ℂ (fun t => principalHalf (normalizedAxisRatio c d t)) 0
        rw [← hG]
        exact hGroot
      · have ha := (axes_lift hc hd hzero (hstrip z hz).1 (hstrip z hz).2).2.1
        apply ha.congr
        filter_upwards [eventually_ne_nhds hzero] with w hw
        simp [normalizedAxisRoot, normalizedAxisRatio, hw]
    · by_cases hzero : z = 0
      · subst z
        apply principalHalf_pos
        simpa [normalizedAxisRatio] using div_pos hd hc
      · simpa [normalizedAxisRoot, normalizedAxisRatio, hzero] using
          (axes_lift hc hd hzero (hstrip z hz).1 (hstrip z hz).2).2.2.1
  refine ⟨H, ?_, ?_⟩
  · intro x hx
    simpa [normalizedAxisRoot, normalizedAxisRatio, Complex.ofReal_ne_zero.mpr hx.ne'] using
      positive_physical_seed hc hd hx
  · intro hconn g hg hsq x hx hgp
    have hn (z : ℂ) (hz : z ∈ U) : normalizedAxisRoot c d z ≠ 0 := by
      intro h
      have hpos := (H z hz).2.1
      simp [h] at hpos
    have heq (z : ℂ) (hz : z ∈ U) : g z ^ 2 = normalizedAxisRoot c d z ^ 2 :=
      (hsq z hz).trans (H z hz).2.2.symm
    apply normalized_root_unique hconn hg (fun z hz => (H z hz).1.continuousAt.continuousWithinAt)
      hn heq hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq x hx) with hh | hh
    · exact hh
    · rw [hh, Complex.neg_re] at hgp
      linarith [(H x hx).2.1]

end LinIsing.UISDC.SpectralLens
