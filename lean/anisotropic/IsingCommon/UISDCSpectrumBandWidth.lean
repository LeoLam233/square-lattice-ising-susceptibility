import IsingCommon.UISDCSpectrumSet
import IsingCommon.UISDCSpectrumWidth

/-! UISDC 775–787. Take the actual horizontal cross-section of the spectrum
on the positive-real-part side. Its supremum minus infimum measures the
opening of the two edges that coincide at the positive critical point. -/
noncomputable section
namespace LinIsing.UISDC.SliceSpectrum
open Set Filter Asymptotics Lines Targets
open scoped Topology

def rightBand (r b : ℝ) : Set ℝ := {a | 0 ≤ a ∧ (⟨a,b⟩ : ℂ) ∈ locus r}

theorem rightBand_eq_Icc {r : ℝ} (hr : 0 < r) (b : ℝ) :
    rightBand r b = Icc (min |signedP r b| |signedQ r b|) (max |signedP r b| |signedQ r b|) := by
  ext a
  change (0 ≤ a ∧ (⟨a,b⟩ : ℂ) ∈ locus r) ↔ _
  rw [band r hr]
  change (0 ≤ a ∧ min _ _ ≤ |a| ∧ |a| ≤ max _ _) ↔ min _ _ ≤ a ∧ a ≤ max _ _
  constructor
  · rintro ⟨ha,h⟩
    simpa only [abs_of_nonneg ha] using h
  · intro h
    have ha : 0 ≤ a := (le_min (abs_nonneg _) (abs_nonneg _)).trans h.1
    exact ⟨ha, by simpa only [abs_of_nonneg ha] using h⟩

theorem rightBand_endpoints {r : ℝ} (hr : 0 < r) (b : ℝ) :
    sSup (rightBand r b) = max |signedP r b| |signedQ r b| ∧
    sInf (rightBand r b) = min |signedP r b| |signedQ r b| := by
  rw [rightBand_eq_Icc hr]
  have h := (min_le_left |signedP r b| |signedQ r b|).trans (le_max_left |signedP r b| |signedQ r b|)
  exact ⟨csSup_Icc h, csInf_Icc h⟩

theorem physical_width_quartic {r : ℝ} (hr : 0 < r) :
    (fun b : ℝ => (sSup (rightBand r b) - sInf (rightBand r b)) - (1 / 2 : ℝ) *
      |r * (Real.cosh (r * critical r) / Real.sinh (r * critical r)) -
        Real.cosh (critical r) / Real.sinh (critical r)| * b ^ 2)
      =O[𝓝 0] (fun b => b ^ 4) := by
  apply (critical_spectral_width_quartic hr).congr' _ Filter.EventuallyEq.rfl
  have hheight : 0 < height r := by unfold height; positivity
  have hn : ∀ᶠ b : ℝ in 𝓝 0, |b| < height r :=
    continuous_abs.continuousAt.eventually_lt_const (by simpa using hheight)
  filter_upwards [hn] with b hb
  have hp := lt_min_iff.mp (show 0 < min (signedP r b) (signedQ r b) from high_interior_positive hr hb)
  rw [(rightBand_endpoints hr b).1, (rightBand_endpoints hr b).2,
    abs_of_pos hp.1, abs_of_pos hp.2, max_sub_min_eq_abs']

theorem equal_ratio_rightBand (b : ℝ) : rightBand 1 b = {|signedP 1 b|} := by
  rw [rightBand_eq_Icc zero_lt_one]
  have hPQ : profileQ 1 = profileP 1 := by funext a; simp [profileP,profileQ]
  have h : signedQ 1 b = signedP 1 b := by simp [signedP, signedQ, hPQ]
  simp [h]

end LinIsing.UISDC.SliceSpectrum
