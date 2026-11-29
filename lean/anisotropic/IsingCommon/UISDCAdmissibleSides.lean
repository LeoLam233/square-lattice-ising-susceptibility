import IsingCommon.UISDCOrientationTargets
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.IntermediateValue

/-! UISDC §§2, 5, 7, 9. A common positive absolute imaginary margin on an
interval times a complex polydisk fixes a single physical side on that whole
set, prior to choosing its compact subfamilies or any derivative order. -/
noncomputable section
namespace LinIsing.UISDC.Orientation
open Set Complex

private theorem uniform_sign_of_gap {X : Type*} [TopologicalSpace X] {D : Set X}
    {f : X → ℝ} {β : ℝ} (hD : IsPreconnected D) (hf : ContinuousOn f D)
    (hβ : 0 < β) (hgap : ∀ x ∈ D, β ≤ |f x|) :
    (∀ x ∈ D, β ≤ f x) ∨ (∀ x ∈ D, f x ≤ -β) := by
  classical
  by_cases upper : ∀ x ∈ D, β ≤ f x
  · exact Or.inl upper
  right
  push Not at upper
  obtain ⟨x, hx, hxβ⟩ := upper
  have hxneg : f x < 0 := lt_of_not_ge fun hxpos =>
    hxβ.not_ge (by simpa only [abs_of_nonneg hxpos] using hgap x hx)
  intro y hy
  by_cases hyn : f y ≤ 0
  · have h := hgap y hy
    rw [abs_of_nonpos hyn] at h
    linarith
  · obtain ⟨z, hz, hz0⟩ := hD.intermediate_value hx hy hf
      (show (0 : ℝ) ∈ Icc (f x) (f y) from ⟨hxneg.le, (lt_of_not_ge hyn).le⟩)
    have h := hgap z hz
    rw [hz0, abs_zero] at h
    exact (hβ.not_ge h).elim

/-- Both endpoint signs. Connectedness applies on the full real interval
times the larger parameter polydisk, including zero auxiliary dimension. -/
theorem collar_physical_side : collarSidesTarget := by
  intro d F hF
  rcases hF with ⟨ha, hab, hb, hr, hU, β, hβ, gap⟩
  obtain ⟨U, hUo, hbase, hB, hbound⟩ := hU
  let D := Collar.realInterval F.a F.b ×ˢ Collar.parameterSet F
  let s : ℝ := if F.negativeEndpoint then -1 else 1
  let f := fun z : ℂ × (Fin d → ℂ) => s * (F.chart z.1 z.2).im
  have hI : IsPreconnected (Collar.realInterval F.a F.b) :=
    isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  have hP : IsPreconnected (Collar.parameterSet F) :=
    isPreconnected_univ_pi (fun _ => Metric.isPreconnected_ball)
  have hcont : ContinuousOn (fun z : ℂ × (Fin d → ℂ) => F.chart z.1 z.2) D :=
    hB.continuousOn.mono fun _ hz => hbase ⟨hz.1, subset_closure hz.2⟩
  have hf : ContinuousOn f D :=
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hcont)
  have hg : ∀ z ∈ D, β ≤ |f z| := by
    rintro ⟨z, η⟩ ⟨⟨b, hb', rfl⟩, hη⟩
    cases h : F.negativeEndpoint <;> simpa [f, s, h] using gap b hb' η hη
  have hs := uniform_sign_of_gap (hI.prod hP) hf hβ hg
  rcases hs with upper | lower
  · left
    exact ⟨ha, hab, hb, hr, ⟨U, hUo, hbase, hB, hbound⟩, β, hβ,
      fun b hb' η hη => upper ((b : ℂ), η) ⟨⟨b, hb', rfl⟩, hη⟩⟩
  · right
    exact ⟨ha, hab, hb, hr, ⟨U, hUo, hbase, hB, hbound⟩, β, hβ,
      fun b hb' η hη => lower ((b : ℂ), η) ⟨⟨b, hb', rfl⟩, hη⟩⟩

/-- For the negative odd endpoint the sign is decided by the original
chart evaluated at the boundary center, on the entire parameter polydisk. -/
theorem negative_physical_side : negativeSidesTarget := by
  intro d F hF
  rcases hF with ⟨hd, hp, hn, hn', hcop, hR, hrad, hB, hbound, β, hβ, gap⟩
  have hP : IsPreconnected (Negative.parameterSet F) :=
    isPreconnected_univ_pi (fun _ => Metric.isPreconnected_ball)
  have hslice : Continuous (fun η : Fin d → ℂ => ((0 : ℂ), η)) :=
    continuous_const.prodMk continuous_id
  have hcont : ContinuousOn (fun η => F.chart 0 η) (Negative.parameterSet F) :=
    hB.continuousOn.comp hslice.continuousOn
      (fun _ hη => ⟨Metric.mem_ball_self hR, hη⟩)
  rcases uniform_sign_of_gap hP (Complex.continuous_im.comp_continuousOn hcont) hβ gap with
    upper | lower
  · right
    exact ⟨hd, hp, hn, hn', hcop, hR, hrad, hB, hbound, β, hβ, upper⟩
  · left
    exact ⟨hd, hp, hn, hn', hcop, hR, hrad, hB, hbound, β, hβ, lower⟩

end LinIsing.UISDC.Orientation
