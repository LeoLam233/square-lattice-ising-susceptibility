import IsingCommon.ExactNearby

/-! The physical side is the closed upper half-plane, punctured at
the center. Values on its real edge are unrestricted one-sided limits. -/
namespace LinIsing.ISO.Sharp
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000
variable {p : Phase} {j N : ℕ}
set_option backward.isDefEq.respectTransparency false


def physicalSide : Set ℂ := {z|0≤z.im ∧ z≠0}
def upperValue (f : ℂ → ℂ) (z : ℂ) := limUnder (𝓝[openUpper] z) f

theorem upper_neBot {z : ℂ} (hz : 0≤z.im) : (𝓝[openUpper] z).NeBot := by
  rcases eq_or_lt_of_le hz with he|h
  · rw [show z=(z.re:ℂ) by apply Complex.ext <;> simp [he]]
    exact ((shift_upper z.re).comp cast_axis).neBot
  · have hU : IsOpen openUpper := isOpen_lt continuous_const continuous_im
    rw [hU.nhdsWithin_eq (show z∈openUpper from h)]
    infer_instance

theorem upperValue_interior {z : ℂ} (hz : z∈openUpper) (p : Phase) (σ : Sign) (j : ℕ) :
    upperValue (iteratedDeriv j (fullEnergy p σ)) z = iteratedDeriv j (fullEnergy p σ) z := by
  have hE : z∈slitEnergySet := Or.inl (show 0<z.im from hz).ne'
  have := upper_neBot (show 0<z.im from hz).le
  exact ((analytic_energy_derivative (fullEnergy_analytic p σ z hE) j).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=openUpper))).limUnder_eq

theorem side_trace (hx : 0<x) (hx' : x<2) (p : Phase) (σ : Sign) (j : ℕ) :
    ∀ᶠ z : ℂ in 𝓝[physicalSide] 0, Tendsto (iteratedDeriv j (fullEnergy p σ))
      (𝓝[openUpper] ((x:ℂ)+z)) (𝓝 (upperValue (iteratedDeriv j (fullEnergy p σ)) ((x:ℂ)+z))) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp (nearby_full_trace hx hx' p σ j)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hδ),
    self_mem_nhdsWithin] with z hz hu
  have hi : 0≤((x:ℂ)+z).im := by simpa using hu.1
  have := upper_neBot hi
  rcases eq_or_lt_of_le hu.1 with h|h
  · have he : (z.re:ℂ)=z := by apply Complex.ext <;> simp [h]
    have hm : x+z.re ∈ ball x δ ∩ {x}ᶜ := by
      constructor
      · rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
        rw [mem_ball,dist_zero_right,←he,Complex.norm_real] at hz
        exact hz
      · intro hh
        have hr : z.re=0 := by linarith [show x+z.re=x from hh]
        exact hu.2 (by rw [←he,hr,ofReal_zero])
    obtain ⟨a,ha⟩ : HasTrace (iteratedDeriv j (fullEnergy p σ)) ((x+z.re:ℝ):ℂ) := hd hm
    rw [ofReal_add,he] at ha
    rw [upperValue,ha.limUnder_eq]
    exact ha
  · have hm : (x:ℂ)+z∈openUpper := by change 0<((x:ℂ)+z).im;simpa using h
    rw [upperValue_interior hm]
    exact (analytic_energy_derivative (fullEnergy_analytic p σ _ (Or.inl
      (show 0<((x:ℂ)+z).im from hm).ne')) j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end
end LinIsing.ISO.Sharp

