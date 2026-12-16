import IsingCommon.ExactWChart
import IsingCommon.ExactTaylor

/-! The same signed coefficient in both the order-five particle and
the *whole* normalized high-temperature susceptibility. -/
namespace LinIsing.ISO.Sharp.Five
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false


theorem fifth_expansion : Expansion openUpper fifth 11
    ((-8/(86625*Real.sqrt 5*π^2):ℝ):ℂ) :=
  fifth_jet.expansion upper_slit

theorem full_expansion : Expansion openUpper full 11
    ((-8/(86625*Real.sqrt 5*π^2):ℝ):ℂ) :=
  full_jet.expansion upper_slit

theorem all_upper_rays {τ : ℂ} (ht : 0<τ.im) :
    Tendsto (fun t : ℝ=>τ*(t:ℂ)) (𝓝[>] 0) (𝓝[openUpper] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (ray_tendsto_slit (upper_slit (show τ∈openUpper from ht))).mono_right nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with t h
  change 0<(τ*t).im
  simpa using mul_pos ht (show 0<t from h)

theorem appendixB {f : ℂ → ℂ} (hf : f=fifth ∨ f=full) :
    ∃ b : ℕ → ℂ, (∀ j<11,Tendsto (iteratedDeriv j f) (𝓝[openUpper] 0) (𝓝 (b j))) ∧
      ∀ τ : ℂ,0<τ.im →
      (fun t : ℝ=>f (τ*t)-TaylorPart 11 b (τ*t)-
        ((-8/(86625*Real.sqrt 5*π^2):ℝ):ℂ)*(τ*t)^11*Complex.log (τ*t))
        =O[𝓝[>] 0] (fun t=>‖τ*(t:ℂ)‖^11) := by
  have h : Expansion openUpper f 11 (coefficient:ℂ) := by
    rcases hf with rfl|rfl
    · exact fifth_expansion
    · exact full_expansion
  obtain ⟨b,hb,he⟩ := h
  refine ⟨b,hb,fun τ ht=>he τ ?_ (all_upper_rays ht)⟩
  exact slitPlane_ne_zero (upper_slit (show τ∈openUpper from ht))

end
end LinIsing.ISO.Sharp.Five

