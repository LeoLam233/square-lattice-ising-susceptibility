import IsingCommon.ExactRounding
import IsingCommon.ExactWindow
import IsingCommon.ExactContribution
import IsingCommon.ISOContracts

/-! The actual series in its original normalization, on both open sides. -/

namespace LinIsing.ISO.Sharp.Five
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real ComplexConjugate
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def actual (z : ℂ) := normalizedSeries .high (-1+z)

theorem actual_eq : full =ᶠ[𝓝 0] actual := by
  have h : ContinuousAt (fun z:ℂ=> -1+z) 0 := by fun_prop
  filter_upwards [h.eventually (eventually_ne_nhds (by norm_num : (-1:ℂ)+0≠0))] with z hz
  exact (ite_eq_right hz : actual z = full z).symm

theorem conj_two_aux : conj (2:ℂ)=2 := by rw [one_add_one_eq_two.symm,map_add,map_one]

theorem w_lower {z : ℂ} (hz : z∈lowerHalf) : wChart z∈lowerHalf := by
  have h : conj z∈openUpper := by
    change 0<(conj z).im
    simpa using (show z.im<0 from hz)
  have e := show 0<(wChart (conj z)).im from w_upper h
  rw [show wChart (conj z)=conj (wChart z) by simp [wChart,conj_two_aux]] at e
  simpa [lowerHalf] using e

theorem w_identity_lower {z : ℂ} (hz : z∈lowerHalf) :
    fifth z= -fifthRef (wChart z) ∧ full z= -fullRef (wChart z) := by
  have hr : wEnergy z= -(((1/2:ℝ):ℂ)+wChart z) := by
    have h : conj z∈openUpper := by
      change 0<(conj z).im
      simpa using (show z.im<0 from hz)
    simpa [wEnergy,wChart,conj_two_aux] using congrArg (fun u:ℂ=>conj u) (w_reflect h)
  have e : ((1/2:ℝ):ℂ)+wChart z ∈ slitEnergySet := by
    apply Or.inl
    simp only [Complex.add_im,Complex.ofReal_im,zero_add]
    exact (show (wChart z).im<0 from w_lower hz).ne
  rw [fifth,full,hr,particle_reflection 5 e,full_energy_reflection .high e]
  norm_num [fifthRef,fullRef,parityCharacter,temperatureCharacter,signValue]

theorem transfer_lower {f g : ℂ → ℂ}
    (hg : LogGerm lowerHalf g 11 (amplitude .minus (1/2) 5:ℂ))
    (he : ∀ z∈lowerHalf,f z= -g (wChart z)) :
    LogGerm lowerHalf f 11 (coefficient:ℂ) := by
  have ht : Tendsto wChart (𝓝[lowerHalf] 0) (𝓝[lowerHalf] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [w_zero] using w_analytic.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s:=lowerHalf))
    filter_upwards [self_mem_nhdsWithin] with z hz using w_lower hz
  have h := hg.transform (show lowerHalf⊆slitPlane from
    fun z hz=>Or.inr (show z.im<0 from hz).ne) (analyticAt_const (v:=(-1:ℂ))) w_analytic w_zero
    (by rw [w_derivative];norm_num) ht
  have e : (-1:ℂ)*deriv wChart 0^11*(amplitude .minus (1/2) 5:ℂ)=(coefficient:ℂ) := by
    rw [w_derivative,←normalized]
    push_cast
    ring
  rw [e] at h
  apply h.congr
  filter_upwards [self_mem_nhdsWithin] with z hz
  filter_upwards [lower_open.mem_nhds hz] with u hu
  simp [he u hu]

theorem both_series_jets {f : ℂ → ℂ} (h : f=fifth ∨ f=actual) :
    LogGerm openUpper f 11 (coefficient:ℂ) ∧ LogGerm lowerHalf f 11 (coefficient:ℂ) := by
  rcases h with rfl|rfl
  · exact ⟨fifth_jet,transfer_lower fifth_lower (fun _ h=>(w_identity_lower h).1)⟩
  · have g := transfer_lower (f:=full) full_lower (fun _ h=>(w_identity_lower h).2)
    exact ⟨full_jet.congr (nhdsWithin_le_nhds actual_eq.eventually_nhds),
      g.congr (nhdsWithin_le_nhds actual_eq.eventually_nhds)⟩

theorem appendixB_both {f : ℂ → ℂ} (h : f=fifth ∨ f=actual) :
    Expansion openUpper f 11 ((-8/(86625*Real.sqrt 5*π^2):ℝ):ℂ) ∧
    Expansion lowerHalf f 11 ((-8/(86625*Real.sqrt 5*π^2):ℝ):ℂ) :=
  ⟨(both_series_jets h).1.expansion upper_slit,
    (both_series_jets h).2.expansion (fun z hz=>Or.inr (show z.im<0 from hz).ne)⟩

end
end LinIsing.ISO.Sharp.Five

