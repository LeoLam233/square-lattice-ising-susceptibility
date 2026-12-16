import IsingCommon.ExactFiveAmplitude
import IsingCommon.ExactLogChain
import IsingCommon.ISOEnergySymmetry

/-! Reflection and the exact Möbius map ξ ↦ −1/(2w)−1/2.
Neither a local proxy nor a truncation of the full sum occurs here. -/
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

def wChart (ξ : ℂ) := ξ/(2*(1-ξ))
def wEnergy (ξ : ℂ) := (2*(-1+ξ))⁻¹
def fifth (ξ : ℂ) := particleCoefficient .plus 5 (wEnergy ξ)
def full (ξ : ℂ) := fullEnergy .high .plus (wEnergy ξ)
def fifthRef (z : ℂ) := particleCoefficient .minus 5 (((1/2:ℝ):ℂ)+z)
def fullRef (z : ℂ) := fullEnergy .high .minus (((1/2:ℝ):ℂ)+z)

theorem w_zero : wChart 0=0 := by simp [wChart]
theorem w_analytic : AnalyticAt ℂ wChart 0 :=
  analyticAt_id.div (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)) (by norm_num)
theorem w_derivative : deriv wChart 0=1/2 := by
  have h : HasDerivAt wChart (1/2) 0 := by
    have e := (hasDerivAt_id' (0:ℂ)).div
      (((hasDerivAt_id' (0:ℂ)).const_sub 1).const_mul 2) (by norm_num)
    convert! e using 1
    norm_num
  exact h.deriv

theorem w_upper {z : ℂ} (hz : z∈openUpper) : wChart z∈openUpper := by
  have hp : 0<z.im := hz
  have he : 2*(1-z)≠0 := by
    intro h
    have h' := congrArg Complex.im h
    simp at h'
    linarith
  have hn := Complex.normSq_pos.mpr he
  change 0<(z/(2*(1-z))).im
  rw [Complex.div_im,←sub_div]
  apply div_pos _ hn
  norm_num [mul_re,mul_im]
  linarith

theorem w_tendsto : Tendsto wChart (𝓝[openUpper] 0) (𝓝[openUpper] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa only [w_zero] using w_analytic.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=openUpper))
  filter_upwards [self_mem_nhdsWithin] with z hz using w_upper hz

theorem w_reflect {z : ℂ} (hz : z∈openUpper) :
    wEnergy z = -(((1/2:ℝ):ℂ)+wChart z) := by
  have he : 1-z≠0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith [show 0<z.im from hz]
  rw [wEnergy,wChart,show -1+z=-(1-z) by ring]
  push_cast
  field_simp
  ring

theorem reflected_slit {z : ℂ} (hz : z∈openUpper) :
    ((1/2:ℝ):ℂ)+wChart z ∈ slitEnergySet := by
  apply Or.inl
  simp only [Complex.add_im,Complex.ofReal_im,zero_add]
  exact (show 0<(wChart z).im from w_upper hz).ne'

theorem w_identity {z : ℂ} (hz : z∈openUpper) :
    fifth z= -fifthRef (wChart z) ∧ full z= -fullRef (wChart z) := by
  have e := reflected_slit hz
  rw [fifth,full,w_reflect hz,particle_reflection 5 e,full_energy_reflection .high e]
  norm_num [fifthRef,fullRef,parityCharacter,temperatureCharacter,signValue]

theorem w_transfer {f g : ℂ → ℂ}
    (hg : LogGerm openUpper g 11 (amplitude .minus (1/2) 5:ℂ))
    (he : ∀ z∈openUpper,f z= -g (wChart z)) :
    LogGerm openUpper f 11 (coefficient:ℂ) := by
  have h := hg.transform upper_slit (analyticAt_const (v:=(-1:ℂ))) w_analytic w_zero
    (by rw [w_derivative];norm_num) w_tendsto
  have e : (-1:ℂ)*deriv wChart 0^11*(amplitude .minus (1/2) 5:ℂ)=(coefficient:ℂ) := by
    rw [w_derivative,←normalized]
    push_cast
    ring
  rw [e] at h
  exact h.congr (upper_local_equality (Eventually.of_forall (fun z hz=>by simp [he z hz])))

theorem fifth_jet : LogGerm openUpper fifth 11 (coefficient:ℂ) := by
  apply w_transfer (g:=fifthRef) _ (fun _ h=>(w_identity h).1)
  exact odd_particle_germ (by norm_num) (by norm_num) (by decide) (no_endpoint_any 5) (by decide)

theorem full_jet : LogGerm openUpper full 11 (coefficient:ℂ) := by
  apply w_transfer (g:=fullRef) _ (fun _ h=>(w_identity h).2)
  exact odd_full_germ (by norm_num) (by norm_num) first endpoints (by decide)

end
end LinIsing.ISO.Sharp.Five

