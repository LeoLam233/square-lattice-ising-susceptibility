import IsingCommon.ExactFiveW

/-! Conjugate physical side. The log coefficient is real. This avoids a
spurious sign reversal when the positive radial parameter makes E upper. -/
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

open scoped ComplexConjugate

def lowerHalf : Set ℂ := {z|z.im<0}
def rightRay : Set ℂ := {z|0<z.re ∧ z.im=0}

theorem right_slit : rightRay ⊆ slitPlane := fun _ hz=>Or.inl hz.1

theorem right_tendsto : Tendsto (fun t:ℝ=>(t:ℂ)) (𝓝[>] 0) (𝓝[rightRay] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with t ht using ⟨ht,ofReal_im _⟩

theorem lower_open : IsOpen lowerHalf := isOpen_lt continuous_im continuous_const

theorem reflected_half :
    Tendsto (fun z : ℂ=>conj z) (𝓝[lowerHalf] 0) (𝓝[openUpper] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa using (continuous_conj.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=lowerHalf))
  filter_upwards [self_mem_nhdsWithin] with z hz
  change 0<(conj z).im
  simpa using (show z.im<0 from hz)

theorem change_side {f : ℂ → ℂ} {A : ℝ}
    (h : LogGerm openUpper (fun z=>f (((1/2:ℝ):ℂ)+z)) 11 (A:ℂ))
    (ha : AnalyticOnNhd ℂ f slitEnergySet)
    (hc : ∀ w∈slitEnergySet,f (conj w)=conj (f w)) :
    LogGerm lowerHalf (fun z=>f (((1/2:ℝ):ℂ)+z)) 11 (A:ℂ) := by
  let F := fun z=>f (((1/2:ℝ):ℂ)+z)
  have hE (z : ℂ) (hz : z∈lowerHalf) : ((1/2:ℝ):ℂ)+z∈slitEnergySet := by
    apply Or.inl
    simpa only [Complex.add_im,ofReal_im,zero_add] using (show z.im<0 from hz).ne
  have he (z : ℂ) (hz : z∈lowerHalf) (j : ℕ) :
      iteratedDeriv j F z=conj (iteratedDeriv j F (conj z)) := by
    have e : F=ᶠ[𝓝 z] conj ∘ F ∘ conj := by
      filter_upwards [lower_open.mem_nhds hz] with w hw
      have eq := hc _ (hE w hw)
      rw [map_add,conj_ofReal] at eq
      simp only [F,Function.comp_apply,eq,Complex.conj_conj]
    simpa only [iterated_conjugated,Function.comp_apply] using e.iteratedDeriv_eq j
  change LogGerm lowerHalf F 11 (A:ℂ)
  constructor
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (ha _ (hE _ hz)).comp (f:=fun w : ℂ=>((1/2:ℝ):ℂ)+w) (x:=z)
      (analyticAt_const.add analyticAt_id)
  · intro j hj
    obtain ⟨L,hL⟩ := h.lower j hj
    refine ⟨conj L,((continuous_conj.tendsto _).comp (hL.comp reflected_half)).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz using (he _ hz j).symm
  · obtain ⟨K,hK⟩ := h.top
    refine ⟨K,?_⟩
    filter_upwards [self_mem_nhdsWithin,reflected_half.eventually hK] with z hz hk
    rw [he z hz,←Complex.norm_conj]
    simp only [map_sub,map_mul,Complex.conj_conj,map_natCast,conj_ofReal]
    simpa only [Complex.norm_conj] using hk

theorem fifth_lower : LogGerm lowerHalf fifthRef 11 (amplitude .minus (1/2) 5:ℂ) :=
  change_side (odd_particle_germ (by norm_num) (by norm_num) (by decide)
    (no_endpoint_any 5) (by decide)) (physical_particle_slit_analytic (by decide : 0<5) .minus)
    (fun _ h=>physical_particle_conj .minus 5 h)

theorem full_lower : LogGerm lowerHalf fullRef 11 (amplitude .minus (1/2) 5:ℂ) :=
  change_side (odd_full_germ (by norm_num) (by norm_num) first endpoints (by decide))
    (fullEnergy_analytic .high .minus) (fun _ h=>full_energy_conj .high .minus h)

end
end LinIsing.ISO.Sharp.Five

