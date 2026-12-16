import IsingCommon.ExactTraces
import IsingCommon.ExactRay

/-! Odd uniform estimate, including the actual traces on the entire
punctured real edge. -/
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


theorem upper_log_bound (hx : 0<x) (hx' : x<2) (hn : leastResonantOrder p σ x n)
    (hno : NoEndpoint p σ x) (ho : Odd n) :
    ∃ K : ℝ,∀ᶠ z : ℂ in 𝓝[openUpper] 0,
      ‖iteratedDeriv (criticalOrder n) (fullEnergy p σ) ((x:ℂ)+z) +
        ((criticalOrder n).factorial:ℂ)*(amplitude σ x n:ℂ)*(Real.log (1/‖z‖):ℂ)‖ ≤ K := by
  obtain ⟨u,hu⟩ := leading_jet hx hx' hn hno
  simp only [leading,jetUnit,phase,ite_eq_left ho,one_mul] at hu
  let C := ((criticalOrder n).factorial:ℂ)*(amplitude σ x n:ℂ)
  refine ⟨1+‖u‖+‖C‖*π,?_⟩
  filter_upwards [hu.eventually (ball_mem_nhds u zero_lt_one)] with z hz
  let v := iteratedDeriv (criticalOrder n) (fullEnergy p σ) ((x:ℂ)+z)
  have h1 : ‖v-C*Complex.log z‖ ≤ 1+‖u‖ :=
    (norm_le_norm_sub_add _ u).trans (add_le_add (by rw [←dist_eq_norm];exact hz.le) le_rfl)
  have h2 : ‖C*((z.arg:ℂ)*I)‖ ≤ ‖C‖*π := by
    rw [norm_mul,norm_mul (z.arg:ℂ) I,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_arg_le_pi z) (norm_nonneg _)
  change ‖v+C*(Real.log (1/‖z‖):ℂ)‖ ≤ _
  rw [one_div,Real.log_inv,ofReal_neg,
    show v+C*(-(Real.log ‖z‖:ℂ))=v-C*Complex.log z+C*((z.arg:ℂ)*I) by
      rw [Complex.log];ring]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem proposition6_uniform (hx : 0<x) (hx' : x<2) (hn : leastResonantOrder p σ x n)
    (hno : NoEndpoint p σ x) (ho : Odd n) :
    (fun z : ℂ=>upperValue (iteratedDeriv (criticalOrder n) (fullEnergy p σ)) ((x:ℂ)+z) +
        ((criticalOrder n).factorial:ℂ)*(amplitude σ x n:ℂ)*(Real.log (1/‖z‖):ℂ))
      =O[𝓝[physicalSide] 0] (fun _=>(1:ℝ)) := by
  obtain ⟨K,hK⟩ := upper_log_bound hx hx' hn hno ho
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp hK
  apply IsBigO.of_bound K
  filter_upwards [side_trace hx hx' p σ (criticalOrder n),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hδ),self_mem_nhdsWithin] with z hz hb hu
  have hi : 0≤((x:ℂ)+z).im := by simpa using hu.1
  have := upper_neBot hi
  let C := ((criticalOrder n).factorial:ℂ)*(amplitude σ x n:ℂ)
  have ht : Tendsto (fun E : ℂ=>E-(x:ℂ)) (𝓝[openUpper] ((x:ℂ)+z)) (𝓝 z) := by
    have hc : Continuous (fun E : ℂ=>E-(x:ℂ)) := by fun_prop
    simpa only [add_sub_cancel_left] using (hc.tendsto ((x:ℂ)+z)).mono_left
      (nhdsWithin_le_nhds (s:=openUpper))
  have hl := ((tendsto_const_nhds (x:=(1:ℝ))).div ht.norm (norm_ne_zero_iff.mpr hu.2)).log
    (one_div_ne_zero (norm_ne_zero_iff.mpr hu.2))
  have hv := (hz.add ((continuous_ofReal.continuousAt.tendsto.comp hl).const_mul C)).norm
  rw [norm_one,mul_one]
  apply le_of_tendsto hv
  filter_upwards [ht.eventually (isOpen_ball.mem_nhds hb),self_mem_nhdsWithin] with E hE hU
  have h : E-(x:ℂ)∈openUpper := by
    change 0<(E-(x:ℂ)).im
    simpa using (show 0<E.im from hU)
  have b : ‖iteratedDeriv (criticalOrder n) (fullEnergy p σ) ((x:ℂ)+(E-x)) +
        C*(Real.log (1/‖E-(x:ℂ)‖):ℂ)‖ ≤ K := hd ⟨hE,h⟩
  rw [add_sub_cancel] at b
  exact b

end
end LinIsing.ISO.Sharp

