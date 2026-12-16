import IsingCommon.ExactOthers

/-! The true infinite parity sum has exactly the first particle's singular
part.  The difference, including all higher orders, has a finite k-jet
limit throughout the upper half disk. -/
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


theorem full_minus_first (hx : 0<x) (hx' : x<2) (hn : leastResonantOrder p σ x n)
    (hno : NoEndpoint p σ x) (hj : j≤criticalOrder n) :
    limitsAt (fun z=>iteratedDeriv j (fullEnergy p σ) ((x:ℂ)+z) -
      iteratedDeriv j (particleCoefficient σ n) ((x:ℂ)+z)) := by
  classical
  obtain ⟨i,hi,hi'⟩ := head_index_of_order hn.1.1
    (first_order_is_in_finite_head (first_ge_two hx hx' hn))
  let S := (headIndices p (2*criticalOrder n+4)).erase i
  obtain ⟨v,hv⟩ := limitsAt.sum (f:=fun l z=>
    iteratedDeriv j (particleCoefficient σ (particleNumber p l)) ((x:ℂ)+z)) S
    (fun l hl=> other_limit hx hx' hn hno (particleNumber_is_physical p l)
      (fun e=> (Finset.mem_erase.mp hl).1 (physical_phase_order_injective p (e.trans hi'.symm))) hj)
  obtain ⟨H,_,_,_,_,ht⟩ := physical_site_tail x x hx le_rfl hx' (criticalOrder n)
  obtain ⟨g,_,_,hg⟩ := ht p σ j hj
  have h := hv.add ((hg x ⟨le_rfl,le_rfl⟩).comp (shift_upper x))
  refine ⟨_,h.congr' ?_⟩
  filter_upwards [(shift_upper x).eventually self_mem_nhdsWithin] with z hz
  have hE : (x:ℂ)+z∈slitEnergySet := Or.inl (show 0<((x:ℂ)+z).im from hz).ne'
  rw [full_jet_at_one_head_index p σ hi j hE,hi']
  dsimp only [Function.comp_def,S]
  ring

theorem full_limit (hx : 0<x) (hx' : x<2) (hn : leastResonantOrder p σ x n)
    (hno : NoEndpoint p σ x) (hj : j≤criticalOrder n) :
    limitsAt (fun z=>iteratedDeriv j (fullEnergy p σ) ((x:ℂ)+z) -
      (if j=criticalOrder n then leading n (jetUnit n * (amplitude σ x n:ℂ)) z else 0)) := by
  have hm := particle_model (first_ge_two hx hx' hn) σ hx hx' (hno n hn.1.1)
  obtain ⟨L,hL⟩ := full_minus_first hx hx' hn hno hj
  obtain ⟨M,hM⟩ := piece_limit hm j hj
  simp only [iteratedDeriv_comp_const_add] at hM
  refine ⟨_,(hL.add hM).congr' ?_⟩
  filter_upwards with z
  ring

theorem lower_jet (hx : 0<x) (hx' : x<2) (hn : leastResonantOrder p σ x n)
    (hno : NoEndpoint p σ x) (hj : j<criticalOrder n) :
    ∃ L : ℂ,Tendsto (fun z=>iteratedDeriv j (fullEnergy p σ) ((x:ℂ)+z))
      (𝓝[openUpper] 0) (𝓝 L) := by
  simpa only [limitsAt,ite_eq_right hj.ne,sub_zero] using full_limit hx hx' hn hno hj.le

theorem leading_jet (hx : 0<x) (hx' : x<2) (hn : leastResonantOrder p σ x n)
    (hno : NoEndpoint p σ x) :
    ∃ L : ℂ,Tendsto (fun z=>iteratedDeriv (criticalOrder n) (fullEnergy p σ) ((x:ℂ)+z) -
      leading n (jetUnit n * (amplitude σ x n:ℂ)) z) (𝓝[openUpper] 0) (𝓝 L) := by
  simpa only [limitsAt,ite_true] using full_limit hx hx' hn hno (le_refl (criticalOrder n))

theorem top_positive (hx : 0<x) (hx' : x<2) (hn : leastResonantOrder p σ x n) :
    0<amplitude σ x n := amplitude_pos hx hx' (first_ge_two hx hx' hn) hn.1.2

end
end LinIsing.ISO.Sharp

