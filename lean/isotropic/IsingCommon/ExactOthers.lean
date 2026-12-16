import IsingCommon.ExactModelJets
import IsingCommon.ISOLeastOrderHead
import IsingCommon.ISOTailTrace

/-! At any non-endpoint first resonance, every other finite-head term
admits a finite limit through the critical derivative. No diagonal
grid assumption, and no restriction to a finite family of rays. -/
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


def NoEndpoint (p : Phase) (σ : Sign) (x : ℝ) : Prop :=
  ∀ N,physicalOrder p N → ∀ θ,onGrid σ N θ → x≠1+Real.cos θ

theorem first_ge_two (hx : 0<x) (hx' : x<2) (hn : leastResonantOrder p σ x n) : 2≤n := by
  obtain ⟨⟨hp,q,hq⟩,_⟩ := hn
  have hpos := hp.1
  by_contra! h
  exact collision_order_one_impossible hx hx' ((show n=1 by omega) ▸ hq)

theorem shift_upper (x : ℝ) :
    Tendsto (fun z : ℂ=>(x:ℂ)+z) (𝓝[openUpper] 0) (𝓝[openUpper] (x:ℂ)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have h : Continuous (fun z:ℂ=>(x:ℂ)+z) := continuous_const.add continuous_id
    simpa only [add_zero] using (h.tendsto 0).mono_left
        (show 𝓝[openUpper] 0≤𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with z hz
  change 0<((x:ℂ)+z).im
  simpa using (show 0<z.im from hz)

def limitsAt (f : ℂ → ℂ) : Prop :=
  ∃ v : ℂ,Tendsto f (𝓝[openUpper] 0) (𝓝 v)

theorem extension_limit {f g : ℂ → ℂ} {R : ℝ} (hR : 0<R) (hg : AnalyticAt ℂ g (x:ℂ))
    (he : EqOn g f (ball (x:ℂ) R ∩ openUpper)) (j : ℕ) :
    limitsAt (fun z=>iteratedDeriv j f ((x:ℂ)+z)) := by
  have ha : ContinuousAt (iteratedDeriv j g) (x:ℂ) := by
    simpa only [iteratedDeriv_eq_iterate] using (hg.iterated_deriv j).continuousAt
  have ht := ha.tendsto.comp ((shift_upper x).mono_right nhdsWithin_le_nhds)
  have hU : IsOpen (ball (x:ℂ) R ∩ openUpper) :=
    isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  refine ⟨_,ht.congr' ?_⟩
  filter_upwards [(shift_upper x).eventually
    (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hR)) self_mem_nhdsWithin :
      ball (x:ℂ) R ∩ openUpper ∈ 𝓝[openUpper] (x:ℂ))] with z hz
  have hf : g=ᶠ[𝓝 ((x:ℂ)+z)] f := eventually_of_mem (hU.mem_nhds hz) (fun _ hy=>he hy)
  exact hf.iteratedDeriv_eq j

theorem higher_k (hn : 2≤n) (hlt : n<N) : criticalOrder n < criticalOrder N := by
  apply lt_of_not_ge
  rw [criticalOrder_le_iff (by omega : 2≤N)]
  have ht := (criticalOrder_le_iff hn).mp le_rfl
  unfold criticalOrder at *
  have h4 := square_ge_four hn
  have hm : n*n+4 ≤ N*N := by nlinarith
  omega

theorem other_limit (hx : 0<x) (hx' : x<2) (hn : leastResonantOrder p σ x n)
    (hno : NoEndpoint p σ x) (hN : physicalOrder p N) (hne : N≠n)
    (hj : j≤criticalOrder n) :
    limitsAt (fun z=>iteratedDeriv j (particleCoefficient σ N) ((x:ℂ)+z)) := by
  have hn' := first_ge_two hx hx' hn
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · obtain ⟨g,R,hR,hg,he⟩ := order_without_collision_extension hN.1 σ hx hx' (hno N hN)
      (fun q hq=>hlt.not_ge (hn.2 N ⟨hN,q,hq⟩))
    exact extension_limit hR hg he j
  · have hk := hj.trans_lt (higher_k hn' hgt)
    have h := piece_limit (particle_model (by omega : 2≤N) σ hx hx' (hno N hN)) j hk.le
    simpa only [limitsAt,iteratedDeriv_comp_const_add,ite_eq_right hk.ne,sub_zero] using h

theorem limitsAt.sum {ι : Type*} {f : ι → ℂ → ℂ} (S : Finset ι) (h : ∀ i∈S,limitsAt (f i)) :
    limitsAt (fun z=>∑ i∈S,f i z) := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0,by simp only [Finset.sum_empty];exact tendsto_const_nhds⟩
  | @insert a S ha ih =>
    obtain ⟨v,hv⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨w,hw⟩ := ih (fun i hi=>h i (Finset.mem_insert_of_mem hi))
    exact ⟨v+w,by simpa only [Finset.sum_insert ha] using hv.add hw⟩

end
end LinIsing.ISO.Sharp

