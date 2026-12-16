import IsingCommon.ExactAxis

/-! Every physical particle without an endpoint obstruction has a
convergent local model on the entire (not just radial) upper half disk. -/
namespace LinIsing.ISO.Sharp
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000


def HasModel (n : ℕ) (f : ℂ → ℂ) (C : ℂ) : Prop :=
  ∃ P B : ℂ → ℂ, AnalyticAt ℂ P 0 ∧ AnalyticAt ℂ B 0 ∧ B 0=C ∧
    ∀ᶠ η in 𝓝[openUpper] 0, f =ᶠ[𝓝 η] fun z => P z + B z * shapeFn n z

theorem cast_axis :
    Tendsto (fun t : ℝ=>I*(t:ℂ)) (𝓝[>] 0) (𝓝[openUpper] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa only [mul_comm I] using shifted_axis_tendsto
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  change 0<(I*(t:ℂ)).im
  simpa using ht

theorem axis_particle (hm : 0<m) (σ : Sign) (hx : 0<x) (hx' : x<2)
    (hno : ∀ θ,onGrid σ (m+1) θ → x≠1+Real.cos θ) :
    AxisModel (m+1) (fun z => particleCoefficient σ (m+1) ((x:ℂ)+z))
      (jetUnit (m+1) * (amplitude σ x (m+1):ℂ)) := by
  let S := collisionCenters σ x m
  have h := (Filter.eventually_all_finset S).mpr
    (fun q hq=>chart_model hm hx hx' (collisionCenters_mem.mp hq))
  obtain ⟨R,hR,G,hG,he,_⟩ := (h.and (finite_unrotated_periods hm σ hx hx' hno)).exists
  have hs := AxisModel.finSum (n:=m+1) (F:=fun q=>localChartIntegral m σ x q 1 R)
    (c:=fun q=>jetUnit (m+1)*(weight (m+1) x q:ℂ)) S hR
  have hmass : (∑ q∈S,jetUnit (m+1)*(weight (m+1) x q:ℂ)) =
      jetUnit (m+1)*(amplitude σ x (m+1):ℂ) := by
    rw [amplitude,Nat.add_sub_cancel,Finset.mul_sum,Complex.ofReal_sum,← Finset.mul_sum]
    rfl
  rw [hmass] at hs
  have hg : AnalyticAt ℂ (fun z=>G ((x:ℂ)+z)) 0 :=
    hG.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
  have hs' := (AxisModel.analytic _ hg).add hs
  rw [zero_add] at hs'
  obtain ⟨p,b,hp,hb,eb,u⟩ := hs'
  refine ⟨p,b,hp,hb,eb,?_⟩
  filter_upwards [u,cast_axis.eventually he] with t ht hu
  exact hu.eq_of_nhds.trans ht

theorem upper_slit : openUpper ⊆ slitPlane :=
  fun _ hw => Or.inr (show 0 < Complex.im _ from hw).ne'

theorem transfer_model {f : ℂ → ℂ} {C : ℂ} (hf : AnalyticOnNhd ℂ f slitEnergySet)
    (h : AxisModel n (fun z => f ((x:ℂ)+z)) C) :
    HasModel n (fun z => f ((x:ℂ)+z)) C := by
  obtain ⟨p,b,hp,hb,eb,hline⟩ := h
  refine ⟨p,b,hp,hb,eb,?_⟩
  obtain ⟨δ,hδ,hline'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hline
  obtain ⟨u,hu,ha⟩ := Metric.eventually_nhds_iff.mp
    (hp.eventually_analyticAt.and hb.eventually_analyticAt)
  let d:=min δ u
  have hd : 0<d:=lt_min hδ hu
  let G := fun w : ℂ=>p (w-x)+b (w-x)*shapeFn n (w-x)
  have hg : AnalyticOnNhd ℂ G (ball (x:ℂ) d ∩ openUpper) := by
    intro w hw
    have hw' : w-(x:ℂ) ∈ openUpper := by
      change 0 < (w-(x:ℂ)).im
      simpa using (show 0<w.im from hw.2)
    have hy := ha (y:=w-(x:ℂ)) (by
      rw [dist_zero_right,←dist_eq_norm];exact hw.1.trans_le (min_le_right _ _))
    exact (hy.1.add (hy.2.mul (shape_analytic n (upper_slit hw')))).comp (f:=fun z : ℂ=>z-x) (x:=w)
      (analyticAt_id.sub analyticAt_const)
  have hgf := upper_axis_identity hd hf hg (by
    intro t ht
    have ht' : t∈Ioo 0 δ := ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
    have e : f ((x:ℂ)+I*t) = p (I*t)+b (I*t)*shapeFn n (I*t) := hline' ht'
    simpa only [G,energyHeight,add_sub_cancel_left,mul_comm (t:ℂ) I] using e.symm)
  apply upper_local_equality
  filter_upwards [ball_mem_nhds (0:ℂ) hd] with z hz
  intro him
  have hw : (x:ℂ)+z ∈ ball (x:ℂ) d ∩ openUpper := by
    refine ⟨by simpa [mem_ball,dist_eq_norm] using hz,?_⟩
    change 0 < ((x:ℂ)+z).im
    simpa using him
  simpa only [G,add_sub_cancel_left] using (hgf hw).symm

theorem particle_model (hn : 2≤n) (σ : Sign) (hx : 0<x) (hx' : x<2)
    (hno : ∀ θ,onGrid σ n θ → x≠1+Real.cos θ) :
    HasModel n (fun z => particleCoefficient σ n ((x:ℂ)+z))
      (jetUnit n * (amplitude σ x n:ℂ)) := by
  obtain _|m := n
  · omega
  exact transfer_model (physical_particle_slit_analytic (Nat.succ_pos m) σ)
    (axis_particle (by omega) σ hx hx' hno)

end
end LinIsing.ISO.Sharp

