import IsingCommon.UISDCCircleLogs
import Mathlib.Analysis.Meromorphic.IsolatedZeros

/-! The one-coordinate submean step on the product of root circles.
Already restored numerator factors remain in the analytic function; all
new numerators incident to this coordinate are averaged at once. -/
noncomputable section
namespace LinIsing.UISDC.CircleLogs
open Set Metric Real Filter MeasureTheory
open scoped Topology BigOperators

private theorem nonzero_on_circle {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hn : f c≠0) :
    ∀ᶠ z in codiscreteWithin (sphere c |r|), f z≠0 := by
  have hc : c∈closedBall c r := mem_closedBall_self hr.le
  have h0 : meromorphicOrderAt f c≠⊤ := by
    rw [(hf c hc).meromorphicOrderAt_eq,(hf c hc).analyticOrderAt_eq_zero.mpr hn]
    simp
  have hfinite := hf.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem
    ⟨⟨c,hc⟩,(convex_closedBall c r).isPreconnected⟩
  apply (MeromorphicAt.MeromorphicOn.codiscreteWithin_setOfPred_ne_zero hf.meromorphicOn (hfinite.mp ⟨c,hc,h0⟩)).filter_mono
  apply codiscreteWithin_mono
  simpa only [abs_of_pos hr] using (sphere_subset_closedBall (x:=c) (ε:=r))

/-- One true Jensen average bounds the undeleted analytic factor and
the product of every numerator assigned to this coordinate. The bound
for the enlarged product is needed only on this coordinate circle. -/
theorem restore_numerators {ι : Type*} (s : Finset ι) (b : ι → ℂ)
    {f : ℂ → ℂ} {c : ℂ} {r B : ℝ} (hr : 0<r) (hB : 0<B)
    (hf : AnalyticOnNhd ℂ f (closedBall c r))
    (hb : ∀ z∈sphere c r, ‖f z‖*(∏ i ∈ s,‖z-b i‖)≤B) :
    ‖f c‖*r^s.card≤B := by
  classical
  by_cases h0 : f c=0
  · simp [h0,hB.le]
  let T := fun z : ℂ => log ‖f z‖+∑ i∈s,log ‖z-b i‖
  have hI : CircleIntegrable (fun z => log ‖f z‖) c r :=
    (hf.mono (by simpa only [abs_of_pos hr] using (sphere_subset_closedBall (x:=c) (ε:=r)))).meromorphicOn.circleIntegrable_log_norm
  have hJ (i : ι) : CircleIntegrable (fun z => log ‖z-b i‖) c r := circleIntegrable_log_norm_sub_const r
  have hS : CircleIntegrable (fun z => ∑ i∈s,log ‖z-b i‖) c r := by
    exact CircleIntegrable.fun_sum s (fun i _ => hJ i)
  have ht : CircleIntegrable T c r := hI.add hS
  have hg : ∀ᶠ z in codiscreteWithin (sphere c |r|), ∀ i∈s,z≠b i := by
    apply (eventually_all_finset s).2
    intro i _
    exact compl_singleton_mem_codiscreteWithin (b i)
  have hm : T =ᶠ[codiscreteWithin (sphere c |r|)] fun z => min (T z) (log B) := by
    filter_upwards [nonzero_on_circle hr hf h0,hg,self_mem_codiscreteWithin _] with z hz hzb hs
    have hn (i) (hi : i∈s) : ‖z-b i‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hzb i hi))
    have hp := Finset.prod_ne_zero_iff.mpr hn
    have hgz := hb z (by simpa only [abs_of_pos hr] using hs)
    apply Eq.symm; apply min_eq_left
    change log ‖f z‖ + ∑ i∈s, log ‖z-b i‖≤log B
    rw [←Real.log_prod hn,←Real.log_mul (norm_ne_zero_iff.mpr hz) hp]
    exact Real.log_le_log (mul_pos (norm_pos_iff.mpr hz) (Finset.prod_pos (fun i hi => lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hn i hi))))) hgz
  have hmean : circleAverage T c r≤log B := by
    rw [circleAverage_congr_codiscreteWithin hm hr.ne']
    exact circleAverage_mono_on_of_le_circle ((circleIntegrable_congr_codiscreteWithin hm).mp ht)
      (fun z _ => min_le_right _ _)
  rw [show circleAverage T c r=circleAverage (fun z => log ‖f z‖) c r+
      ∑ i∈s,circleAverage (fun z => log ‖z-b i‖) c r from by
        dsimp only [T]
        rw [circleAverage_fun_add hI hS,circleAverage_fun_sum (fun i _ => hJ i)]] at hmean
  have hsum := Finset.sum_le_sum (s:=s) (fun i _ => deleted_numerator_lower c (b i) hr)
  rw [Finset.sum_const,nsmul_eq_mul] at hsum
  have hlogs := (add_le_add (analytic_log_submean hr hf h0) hsum).trans hmean
  apply (Real.log_le_log_iff (mul_pos (norm_pos_iff.mpr h0) (pow_pos hr _)) hB).mp
  simpa only [Real.log_mul (norm_ne_zero_iff.mpr h0) (pow_ne_zero _ hr.ne'),Real.log_pow] using hlogs

end LinIsing.UISDC.CircleLogs
