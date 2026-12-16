import IsingCommon.ExactLogLower
import IsingCommon.ExactParticle

/-! Bounded finite parts and unrestricted lower jets of a physical model. -/
namespace LinIsing.ISO.Sharp
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000

set_option backward.isDefEq.respectTransparency false

theorem log_top {B : ℂ → ℂ} (hB : AnalyticAt ℂ B 0) (m : ℕ) :
    Tendsto (fun z => iteratedDeriv m (fun w => B w*complexLogMonomial m 1 w) z -
      B 0 * Complex.log z) (𝓝[slitPlane] 0) (𝓝 (B 0*(harmonic m : ℂ))) := by
  have hQ := analyticAt_scalar_dslope hB
  have ht := (log_lower hQ (m+1) m (by omega) 1).const_mul ((m+1:ℕ):ℂ)
  have hl := ht.const_add (B 0*(harmonic m : ℂ))
  simp only [mul_zero,add_zero] at hl
  apply hl.congr'
  filter_upwards [nhdsWithin_le_nhds hQ.eventually_analyticAt,self_mem_nhdsWithin] with z hQz hz
  have heq : (fun w => B w*complexLogMonomial m 1 w)=ᶠ[𝓝 z]
      (fun w => B 0*complexLogMonomial m 1 w+
        ((m+1 : ℕ) : ℂ)*(dslope B 0 w*complexLogMonomial (m+1) 1 w)) :=
    Eventually.of_forall (log_product_split B m 1)
  have hlog : iteratedDeriv m (complexLogMonomial m 1) z = Complex.log z+(harmonic m : ℂ) := by
    simpa using iteratedDeriv_complexLogMonomial m m le_rfl 1 hz
  rw [heq.iteratedDeriv_eq m,iteratedDeriv_fun_add
    (f := fun w => B 0*complexLogMonomial m 1 w)
    (g := fun w => ((m+1 : ℕ) : ℂ)*(dslope B 0 w*complexLogMonomial (m+1) 1 w))
    ((analyticAt_const.mul (complexLogMonomial_analyticAt m 1 hz)).contDiffAt)
    ((analyticAt_const.mul (hQz.mul (complexLogMonomial_analyticAt (m+1) 1 hz))).contDiffAt),
    iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,hlog]
  ring

def leading (n : ℕ) (C z : ℂ) := if Odd n then C*Complex.log z else C/z^(1/2 : ℂ)

theorem model_top {B : ℂ → ℂ} (hB : AnalyticAt ℂ B 0) (n : ℕ) :
    ∃ L : ℂ,Tendsto (fun z => iteratedDeriv (criticalOrder n) (fun w => B w*shapeFn n w) z -
      leading n (B 0) z) (𝓝[slitPlane] 0) (𝓝 L) := by
  by_cases h : Odd n
  · simp only [leading,shapeFn,h,ite_true]
    exact ⟨_,log_top hB (criticalOrder n)⟩
  · simp only [leading,shapeFn,h,ite_false]
    exact ⟨_,by simpa using half_product_top_limit hB (criticalOrder n) 1⟩

theorem model_lower {B : ℂ → ℂ} (hB : AnalyticAt ℂ B 0) (n j : ℕ) (hj : j<criticalOrder n) :
    Tendsto (fun z => iteratedDeriv j (fun w => B w*shapeFn n w) z)
      (𝓝[slitPlane] 0) (𝓝 0) := by
  unfold shapeFn
  split
  · exact log_lower hB _ j hj 1
  · exact half_product_lower_limit hB _ j hj 1

theorem piece_limit {f : ℂ → ℂ} {C : ℂ} (h : HasModel n f C) (j : ℕ) (hj : j≤criticalOrder n) :
    ∃ L : ℂ,Tendsto (fun z => iteratedDeriv j f z -
      (if j=criticalOrder n then leading n C z else 0)) (𝓝[openUpper] 0) (𝓝 L) := by
  obtain ⟨p,b,hp,hb,eb,he⟩ := h
  subst C
  have hM : ∃ v : ℂ,Tendsto (fun z => iteratedDeriv j (fun w=>b w*shapeFn n w) z -
      (if j=criticalOrder n then leading n (b 0) z else 0)) (𝓝[slitPlane] 0) (𝓝 v) := by
    rcases eq_or_lt_of_le hj with rfl|h
    · simpa using model_top hb n
    · exact ⟨0,by simpa [h.ne] using model_lower hb n j h⟩
  obtain ⟨v,hv⟩ := hM
  have ha : ContinuousAt (iteratedDeriv j p) 0 := by
    simpa only [iteratedDeriv_eq_iterate] using (hp.iterated_deriv j).continuousAt
  have ht := (ha.tendsto.mono_left nhdsWithin_le_nhds).add
    (hv.mono_left (nhdsWithin_mono _ upper_slit))
  refine ⟨_,ht.congr' ?_⟩
  filter_upwards [he,nhdsWithin_le_nhds hp.eventually_analyticAt,
      nhdsWithin_le_nhds hb.eventually_analyticAt,self_mem_nhdsWithin] with z hz hpz hbz hu
  rw [hz.iteratedDeriv_eq j,iteratedDeriv_fun_add (f:=p) (g:=fun w=>b w*shapeFn n w)
    hpz.contDiffAt (hbz.mul (shape_analytic n (upper_slit hu))).contDiffAt]
  ring

end
end LinIsing.ISO.Sharp

