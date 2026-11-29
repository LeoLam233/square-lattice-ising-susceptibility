import IsingCommon.UISDCCircleLogs
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The disk submean in ISO 176. Jensen's circle formula gives the lower
bound at each radius. Averaging those inequalities against the actual
rotation-invariant planar Lebesgue measure gives the disk estimate.
The continuous log truncation is harmless because both determinant row
bounds are at least one; it avoids evaluating log at a zero. -/
namespace LinIsing.ISO

noncomputable section
open MeasureTheory Set Metric Filter Complex Function Real
open scoped Topology BigOperators

def logEnvelope (f : ℂ → ℂ) (z : ℂ) : ℝ := Real.log (max 1 ‖f z‖)

theorem logEnvelope_nonneg (f : ℂ → ℂ) (z : ℂ) : 0 ≤ logEnvelope f z :=
  Real.log_nonneg (le_max_left _ _)

theorem logEnvelope_continuousOn {f : ℂ → ℂ} {s : Set ℂ} (hf : ContinuousOn f s) :
    ContinuousOn (logEnvelope f) s := by
  unfold logEnvelope
  exact (continuousOn_const.sup hf.norm).log (fun _ _ => (zero_lt_one.trans_le (le_max_left _ _)).ne')

private theorem unit_circle_submean {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (h0 : f 0 ≠ 0) :
    Real.log ‖f 0‖ ≤ circleAverage (logEnvelope f) 0 1 := by
  have hf' : AnalyticOnNhd ℂ f (closedBall 0 |(1:ℝ)|) := by simpa using hf
  have hlow := LinIsing.UISDC.CircleLogs.analytic_log_submean (by norm_num : (0:ℝ)<1) hf h0
  apply hlow.trans
  apply circleAverage_mono ((hf'.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm)
    ((logEnvelope_continuousOn hf.continuousOn).mono sphere_subset_closedBall |>.circleIntegrable (by norm_num))
  intro z _
  by_cases hz : f z=0
  · simp [logEnvelope,hz]
  · exact Real.log_le_log (norm_pos_iff.mpr hz) (le_max_right _ _)

theorem rotation_setIntegral_ball (g : ℂ → ℝ) (r θ : ℝ) :
    (∫ z in ball (0 : ℂ) r, g (z*circleMap 0 1 θ)) = ∫ z in ball (0 : ℂ) r, g z := by
  let L := rotation (Circle.exp θ)
  have hpre : L ⁻¹' ball (0 : ℂ) r = ball 0 r := by
    ext z
    simp only [mem_preimage,mem_ball,dist_zero_right,L.norm_map]
  have h := L.measurePreserving.setIntegral_preimage_emb L.toHomeomorph.measurableEmbedding g (ball 0 r)
  rw [hpre] at h
  simpa only [L,rotation_apply,Circle.coe_exp,circleMap_zero,Complex.ofReal_one,one_mul,mul_one,mul_comm] using h

theorem integrated_rotation_submean {g : ℂ → ℝ} {r b : ℝ}
    (hg : ContinuousOn g (closedBall 0 r))
    (hcircle : ∀ z ∈ ball (0 : ℂ) r, b ≤ circleAverage (fun w => g (z*w)) 0 1) :
    (volume : Measure ℂ).real (ball 0 r)*b ≤ ∫ z in ball 0 r, g z := by
  let J := Ioc (0 : ℝ) (2*Real.pi)
  let B := ball (0 : ℂ) r
  let v := fun (x : ℂ × ℝ) => x.1*circleMap 0 1 x.2
  let F := fun x => g (v x)
  let T := closedBall (0 : ℂ) r ×ˢ Icc (0 : ℝ) (2*Real.pi)
  have hvc : Continuous v := by dsimp [v,circleMap]; fun_prop
  have hmap : MapsTo v T (closedBall 0 r) := by
    intro x hx
    have h : ‖x.1‖ ≤ r := by simpa using hx.1
    simpa [v,norm_mul] using h
  have hfc : ContinuousOn F T := hg.comp hvc.continuousOn hmap
  have hF : Integrable F (((volume : Measure ℂ).restrict B).prod ((volume : Measure ℝ).restrict J)) := by
    rw [Measure.prod_restrict,←Measure.volume_eq_prod]
    exact (hfc.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
      (prod_mono ball_subset_closedBall Ioc_subset_Icc_self)
  have hi : IntegrableOn (fun z => ∫ θ in J, F (z,θ)) B volume := hF.integral_prod_left
  have hconst : IntegrableOn (fun _ : ℂ => (2*Real.pi)*b) B volume := integrableOn_const measure_ball_lt_top.ne
  have hle : ∀ z ∈ B, (2*Real.pi)*b ≤ ∫ θ in J, F (z,θ) := by
    intro z hz
    have h := hcircle z hz
    rw [circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le Real.two_pi_pos.le] at h
    change b ≤ (2*Real.pi)⁻¹ * ∫ θ in J, F (z,θ) at h
    rwa [←div_eq_inv_mul,le_div_iff₀ Real.two_pi_pos,mul_comm] at h
  have hbound := setIntegral_mono_on hconst hi measurableSet_ball hle
  have hswap : (∫ z in B, ∫ θ in J, F (z,θ)) = ∫ θ in J, ∫ z in B, F (z,θ) :=
    integral_integral_swap hF
  have hinner : ∀ θ : ℝ, (∫ z in B, F (z,θ)) = ∫ z in B, g z := rotation_setIntegral_ball g r
  rw [hswap] at hbound
  simp_rw [hinner] at hbound
  rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at hbound
  have hJ : (volume : Measure ℝ).real J=2*Real.pi := by simp [J,Real.volume_real_Ioc_of_le Real.two_pi_pos.le]
  rw [hJ] at hbound
  apply le_of_mul_le_mul_left _ Real.two_pi_pos
  dsimp [B] at hbound
  convert hbound using 1
  ring

theorem analytic_disk_submean {f : ℂ → ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (h0 : f 0 ≠ 0) :
    (volume : Measure ℂ).real (ball 0 r) * Real.log ‖f 0‖ ≤ ∫ z in ball 0 r, logEnvelope f z := by
  apply integrated_rotation_submean (logEnvelope_continuousOn hf.continuousOn)
  intro z hz
  have hnorm : ‖z‖ < r := by simpa using hz
  have hA : AnalyticOnNhd ℂ (fun w : ℂ => f (z*w)) (closedBall 0 1) := by
    intro w hw
    have hwn : ‖w‖ ≤ 1 := by simpa using hw
    have hzw : z*w∈closedBall (0:ℂ) r := by
      rw [mem_closedBall,dist_zero_right,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hwn).trans hnorm.le
    exact (hf _ hzw).comp (analyticAt_const.mul analyticAt_id)
  have h := unit_circle_submean hA (by simpa using h0)
  change Real.log ‖f (z*0)‖ ≤ circleAverage (fun w => logEnvelope f (z*w)) 0 1 at h
  simpa only [mul_zero] using h

end
end LinIsing.ISO
