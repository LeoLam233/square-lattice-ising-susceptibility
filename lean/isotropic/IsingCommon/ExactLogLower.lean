import IsingCommon.ExactModels
import IsingCommon.UISDCLocalA4SharpJets

/-! Uniform complex-log jet estimates. These limits hold throughout the
slit plane, allowing approach with arbitrarily small vertical component. -/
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

theorem norm_slit :
    Tendsto (fun z : ℂ=>‖z‖) (𝓝[slitPlane] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa only [norm_zero] using (continuous_norm.tendsto (0:ℂ)).mono_left
      (show 𝓝[slitPlane] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact norm_pos_iff.mpr (slitPlane_ne_zero hz)

theorem power_log_zero (p : ℕ) (hp : 0<p) (C : ℂ) :
    Tendsto (fun z : ℂ=>z^p*(Complex.log z+C)) (𝓝[slitPlane] 0) (𝓝 0) := by
  have hl : Tendsto (fun z : ℂ=>|Real.log ‖z‖| * ‖z‖^p) (𝓝[slitPlane] 0) (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast,abs_mul,abs_pow,abs_norm,abs_zero] using
      ((tendsto_log_mul_rpow_nhdsGT_zero (show 0<(p:ℝ) by exact_mod_cast hp)).comp norm_slit).abs
  have ht : Tendsto (fun z : ℂ=>‖z‖^p) (𝓝[slitPlane] 0) (𝓝 0) := by
    simpa only [zero_pow hp.ne'] using (norm_slit.mono_right nhdsWithin_le_nhds).pow p
  have hu := hl.add (ht.mul_const (π+‖C‖))
  simp only [zero_mul,add_zero] at hu
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun z=>norm_nonneg _) _ hu
  intro z
  have h : ‖Complex.log z‖ ≤ |Real.log ‖z‖|+π :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (by
      rw [Complex.log_re,Complex.log_im];exact add_le_add le_rfl (abs_arg_le_pi z))
  rw [norm_mul,norm_pow]
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h le_rfl))
    (pow_nonneg (norm_nonneg z) p)).trans
  exact le_of_eq (by ring)

theorem log_lower {B : ℂ → ℂ} (hB : AnalyticAt ℂ B 0)
    (m j : ℕ) (hj : j<m) (A : ℂ) :
    Tendsto (fun z => iteratedDeriv j (fun w => B w*complexLogMonomial m A w) z)
      (𝓝[slitPlane] 0) (𝓝 0) := by
  let T (i : ℕ) (z : ℂ) :=
    ((j.choose i : ℂ)*iteratedDeriv i B z*A/((m-(j-i)).factorial : ℂ))*
      (z^(m-(j-i))*(Complex.log z+((harmonic m : ℂ)-(harmonic (m-(j-i)) : ℂ))))
  have hT (i : ℕ) (_hi : i∈Finset.range (j+1)) : Tendsto (T i) (𝓝[slitPlane] 0) (𝓝 0) := by
    have hc : ContinuousAt (iteratedDeriv i B) 0 := by
      simpa only [iteratedDeriv_eq_iterate] using (hB.iterated_deriv i).continuousAt
    have hleft := ((hc.tendsto.mono_left (show 𝓝[slitPlane] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).const_mul (j.choose i : ℂ)).mul_const A
    have hright := power_log_zero (m-(j-i)) (by omega)
      ((harmonic m : ℂ)-(harmonic (m-(j-i)) : ℂ))
    simpa only [T,mul_zero] using (hleft.div_const ((m-(j-i)).factorial : ℂ)).mul hright
  have hs : Tendsto (fun z => ∑ i∈Finset.range (j+1),T i z) (𝓝[slitPlane] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (j+1)) hT
  apply hs.congr'
  filter_upwards [nhdsWithin_le_nhds hB.eventually_analyticAt,
    self_mem_nhdsWithin] with z hBe he
  rw [iteratedDeriv_fun_mul (f := B) (g := complexLogMonomial m A) hBe.contDiffAt
    (complexLogMonomial_analyticAt m A he).contDiffAt]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDeriv_complexLogMonomial m (j-i) (by omega) A he]
  dsimp [T]
  ring

end
end LinIsing.ISO.Sharp

