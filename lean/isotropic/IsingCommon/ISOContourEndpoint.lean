import IsingCommon.ISOContinuation
import IsingCommon.ISOSiteAnalytic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Endpoint estimate from the true upper physical transfer root, ISO
259–269. Its physical angle tends to zero, giving Im W/G→0 at W=1. -/
namespace LinIsing.ISO

noncomputable section
open Set Filter Complex
open scoped Topology BigOperators

def physicalPhase (W : ℂ) : ℂ := I*log (diskRoot W)

def physicalDamping (W : ℂ) : ℝ := -(physicalPhase W).im

theorem physicalPhase_exp {W : ℂ} (hW : offSegment W) : exp (-(physicalPhase W)*I)=diskRoot W := by
  have hd : diskRoot W≠0 := dispersion_ne_zero (diskRoot_spec hW).1
  rw [show -(physicalPhase W)*I=log (diskRoot W) by dsimp [physicalPhase]; linear_combination -log (diskRoot W)*I_sq,exp_log hd]

theorem cos_physicalPhase {W : ℂ} (hW : offSegment W) : cos (physicalPhase W)=W := by
  have hu := physicalPhase_exp hW
  have hplus : exp ((physicalPhase W)*I)=(diskRoot W)⁻¹ := by
    rw [←hu,←exp_neg]
    congr 1
    ring
  unfold cos
  rw [hplus,hu,add_comm,dispersion_sum (diskRoot_spec hW).1]
  ring

theorem damping_eq_log (W : ℂ) : physicalDamping W= -Real.log ‖diskRoot W‖ := by
  simp [physicalDamping,physicalPhase,Complex.mul_im,log_re]

theorem physicalDamping_pos {W : ℂ} (h : offSegment W) : 0<physicalDamping W := by
  rw [damping_eq_log]
  exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr (dispersion_ne_zero (diskRoot_spec h).1)) (diskRoot_spec h).2)

theorem physical_diskRoot_tendsto_endpoint : Tendsto diskRoot (𝓝[openUpper] (1:ℂ)) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (g:=fun W : ℂ => Real.sqrt (2*‖W-1‖)) (Eventually.of_forall (fun _ => norm_nonneg _))
  · filter_upwards [self_mem_nhdsWithin (s:=openUpper)] with W hW
    have hW' : offSegment W := Or.inl (show 0<W.im from hW).ne'
    obtain ⟨he,hn⟩ := diskRoot_spec hW'
    have hq : (diskRoot W-1)^2=2*diskRoot W*(W-1) := by unfold solvesDispersion at he; linear_combination he
    have hh := congrArg norm hq
    simp only [norm_pow,norm_mul,Complex.norm_ofNat] at hh
    apply Real.le_sqrt_of_sq_le
    rw [hh]
    nlinarith [mul_le_mul_of_nonneg_right hn.le (norm_nonneg (W-1))]
  · have hc : Continuous (fun W : ℂ => Real.sqrt (2*‖W-1‖)) := by fun_prop
    simpa using (hc.tendsto (1:ℂ)).mono_left nhdsWithin_le_nhds

theorem physicalPhase_tendsto_endpoint : Tendsto physicalPhase (𝓝[openUpper] (1:ℂ)) (𝓝 0) := by
  have hlog : ContinuousAt Complex.log 1 := continuousAt_clog (by simp)
  unfold physicalPhase
  simpa [Function.comp_def] using (tendsto_const_nhds (x:=I)).mul (hlog.tendsto.comp physical_diskRoot_tendsto_endpoint)

theorem phase_damping_imaginary_formula {W : ℂ} (hs : offSegment W) :
    W.im=Real.sin (physicalPhase W).re * Real.sinh (physicalDamping W) := by
  have h := congrArg Complex.im (cos_physicalPhase hs)
  rw [Complex.cos_eq] at h
  simp only [Complex.sub_im,Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.cos_ofReal_re,Complex.sin_ofReal_re,Complex.cosh_ofReal_re,Complex.sinh_ofReal_re,
    Complex.cos_ofReal_im,Complex.sin_ofReal_im,Complex.cosh_ofReal_im,Complex.sinh_ofReal_im] at h
  rw [physicalDamping,Real.sinh_neg]
  linarith

theorem endpoint_im_over_damping :
    Tendsto (fun W : ℂ => W.im / physicalDamping W) (𝓝[openUpper] 1) (𝓝 0) := by
  let F := 𝓝[openUpper] (1:ℂ)
  have hG : Tendsto physicalDamping F (𝓝 0) := by
    unfold physicalDamping F
    simpa [Function.comp_def] using (Complex.continuous_im.tendsto 0 |>.comp physicalPhase_tendsto_endpoint).neg
  have hpos : ∀ᶠ W in F, physicalDamping W≠0 := by
    filter_upwards [self_mem_nhdsWithin (s:=openUpper)] with W hw
    exact (physicalDamping_pos (Or.inl (show 0<W.im from hw).ne')).ne'
  have hGt : Tendsto physicalDamping F (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨hG,hpos⟩
  have hsinh : Tendsto (fun t : ℝ => Real.sinh t/t) (𝓝[≠] 0) (𝓝 1) := by
    have he : slope Real.sinh 0=(fun t : ℝ => Real.sinh t/t) := by funext t; simp [slope_def_field]
    simpa [he] using (Real.hasDerivAt_sinh 0).tendsto_slope
  have hsin : Tendsto (fun W : ℂ => Real.sin (physicalPhase W).re) F (𝓝 0) := by
    simpa [F,Function.comp_def] using (Real.continuous_sin.tendsto 0).comp ((Complex.continuous_re.tendsto 0).comp physicalPhase_tendsto_endpoint)
  have hr : Tendsto (fun W : ℂ => Real.sin (physicalPhase W).re*(Real.sinh (physicalDamping W)/physicalDamping W)) F (𝓝 0) := by
    simpa using hsin.mul (hsinh.comp hGt)
  apply hr.congr'
  filter_upwards [self_mem_nhdsWithin (s:=openUpper)] with W hw
  rw [phase_damping_imaginary_formula (Or.inl (show 0<W.im from hw).ne')]
  ring

theorem endpoint_damping_dominates (M : ℝ) (hM : 0<M) :
    ∃ δ : ℝ, 0<δ ∧ ∀ W : ℂ, 0<W.im → ‖W-1‖<δ → M*W.im≤physicalDamping W := by
  have h := endpoint_im_over_damping.eventually_lt_const (inv_pos.mpr hM)
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨δ,hδ,hin⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ,hδ,?_⟩
  intro W hw hδW
  have ht := hin (y:=W) (by simpa [dist_eq_norm] using hδW) hw
  have hG := physicalDamping_pos (Or.inl hw.ne')
  have hlt := (div_lt_iff₀ hG).mp ht
  have hz := mul_lt_mul_of_pos_left hlt hM
  rw [←mul_assoc,mul_inv_cancel₀ hM.ne',one_mul] at hz
  exact hz.le

end
end LinIsing.ISO
