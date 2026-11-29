import IsingCommon.UISDCLocalPhysicalDispersion

/-! The dispersion continuation agrees with the full angular root on the
whole upper spectral half-plane, hence on every real angle of the inward side. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex
open scoped Topology

theorem upper_radicand {W : ℂ} (hy : 0<W.im) : 1-W^2∈slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hx : W.re=0
  · left;simp [pow_two,Complex.mul_re,hx];positivity
  · right;simp only [Complex.sub_im,one_im,zero_sub,pow_two,Complex.mul_im]
    intro h
    have hne := mul_ne_zero hx hy.ne'
    apply hne
    linarith only [h,mul_comm W.re W.im]

theorem positive_real_sqrt {z : ℂ} (hz : z∈slitPlane) : 0<(z^(2⁻¹:ℂ)).re := by
  have h₁ := Complex.neg_pi_lt_arg z
  have h₂ := lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.slitPlane_arg_ne_pi hz)
  have hcos : 0<Real.cos (z.arg/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hz),Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  convert hcos using 2
  rw [show (2⁻¹:ℂ)=((1/2:ℝ):ℂ) by norm_num]
  simp only [Complex.mul_im,ofReal_im,ofReal_re,mul_zero,zero_add,Complex.log_im]
  ring

theorem physical_upper_root {W : ℂ} (hy : 0<W.im) :
    (ISO.upperRoot W).im<0 ∧ ‖ISO.upperRoot W‖<1 ∧
    exp (-arcoshLift W)=Angular.root W ∧ AnalyticAt ℂ arcoshLift W := by
  let z := 1-W^2
  let u := z^(2⁻¹:ℂ)
  have hsl := upper_radicand hy
  have hu : 0<u.re := positive_real_sqrt hsl
  have hs : u^2=1-W^2 := Complex.cpow_nat_inv_pow _ (n:=2) (by decide)
  have h₁ := congrArg Complex.re hs
  have h₂ := congrArg Complex.im hs
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,one_re,one_im,zero_sub] at h₁ h₂
  have hprod : u.re*u.im= -(W.re*W.im) := by linarith only [h₂,mul_comm u.re u.im,mul_comm W.re W.im]
  have hsq : (u.re^2-W.im^2)*(u.re^2+W.re^2)=u.re^2 := by
    have hz := congrArg (fun x : ℝ => x^2) hprod
    linear_combination u.re^2*h₁ + hz
  have hgap : 0<u.re^2-W.im^2 := by
    have hp : 0<(u.re^2-W.im^2)*(u.re^2+W.re^2) := by rw [hsq]; exact sq_pos_of_pos hu
    exact pos_of_mul_pos_left hp (by positivity)
  have hgt : W.im<u.re := by nlinarith [hu,hy]
  have him : (ISO.upperRoot W).im<0 := by
    change (W-I*u).im<0
    simp only [Complex.sub_im,Complex.mul_im,I_re,I_im,zero_mul,one_mul,zero_add]
    exact sub_neg.mpr hgt
  have ho := ISO.root_inside_of_imaginary_signs (ISO.upperRoot_solves W) hy him
  have hA : AnalyticAt ℂ ISO.upperRoot W := by
    have hpow : AnalyticAt ℂ (fun s : ℂ => (1-s^2)^(2⁻¹:ℂ)) W :=
      (analyticAt_const.sub (analyticAt_id.pow 2)).cpow analyticAt_const hsl
    exact analyticAt_id.sub (analyticAt_const.mul hpow)
  exact ⟨him,ho,by rw [exp_neg_arcoshLift]; exact (Angular.root_of_decaying (ISO.upperRoot_solves W) ho).symm,
    (hA.clog (Or.inr him.ne)).neg⟩

theorem all_inward_angular_roots (φ : ℝ) (B : ℂ→ℂ) {t : ℂ} (hin : 0<(B t*t).im) (hB : (B t).im<0) (δ : ℝ) :
    exp (-edgeDispersion φ B t δ)=
      Angular.root (((Real.cos φ:ℂ)+B t*t)+B t*(Angular.kernelSign true-(Real.cos (Real.pi+δ):ℂ))) ∧
    0<(edgeDispersion φ B t δ).re := by
  have hu := physical_upper_root (positive_energy_inward φ B hin hB δ)
  rw [complete_particle_spectral]
  refine ⟨hu.2.2.1,?_⟩
  have he := hu.2.1
  rw [←exp_neg_arcoshLift,norm_exp,Complex.neg_re,Real.exp_lt_one_iff,neg_lt_zero] at he
  exact he

end
end LinIsing.UISDC.Negative
