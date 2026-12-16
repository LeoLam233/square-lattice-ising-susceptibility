import IsingCommon.UISDCLocalPhysicalBeta

/-! Exact cost of replacing the complex physical Hessian by its positive
real part. The particle-independent factors cancel from the actual integral. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open MeasureTheory Set Complex

def betaPrefactor (n j : ℕ) : ℝ :=
  fullGaussian n*(2*(n:ℝ))^(alpha n)*(tau n)^(alpha n-(j:ℝ)-1)*
  (Real.Gamma ((j:ℝ)+1-alpha n)/Real.Gamma ((j:ℝ)+1))

theorem gaussian_constant_positive {n : ℕ} (hn : 0<n) : 0<fullGaussian n := by
  have hP : 0<factorialProduct n := Finset.prod_pos (fun i _ => div_pos (by exact_mod_cast i.factorial_pos) (by positivity))
  unfold fullGaussian
  positivity

theorem betaPrefactor_pos {n j : ℕ} (hn : 0<n) (hj : alpha n<(j:ℝ)+1) : 0<betaPrefactor n j := by
  have h₁ := gaussian_constant_positive hn
  have h₂ := IsingBulk.Anisotropic.NegativeDominance.tau_pos n hn
  have h₃ := Real.Gamma_pos_of_pos (sub_pos.mpr hj)
  have h₄ := Real.Gamma_pos_of_pos (by positivity : 0<(j:ℝ)+1)
  unfold betaPrefactor
  positivity

theorem physical_beta_split {d : ℕ} (hd : 0<d) (j : ℕ) (hj : alpha (d+1)<(j:ℝ)+1) {h : ℂ} (hh : 0<h.re) :
    physicalBetaPeriod d j h=(betaPrefactor (d+1) j:ℂ)*h^(-(alpha (d+1):ℂ)) := by
  rw [(physical_beta_value hd j hj hh).2,betaPrefactor]
  push_cast
  ring

theorem physical_beta_ratio {d : ℕ} (hd : 0<d) (j : ℕ) (hj : alpha (d+1)<(j:ℝ)+1) {h : ℂ} (hh : 0<h.re) :
    (physicalBetaPeriod d j (h.re:ℂ)).re/‖physicalBetaPeriod d j h‖=(‖h‖/h.re)^(alpha (d+1)) := by
  have hP := betaPrefactor_pos (n:=d+1) (by omega) hj
  have hh0 : 0<‖h‖ := hh.trans_le h.re_le_norm
  rw [physical_beta_split hd j hj hh,physical_beta_split hd j hj (h:= (h.re:ℂ)) hh]
  rw [show -(alpha (d+1):ℂ)=((-(alpha (d+1)):ℝ):ℂ) by push_cast;rfl,
    ←Complex.ofReal_cpow hh.le,norm_mul,Complex.norm_cpow_real]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hP]
  rw [Real.div_rpow hh0.le hh.le,Real.rpow_neg hh.le,Real.rpow_neg hh0.le]
  field_simp [hP.ne',(Real.rpow_pos_of_pos hh (alpha (d+1))).ne',(Real.rpow_pos_of_pos hh0 (alpha (d+1))).ne']

theorem log_norm_real_part {h : ℂ} (hh : 0<h.re) :
    0≤Real.log (‖h‖/h.re) ∧ Real.log (‖h‖/h.re)≤(h.im/h.re)^2/2 := by
  have hm : 1≤‖h‖/h.re := (one_le_div hh).mpr h.re_le_norm
  have hp : 0<‖h‖/h.re := zero_lt_one.trans_le hm
  have he : (‖h‖/h.re)^2=1+(h.im/h.re)^2 := by
    field_simp
    nlinarith only [Complex.sq_norm_sub_sq_re h]
  have hlog := Real.log_le_sub_one_of_pos (sq_pos_of_pos hp)
  rw [Real.log_pow,he] at hlog
  exact ⟨Real.log_nonneg hm,by norm_num at hlog ⊢;linarith⟩

end
end LinIsing.UISDC.Negative
