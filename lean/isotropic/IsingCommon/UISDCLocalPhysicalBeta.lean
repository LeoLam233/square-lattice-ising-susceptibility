import IsingCommon.UISDCLocalManuscriptPeriods
import IsingCommon.UISDCLocalNonzeroModel

/-! Original 2450–2459. The physical negative-edge beta integral uses
independent H0 coordinates and the principal powers of the right-half-plane
Hessian. The complete fixed-total-momentum beta theorem is instantiated. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Complex MeasureTheory Set
open IsingBulk.AnisoF002.NegativeHT.Angular IsingBulk.AnisoF002.RegularTail
open BoundaryJets.Appendix BoundaryJets.Appendix.CommonHalfPlaneBeta
open scoped BigOperators

def fullGaussian (n : ℕ) : ℝ :=
  Real.pi^(((n:ℝ)-1)/2)*(n.factorial:ℝ)*factorialProduct n/Real.sqrt n

def physicalBetaKernel (d j : ℕ) (h : ℂ) (v : constrainedPlane d) : ℂ :=
  (planeVandermonde v:ℂ)/((tau (d+1):ℂ)+h/(2*((d+1:ℕ):ℂ))*((‖v‖^2:ℝ):ℂ))^(j+1)

def physicalBetaPeriod (d j : ℕ) (h : ℂ) : ℂ :=
  ∫ v : constrainedPlane d,physicalBetaKernel d j h v ∂independentMeasure d

theorem beta_branch_positive_scale {a : ℝ} {b : ℂ} (ha : 0<a) (hb : 0<b.re) (s : ℝ) (p : ℕ) :
    betaBranchPower s p (a:ℂ) b=b^(-(s:ℂ))*((a^(s-(p:ℝ)):ℝ):ℂ) := by
  have hb0 : b≠0 := by intro he;simp [he] at hb
  have ha0 : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hsl : b∈Complex.slitPlane := Or.inl hb
  have hlog : Complex.log ((a:ℂ)/b)=(Real.log a:ℂ)-Complex.log b := by
    rw [div_eq_mul_inv,Complex.log_ofReal_mul ha (inv_ne_zero hb0),Complex.log_inv b (Complex.slitPlane_arg_ne_pi hsl)]
    ring
  have hp : b⁻¹^p=Complex.exp (-(p:ℂ)*Complex.log b) := by
    rw [neg_mul,Complex.exp_neg,Complex.exp_nat_mul,Complex.exp_log hb0,inv_pow]
  rw [betaBranchPower,hp,Complex.cpow_def_of_ne_zero (div_ne_zero ha0 hb0),hlog,
    Complex.cpow_def_of_ne_zero hb0,Real.rpow_def_of_pos ha,Complex.ofReal_exp,
    ←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem scaled_right_power {h : ℂ} (hh : h≠0) {c : ℝ} (hc : 0<c) (s : ℝ) :
    (h/(c:ℂ))^(-(s:ℂ))=((c^s:ℝ):ℂ)*h^(-(s:ℂ)) := by
  have hc0 : (c:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero hh hc0),
    show h/(c:ℂ)=((c⁻¹:ℝ):ℂ)*h by push_cast;ring,
    Complex.log_ofReal_mul (inv_pos.mpr hc) hh,Real.log_inv,Real.rpow_def_of_pos hc,
    Complex.ofReal_exp,Complex.cpow_def_of_ne_zero hh,←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem physical_shape (d : ℕ) :
    ((d:ℝ)+((d+1:ℕ):ℝ)*(((d+1:ℕ):ℝ)-1))/2=alpha (d+1) := by
  unfold alpha
  push_cast
  ring

theorem full_gaussian_from_period (d : ℕ) :
    Real.pi^((d:ℝ)/2)*((d+1).factorial:ℝ)*partialMehtaProduct (d+1)/Real.sqrt ((d+1:ℕ):ℝ)=
      fullGaussian (d+1) := by
  have h : partialMehtaProduct (d+1)=factorialProduct (d+1) := by
    unfold partialMehtaProduct factorialProduct
    exact Fin.prod_univ_eq_prod_range (fun i : ℕ => (i.factorial:ℝ)/(2:ℝ)^i) _
  rw [h,fullGaussian]
  push_cast
  ring_nf

theorem physical_beta_value {d : ℕ} (hd : 0<d) (j : ℕ) (hj : alpha (d+1)<(j:ℝ)+1)
    {h : ℂ} (hh : 0<h.re) :
    Integrable (physicalBetaKernel d j h) (independentMeasure d) ∧
    physicalBetaPeriod d j h=
      (fullGaussian (d+1):ℂ)*(((2*((d+1:ℕ):ℝ))^(alpha (d+1)):ℝ):ℂ)*
      h^(-(alpha (d+1):ℂ))*(((tau (d+1))^(alpha (d+1)-(j:ℝ)-1):ℝ):ℂ)*
      ((Real.Gamma ((j:ℝ)+1-alpha (d+1))/Real.Gamma ((j:ℝ)+1):ℝ):ℂ) := by
  let n := d+1
  let c : ℝ := 2*(n:ℝ)
  let b : ℂ := h/(c:ℂ)
  have hc : 0<c := by dsimp [c,n];positivity
  have hτ : 0<tau n := IsingBulk.Anisotropic.NegativeDominance.tau_pos n (by omega)
  have hb : 0<b.re := by dsimp [b];rw [Complex.div_ofReal_re]; exact div_pos hh hc
  have hr : InCommonOpenHalfPlane ((tau n:ℂ)+b*((0:ℝ)^2/(n:ℝ):ℝ)) b := by
    refine ⟨1,?_,?_⟩ <;> simpa using (by first | exact hτ | exact hb)
  have hp : ((d:ℝ)+(n:ℝ)*((n:ℝ)-1))/2<((j+1:ℕ):ℝ) := by rw [physical_shape];simpa using hj
  let f := fun x : Fin (d+1) → ℝ => (retainedVandermonde (d+1) (d+1) le_rfl x:ℂ) /
    ((tau n:ℂ)+b*((∑ i,x i^2:ℝ):ℂ))^(j+1)
  have I := Periods.affine_beta_integrable hd (d+1) le_rfl (j+1) hp (tau n:ℂ) b 0 hr
  have H := Periods.manuscript_beta_period hd (d+1) le_rfl (j+1) hp (tau n:ℂ) b 0 hr
  rw [Periods.independent_affine_integral d 0 f] at H
  have hf (v : constrainedPlane d) : f (fun i => (v:Ambient d) i+0/((d+1:ℕ):ℝ))=physicalBetaKernel d j h v := by
    simp only [f,zero_div,add_zero,←constrained_norm_sq]
    unfold retainedVandermonde physicalBetaKernel planeVandermonde
    simp only [b,c,n,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast]
    rfl
  have hi : Integrable (fun v : constrainedPlane d => f (fun i => (v:Ambient d) i+0/((d+1:ℕ):ℝ))) (independentMeasure d) := I
  simp_rw [hf] at hi H
  refine ⟨hi,?_⟩
  unfold physicalBetaPeriod
  rw [H,physical_shape,full_gaussian_from_period]
  simp only [zero_pow (by decide : 2≠0),zero_div,Complex.ofReal_zero,mul_zero,add_zero,Nat.cast_succ]
  rw [beta_branch_positive_scale hτ hb,scaled_right_power (by intro he;simp [he] at hh) hc]
  push_cast
  rw [show alpha n-((j:ℝ)+1)=alpha n-(j:ℝ)-1 by ring]
  dsimp [n,c]
  push_cast
  ring

end
end LinIsing.UISDC.Negative
