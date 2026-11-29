import IsingCommon.UISDCLocalBetaSlit
import IsingCommon.UISDCLocalPeriodRadial
import IsingCommon.UISDCLocalPeriodScalar

/-! Appendix A.2, lines 2983–2990. Radial density in the manuscript
variable u=Q, derived from the Gaussian period in the same angular
measure, followed by ordinary beta and complex mass-ratio continuation. -/
namespace LinIsing.UISDC.Periods
noncomputable section
open MeasureTheory Set
open BoundaryJets.Appendix BoundaryJets.Appendix.CommonHalfPlaneBeta
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Beta
open scoped BigOperators

/-- Changing from radius to squared radius gives the factor (1/2)
and exponent α−1 for every angular shape, including retained blocks 0,1. -/
theorem squared_radius (m : ℕ) (f : ℝ → ℂ) :
    (∫ u in Ioi (0:ℝ), ((u^(((m:ℝ)+1)/2-1):ℝ):ℂ)*f u) =
      2 * ∫ r in Ioi (0:ℝ), (r:ℂ)^m * f (r^2) := by
  let G := fun u : ℝ => ((u^(((m:ℝ)+1)/2-1):ℝ):ℂ)*f u
  have h := integral_comp_rpow_Ioi_of_pos (g:=G) (show 0<(2:ℝ) by norm_num)
  have he (r : ℝ) (hr : r∈Ioi (0:ℝ)) : ((2:ℝ)*r^((2:ℝ)-1)) • G (r^(2:ℝ)) =
      2*((r:ℂ)^m*f (r^2)) := by
    have hp : r*(r^2)^(((m:ℝ)+1)/2-1) = r^m := by
      rw [←Real.rpow_two, ←Real.rpow_mul hr.le]
      nth_rw 1 [←Real.rpow_one r]
      rw [←Real.rpow_add hr]
      norm_num [show (1:ℝ)+2*(((m:ℝ)+1)/2-1)=(m:ℝ) by ring]
    dsimp only [G]
    rw [show (2:ℝ)-1=1 by norm_num, Real.rpow_one, Real.rpow_two, Complex.real_smul]
    have hc := congrArg Complex.ofReal hp
    push_cast at hc ⊢
    linear_combination 2*f (r^2)*hc
  rw [←h,setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul]

theorem affine_radial_density {d : ℕ} (hd : 0<d) (l : ℕ) (hl : l≤d+1) (f : ℝ → ℂ) :
    (∫ v : constrainedPlane d, (partialPlaneVandermonde d l hl v:ℂ)*f (‖v‖^2)
      ∂independentMeasure d) =
    (partialGaussianConstant d l:ℂ)/(Real.Gamma (partialRadialShape d l):ℂ) *
      ∫ u in Ioi (0:ℝ), ((u^(partialRadialShape d l-1):ℝ):ℂ)*f u := by
  rw [partial_vandermonde_radial_integral hd l hl f]
  have hh := squared_radius (partialRadialPower d l) f
  change (∫ u in Ioi (0:ℝ), ((u^(partialRadialShape d l-1):ℝ):ℂ)*f u) = _ at hh
  rw [hh]
  ring

/-- The translated plane has Q(v+s/N)=Q(v)+s²/N and unchanged
retained Vandermonde. This statement is used in the actual beta integral. -/
theorem translated_kernel {d l : ℕ} (hl : l≤d+1) (p : ℕ) (a b : ℂ) (s : ℝ)
    (v : constrainedPlane d) :
    (retainedVandermonde (d+1) l hl (fun i => (v:Ambient d) i+s/(d+1:ℕ)):ℂ) /
      (a+b*((∑ i, ((v:Ambient d) i+s/(d+1:ℕ))^2:ℝ):ℂ))^p =
    (partialPlaneVandermonde d l hl v:ℂ) *
      (1/(a+b*(s^2/(d+1:ℕ):ℝ)+b*(‖v‖^2:ℝ))^p) := by
  have hn : (((d+1:ℕ):ℝ):ℂ) ≠ 0 := by exact_mod_cast (show d+1≠0 by omega)
  rw [constrained_shift_norm_sq]
  unfold partialPlaneVandermonde retainedVandermonde
  rw [vandermondeSquared_add, mul_one_div]
  congr 2
  push_cast
  field_simp
  ring

/-- The general beta period at fixed total momentum. The common open
half-plane gives a single slit-plane ratio A/B, while only the integer
power B^(−p) is separately factored out of the actual denominator. -/
theorem affine_beta_period {d : ℕ} (hd : 0<d) (l : ℕ) (hl : l≤d+1) (p : ℕ)
    (hp : ((d:ℝ)+(l:ℝ)*((l:ℝ)-1))/2 < (p:ℝ)) (a b : ℂ) (s : ℝ)
    (hplane : InCommonOpenHalfPlane (a+b*(s^2/(d+1:ℕ):ℝ)) b) :
    (∫ v : constrainedPlane d,
      (retainedVandermonde (d+1) l hl (fun i => (v:Ambient d) i+s/(d+1:ℕ)):ℂ) /
        (a+b*((∑ i, ((v:Ambient d) i+s/(d+1:ℕ))^2:ℝ):ℂ))^p ∂independentMeasure d) =
      ((Real.pi^((d:ℝ)/2)*(l.factorial:ℝ)*partialMehtaProduct l/Real.sqrt ((d+1:ℕ):ℝ):ℝ):ℂ) *
      (Real.Gamma ((p:ℝ)-((d:ℝ)+(l:ℝ)*((l:ℝ)-1))/2):ℂ)/(Real.Gamma p:ℂ) *
      betaBranchPower (((d:ℝ)+(l:ℝ)*((l:ℝ)-1))/2) p (a+b*(s^2/(d+1:ℕ):ℝ)) b := by
  let A := a+b*(s^2/(d+1:ℕ):ℝ)
  let α := partialRadialShape d l
  have hα : 0<α := partialRadialShape_pos d l
  have hαp : α<(p:ℝ) := (partialRadialShape_eq hd l).trans_lt hp
  obtain ⟨hb,hz⟩ := common_half_plane_ratio_slit hplane
  change A/b∈Complex.slitPlane at hz
  have hpoint (u : ℝ) : ((u^(α-1):ℝ):ℂ) * (1/(A+b*(u:ℂ))^p) =
      b⁻¹^p*radialKernel α p (A/b) u := by
    have hden : A+b*(u:ℂ)=b*((A/b)+(u:ℂ)) := by field_simp
    rw [hden, mul_pow]
    simp only [radialKernel, inv_pow, div_eq_mul_inv, mul_inv]
    ring
  simp_rw [translated_kernel hl p a b s]
  change (∫ v : constrainedPlane d, (partialPlaneVandermonde d l hl v:ℂ) * (1/(A+b*(‖v‖^2:ℝ))^p)
      ∂independentMeasure d) = _
  rw [affine_radial_density hd l hl (fun u : ℝ => 1/(A+b*(u:ℂ))^p)]
  change (partialGaussianConstant d l:ℂ)/(Real.Gamma α:ℂ) *
    (∫ u in Ioi (0:ℝ), ((u^(α-1):ℝ):ℂ)*(1/(A+b*(u:ℂ))^p)) = _
  simp_rw [hpoint]
  rw [integral_const_mul]
  have hbeta := slitIntegral_formula hα p hαp hz
  unfold slitIntegral at hbeta
  rw [hbeta, ←partialRadialShape_eq hd l]
  have hΓ : (Real.Gamma α:ℂ)≠0 := by exact_mod_cast (Real.Gamma_pos_of_pos hα).ne'
  have hG : partialGaussianConstant d l = Real.pi^((d:ℝ)/2)*(l.factorial:ℝ)*
      partialMehtaProduct l/Real.sqrt ((d+1:ℕ):ℝ) := by
    unfold partialGaussianConstant
    rw [sqrt_power_as_rpow Real.pi_pos.le d]
    ring
  rw [←hG]
  change _ = (partialGaussianConstant d l:ℂ)*(Real.Gamma ((p:ℝ)-α):ℂ)/(Real.Gamma p:ℂ)*betaBranchPower α p A b
  unfold betaConstant betaBranchPower
  push_cast
  field_simp

/-- Explicit compatible arguments on the common half-plane. Adapted from the
local checkpoint declaration of the same name; see source provenance. -/
theorem betaBranchPower_compatible_logs (α : ℝ) (p : ℕ) {A B : ℂ}
    (hplane : InCommonOpenHalfPlane A B) :
    ∃ LA LB : ℂ, Complex.exp LA = A ∧ Complex.exp LB = B ∧
      -Real.pi < (LA - LB).im ∧ (LA - LB).im < Real.pi ∧
      betaBranchPower α p A B =
        Complex.exp (-(α : ℂ) * LB + ((α : ℂ) - p) * LA) := by
  obtain ⟨hB, hz⟩ := common_half_plane_ratio_slit hplane
  have hz0 := Complex.slitPlane_ne_zero hz
  refine ⟨Complex.log B + Complex.log (A / B), Complex.log B, ?_,
    Complex.exp_log hB, ?_, ?_, ?_⟩
  · rw [Complex.exp_add, Complex.exp_log hB, Complex.exp_log hz0]
    field_simp
  · simpa only [add_sub_cancel_left, Complex.log_im] using Complex.neg_pi_lt_arg (A / B)
  · have hh : (A / B).arg < Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hz)
    simpa only [add_sub_cancel_left, Complex.log_im] using hh
  · have hp : B⁻¹ ^ p = Complex.exp (-((p : ℂ) * Complex.log B)) := by
      rw [Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_log hB, inv_pow]
    unfold betaBranchPower
    rw [hp, Complex.cpow_def_of_ne_zero hz0, ← Complex.exp_add]
    congr 1
    ring

/-- The positive magnitude of the Gaussian constant and compatible branch
also certify absolute integrability of the stated complex affine integral. -/
theorem affine_beta_integrable {d : ℕ} (hd : 0<d) (l : ℕ) (hl : l≤d+1) (p : ℕ)
    (hp : ((d:ℝ)+(l:ℝ)*((l:ℝ)-1))/2 < (p:ℝ)) (a b : ℂ) (s : ℝ)
    (hplane : InCommonOpenHalfPlane (a+b*(s^2/(d+1:ℕ):ℝ)) b) :
    Integrable (fun v : constrainedPlane d =>
      (retainedVandermonde (d+1) l hl (fun i => (v:Ambient d) i+s/(d+1:ℕ)):ℂ) /
        (a+b*((∑ i, ((v:Ambient d) i+s/(d+1:ℕ))^2:ℝ):ℂ))^p) (independentMeasure d) := by
  apply Integrable.of_integral_ne_zero
  rw [affine_beta_period hd l hl p hp a b s hplane]
  have hα := partialRadialShape_pos d l
  rw [partialRadialShape_eq hd l] at hα
  have hprod : 0<partialMehtaProduct l := by
    unfold partialMehtaProduct
    exact Finset.prod_pos fun i _ => div_pos (by exact_mod_cast i.val.factorial_pos) (by positivity)
  have hG : 0<Real.pi^((d:ℝ)/2)*(l.factorial:ℝ)*partialMehtaProduct l/Real.sqrt ((d+1:ℕ):ℝ) := by positivity
  obtain ⟨LA,LB,_,_,_,_,he⟩ := betaBranchPower_compatible_logs
    (((d:ℝ)+(l:ℝ)*((l:ℝ)-1))/2) p hplane
  rw [he]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (by exact_mod_cast hG.ne')
    (by exact_mod_cast (Real.Gamma_pos_of_pos (sub_pos.mpr hp)).ne'))
    (by exact_mod_cast (Real.Gamma_pos_of_pos (hα.trans hp)).ne')) (Complex.exp_ne_zero _)

end
end LinIsing.UISDC.Periods
