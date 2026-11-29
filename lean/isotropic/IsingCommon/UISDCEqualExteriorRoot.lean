import IsingCommon.UISDCEqualProfiles
import Mathlib.Analysis.Complex.SqrtDeriv

/-! The outside exponential root uses the original square-root branch
s sqrt(1+s⁻²) for every |s|>1. -/
noncomputable section
namespace LinIsing.UISDC.EqualRatio
open Set Filter Metric Targets
open scoped Topology ComplexConjugate

def exteriorPolynomial (s w : ℂ) := w^2-2*s*w-1
def omegaValue (w : ℂ) := (w-w⁻¹)/2
def outsideRoot (s : ℂ) := s*(1+Complex.sqrt (1+(s⁻¹)^2))
def omegaRegion : Set ℂ := {w | 1<‖w‖ ∧ 1<‖omegaValue w‖}

theorem sqrt_argument {s : ℂ} (hs : 1<‖s‖) : 1+(s⁻¹)^2 ∈ Complex.slitPlane := by
  apply Or.inl
  have h := inv_lt_one_of_one_lt₀ hs
  have hn : ‖(s⁻¹)^2‖<1 := by rw [norm_pow,norm_inv];nlinarith only [h,inv_nonneg.mpr (norm_nonneg s)]
  have H := (abs_le.mp (Complex.abs_re_le_norm ((s⁻¹)^2))).1
  rw [Complex.add_re,Complex.one_re]
  linarith

theorem exteriorRoot_scale (s : ℂ) (hs : 1<‖s‖) : 1<‖outsideRoot s‖ := by
  let u := Complex.sqrt (1+(s⁻¹)^2)
  have hr : 0≤u.re := by rw [show u=(1+(s⁻¹)^2)^(2⁻¹:ℂ) from rfl,Complex.cpow_inv_two_re];positivity
  have h₁ : 1≤‖1+u‖ := by
    have := Complex.re_le_norm (1+u)
    simp only [Complex.add_re,Complex.one_re] at this
    linarith
  calc 1 < ‖s‖ := hs
       _ ≤ ‖s‖*‖1+u‖ := le_mul_of_one_le_right (norm_nonneg _) h₁
       _ = ‖outsideRoot s‖ := (norm_mul _ _).symm

theorem outside_polynomial {s : ℂ} (hs : s≠0) : exteriorPolynomial s (outsideRoot s)=0 := by
  let g := Complex.sqrt (1+(s⁻¹)^2)
  have hsq : g^2=1+(s⁻¹)^2 := Complex.cpow_nat_inv_pow _ two_ne_zero
  have hi : s^2*(s⁻¹)^2=1 := by field_simp
  change (s*(1+g))^2-2*s*(s*(1+g))-1=0
  linear_combination s^2*hsq + hi

theorem omegaValue_iff_polynomial {s w : ℂ} (hw : w≠0) :
    omegaValue w=s ↔ exteriorPolynomial s w=0 := by
  unfold omegaValue exteriorPolynomial
  field_simp
  constructor <;> intro h <;> linear_combination h

theorem unit_root_imaginary_segment {s w : ℂ} (hw : ‖w‖=1) (h : omegaValue w=s) :
    s.re=0 ∧ |s.im|≤1 := by
  subst s
  have hw' := Complex.inv_eq_conj hw
  simp only [omegaValue,hw',Complex.div_ofNat_re,Complex.sub_re,Complex.conj_re,
    sub_self,zero_div,Complex.div_ofNat_im,Complex.sub_im,Complex.conj_im,true_and]
  have h₁ := (Complex.abs_im_le_norm w).trans_eq hw
  simpa only [show (w.im- -w.im)/2=w.im by ring] using h₁

theorem two_roots {s w v : ℂ} (hw : exteriorPolynomial s w=0)
    (hv : exteriorPolynomial s v=0) : w=v ∨ w*v= -1 := by
  unfold exteriorPolynomial at hw hv
  have hf : (w-v)*(w*v+1)=0 := by linear_combination v*hw-w*hv
  rcases mul_eq_zero.mp hf with H|H
  · exact Or.inl (sub_eq_zero.mp H)
  · exact Or.inr (eq_neg_of_add_eq_zero_left H)

theorem exterior_root_unique {s w : ℂ} (hs : 1<‖s‖) (hw : 1<‖w‖)
    (hp : exteriorPolynomial s w=0) : w=outsideRoot s := by
  have hsn : s≠0 := norm_pos_iff.mp (zero_lt_one.trans hs)
  rcases two_roots hp (outside_polynomial hsn) with h|h
  · exact h
  · have he := congrArg (fun x : ℂ=>‖x‖) h
    simp only [norm_mul,norm_neg,norm_one] at he
    exact False.elim (hw.not_ge (he ▸ le_mul_of_one_le_right (norm_nonneg _) (exteriorRoot_scale s hs).le))

theorem outside_root_value {s : ℂ} (hs : 1<‖s‖) : omegaValue (outsideRoot s)=s :=
  (omegaValue_iff_polynomial (norm_pos_iff.mp (zero_lt_one.trans (exteriorRoot_scale s hs)))).mpr
    (outside_polynomial (norm_pos_iff.mp (zero_lt_one.trans hs)))

theorem outside_analytic : AnalyticOnNhd ℂ outsideRoot exterior := by
  intro s hs
  have H : s≠0 := norm_pos_iff.mp (zero_lt_one.trans hs)
  have harg : AnalyticAt ℂ (fun u : ℂ=>1+(u⁻¹)^2) s := analyticAt_const.add ((analyticAt_id.inv H).pow 2)
  exact analyticAt_id.mul (analyticAt_const.add (harg.cpow analyticAt_const (sqrt_argument hs)))


theorem outside_biholomorphism :
    BijOn outsideRoot exterior omegaRegion ∧ AnalyticOnNhd ℂ outsideRoot exterior ∧
    AnalyticOnNhd ℂ omegaValue omegaRegion ∧
    MapsTo omegaValue omegaRegion exterior ∧ LeftInvOn omegaValue outsideRoot exterior ∧
    RightInvOn omegaValue outsideRoot omegaRegion := by
  have hR : RightInvOn omegaValue outsideRoot omegaRegion := by
    intro w hw
    exact (exterior_root_unique hw.2 hw.1
      ((omegaValue_iff_polynomial (norm_pos_iff.mp (zero_lt_one.trans hw.1))).mp rfl)).symm
  have hL : LeftInvOn omegaValue outsideRoot exterior := fun _ hs=>outside_root_value hs
  have hm : MapsTo outsideRoot exterior omegaRegion := by
    intro s hs
    refine ⟨exteriorRoot_scale s hs,?_⟩
    rw [outside_root_value hs]
    exact hs
  have hmi : MapsTo omegaValue omegaRegion exterior := fun _ hw=>hw.2
  refine ⟨⟨hm,hL.injOn,fun w hw=>⟨_,hmi hw,hR hw⟩⟩,outside_analytic,?_,hmi,hL,hR⟩
  intro w hw
  exact (analyticAt_id.sub (analyticAt_id.inv (norm_pos_iff.mp (zero_lt_one.trans hw.1)))).div_const

end LinIsing.UISDC.EqualRatio
