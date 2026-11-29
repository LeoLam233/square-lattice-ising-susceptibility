import IsingCommon.UISDCLocalMidpointArithmetic
import IsingCommon.UISDCLocalBetaReal

/-! Manuscript 2501–2510 uses the literal half of j even when j is odd.
The two Gamma quotients are compared factor by factor at arbitrary real
orders. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Real MeasureTheory
open IsingBulk.Anisotropic.NegativeDominance
open scoped Topology BigOperators

def realBetaMass (α J : ℝ) : ℝ := Gamma α*Gamma (J+1-α)/Gamma (J+1)

def realOrderRadialKernel (α J x : ℝ) : ℝ := x^(α-1)/(1+x)^(J+1)

theorem beta_int_shape_product (a : ℕ) {J : ℝ} (h : (a:ℝ)<J+1) :
    realBetaMass a J=Gamma a/risingProduct (J+1-a) a := by
  have hx : 0<J+1-a := sub_pos.mpr h
  have hΓ := gamma_ratio_eq_inv_risingProduct hx a
  rw [sub_add_cancel] at hΓ
  unfold realBetaMass
  rw [mul_div_assoc,hΓ,div_eq_mul_inv]

theorem true_half_order_beta_ratio (a : ℕ) {J : ℝ} (ha : 0<a) (hJ : 4*(a:ℝ)≤J) :
    realBetaMass a (J/2)/realBetaMass a J≤4^a := by
  have aPos : 0<(a:ℝ) := by exact_mod_cast ha
  have h₁ : 0<J/2+1-a := by linarith
  have h₂ : 0<J+1-a := by linarith
  let p₁ := risingProduct (J/2+1-a) a
  let p₂ := risingProduct (J+1-a) a
  have hpos (c : ℝ) (hc : 0<c) : 0<risingProduct c a := Finset.prod_pos (fun k _ => by positivity)
  have hp₁ : 0<p₁ := hpos _ h₁
  have hp₂ : 0<p₂ := hpos _ h₂
  have hΓ : Gamma (a:ℝ)≠0 := (Gamma_pos_of_pos aPos).ne'
  rw [beta_int_shape_product a (by linarith),beta_int_shape_product a (by linarith)]
  change (Gamma a/p₁)/(Gamma a/p₂)≤(4:ℝ)^a
  have hq : (Gamma a/p₁)/(Gamma a/p₂)=p₂/p₁ := by field_simp
  rw [hq,div_le_iff₀ hp₁]
  have he : (4:ℝ)^a*p₁=∏ k∈Finset.range a,4*(J/2+1-a+k) := by simp [p₁,risingProduct,Finset.prod_mul_distrib]
  rw [he]
  apply Finset.prod_le_prod₀
  · intro k _
    exact add_nonneg h₂.le (Nat.cast_nonneg _)
  · intro k _
    have hh := Nat.cast_nonneg (α:=ℝ) k
    linarith

theorem radial_jacobian_kernel (α J : ℝ) {x : ℝ} (hx : 0<x) :
    (1/(1+x)^2)*((x/(1+x))^(α-1)*(1-x/(1+x))^(J-α))=realOrderRadialKernel α J x := by
  have hp : 0<1+x := by positivity
  have hz : 1-x/(1+x)=1/(1+x) := by field_simp;ring
  rw [hz,Real.div_rpow hx.le hp.le,Real.div_rpow zero_le_one hp.le,Real.one_rpow]
  have e : (1+x)^(J+1)=(1+x)^2*(1+x)^(α-1)*(1+x)^(J-α) := by
    rw [←Real.rpow_two,←Real.rpow_add hp,←Real.rpow_add hp]
    congr 1
    ring
  unfold realOrderRadialKernel
  rw [e]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem real_order_radial_mass {α J : ℝ} (hα : 0<α) (hJ : α<J+1) :
    (∫ x in Ioi (0:ℝ),realOrderRadialKernel α J x)=realBetaMass α J := by
  let φ := fun x : ℝ => x/(1+x)
  let f := fun u : ℝ => u^(α-1)*(1-u)^(J-α)
  have hd (x : ℝ) (hx : x∈Ioi (0:ℝ)) : HasDerivWithinAt φ (1/(1+x)^2) (Ioi 0) x := by
    have hz : 0<1+x := by change 0<x at hx;positivity
    convert ((hasDerivAt_id x).div ((hasDerivAt_id x).const_add 1) hz.ne').hasDerivWithinAt using 1
    · rfl
    · simp
  have hj : InjOn φ (Ioi (0:ℝ)) := by
    intro x hx y hy he
    change x/(1+x)=y/(1+y) at he
    have hX : 0<x := hx
    have hY : 0<y := hy
    have ee := (div_eq_div_iff (show (1+x)≠0 by positivity) (show (1+y)≠0 by positivity)).mp he
    nlinarith
  have him : φ '' Ioi (0:ℝ)=Ioo 0 1 := by
    ext u
    constructor
    · rintro ⟨x,hx,rfl⟩
      have h : 0<x := hx
      exact ⟨div_pos h (by positivity), (div_lt_one (by positivity : 0<1+x)).mpr (by linarith)⟩
    · intro hu
      have hz := sub_pos.mpr hu.2
      refine ⟨u/(1-u),div_pos hu.1 hz,?_⟩
      dsimp only [φ]
      have hden : 1+u/(1-u)≠0 := (add_pos zero_lt_one (div_pos hu.1 hz)).ne'
      field_simp
      ring
  have hI := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hj f
  have he (x : ℝ) (hx : x∈Ioi (0:ℝ)) : |1/(1+x)^2| • f (φ x)=realOrderRadialKernel α J x := by
    have h : 0<x := hx
    rw [abs_of_nonneg (by positivity : 0≤1/(1+x)^2),smul_eq_mul]
    exact radial_jacobian_kernel α J h
  rw [him,setIntegral_congr_fun measurableSet_Ioi he] at hI
  rw [←hI]
  let b := J+1-α
  have hb : 0<b := sub_pos.mpr hJ
  have hΓ := Complex.Gamma_mul_Gamma_eq_betaIntegral (s:=(α:ℂ)) (t:=(b:ℂ)) hα hb
  have hsum : (α:ℂ)+(b:ℂ)=((J+1:ℝ):ℂ) := by dsimp [b];push_cast;ring
  rw [hsum,Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal] at hΓ
  have hReal : Complex.ofReal (∫ u in Ioo (0:ℝ) 1,f u)=Complex.betaIntegral α b := by
    calc Complex.ofReal (∫ u in Ioo (0:ℝ) 1,f u) = ∫ u in Ioo (0:ℝ) 1,(f u:ℂ) := (integral_ofReal (𝕜:=ℂ) (μ:=volume.restrict (Ioo (0:ℝ) 1)) (f:=f)).symm
         _=Complex.betaIntegral α b := by
             rw [Complex.betaIntegral,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_Ioc_eq_integral_Ioo]
             apply setIntegral_congr_fun measurableSet_Ioo
             intro u hu
             change (f u:ℂ)=(u:ℂ)^((α:ℂ)-1)*(1-(u:ℂ))^((b:ℂ)-1)
             have he₁ : (α:ℂ)-1=((α-1:ℝ):ℂ) := by push_cast;rfl
             have he₂ : (b:ℂ)-1=((J-α:ℝ):ℂ) := by dsimp [b];push_cast;ring
             rw [he₁,he₂,show (1:ℂ)-(u:ℂ)=((1-u:ℝ):ℂ) by push_cast;rfl,←Complex.ofReal_cpow hu.1.le,←Complex.ofReal_cpow (sub_nonneg.mpr hu.2.le)]
             exact Complex.ofReal_mul _ _
  rw [←hReal,←Complex.ofReal_mul,←Complex.ofReal_mul] at hΓ
  have hrr := Complex.ofReal_injective hΓ
  apply (eq_div_iff (Gamma_pos_of_pos (hα.trans hJ)).ne').mpr
  simpa only [mul_comm] using hrr.symm

end
end LinIsing.UISDC.Negative
