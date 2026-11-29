import IsingCommon.UISDCLocalHalfOrderBeta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Actual tail integral, with both the exact half real order and
the u=x/2 substitution required in manuscript 2500–2512. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology BigOperators

theorem real_beta_mass_pos {α J : ℝ} (hα : 0<α) (hJ : α<J+1) : 0<realBetaMass α J :=
  div_pos (mul_pos (Gamma_pos_of_pos hα) (Gamma_pos_of_pos (sub_pos.mpr hJ))) (Gamma_pos_of_pos (hα.trans hJ))

theorem real_order_radial_integrable {α J : ℝ} (hα : 0<α) (hJ : α<J+1) :
    IntegrableOn (realOrderRadialKernel α J) (Ioi (0:ℝ)) :=
  Integrable.of_integral_ne_zero ((real_order_radial_mass hα hJ).trans_ne (real_beta_mass_pos hα hJ).ne')

theorem real_order_tail_point {α J δ x : ℝ} (hJ : 0≤J) (hδ : 0≤δ) (hx : δ≤x) :
    realOrderRadialKernel α J x≤(1+δ)^(-(J/2))*realOrderRadialKernel α (J/2) x := by
  have h1 : 0<1+x := by linarith
  have hδ1 : 0<1+δ := by linarith
  have hj : J+1=J/2+(J/2+1) := by ring
  have he := Real.rpow_le_rpow hδ1.le (add_le_add (le_refl 1) hx) (show 0≤J/2 by positivity)
  have hi := (inv_le_inv₀ (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos hδ1 _)).mpr he
  have hv : 0≤realOrderRadialKernel α (J/2) x := div_nonneg (Real.rpow_nonneg (hδ.trans hx) _) (Real.rpow_nonneg h1.le _)
  rw [realOrderRadialKernel,hj,Real.rpow_add h1,Real.rpow_neg hδ1.le]
  calc _=((1+x)^(J/2))⁻¹*realOrderRadialKernel α (J/2) x := by
          unfold realOrderRadialKernel
          simp only [div_eq_mul_inv,mul_inv_rev]
          ring
       _≤_ := mul_le_mul_of_nonneg_right hi hv

theorem scaled_beta_tail_mass {a : ℕ} (ha : 0<a) {J δ : ℝ} (hJ : 4*(a:ℝ)≤J) (hδ : 0≤δ) :
    (∫ x in Ioi (2*δ),x^((a:ℝ)-1)/(1+x/2)^(J+1))/realBetaMass a J≤
    (8:ℝ)^a*(1+δ)^(-(J/2)) := by
  have ha' : 0<(a:ℝ) := by exact_mod_cast ha
  have hjh : (a:ℝ)<J/2+1 := by linarith
  have hj : (a:ℝ)<J+1 := by linarith
  have hmass := real_beta_mass_pos ha' hj
  let f := realOrderRadialKernel a J
  let g := realOrderRadialKernel a (J/2)
  let b := (1+δ)^(-(J/2))
  have hb : 0≤b := Real.rpow_nonneg (by linarith) _
  have sub : Ioi δ⊆Ioi (0:ℝ) := fun _ hx=>hδ.trans_lt hx
  have hif := (real_order_radial_integrable ha' hj).mono_set sub
  have hig := (real_order_radial_integrable ha' hjh).mono_set sub
  have htail : (∫ x in Ioi δ,f x)≤b*realBetaMass a (J/2) := by
    have hc := integral_mono_ae hif (hig.const_mul b) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact real_order_tail_point (α:=(a:ℝ)) (by linarith : 0≤J) hδ hx.le)
    rw [integral_const_mul] at hc
    apply hc.trans
    rw [←real_order_radial_mass ha' hjh]
    apply mul_le_mul_of_nonneg_left _ hb
    apply setIntegral_mono_set (real_order_radial_integrable ha' hjh)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact div_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg (show 0≤1+x by linarith only [show 0<x from hx]) _)
    · exact Eventually.of_forall (fun _ hx => sub hx)
  have he (x : ℝ) (hx : x∈Ioi (2*δ)) : x^((a:ℝ)-1)/(1+x/2)^(J+1)=
      2^((a:ℝ)-1)*f ((1/2)*x) := by
    have hx' : 0<x := lt_of_le_of_lt (by positivity : 0≤2*δ) hx
    dsimp only [f,realOrderRadialKernel]
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤1/2) hx'.le,show (1/2:ℝ)*x=x/2 by ring]
    have hfac : (2:ℝ)^((a:ℝ)-1)*(1/2:ℝ)^((a:ℝ)-1)=1 := by rw [←Real.mul_rpow (by norm_num) (by norm_num),show (2:ℝ)*(1/2)=1 by norm_num,Real.one_rpow]
    calc _=(1:ℝ)*x^((a:ℝ)-1)/(1+x/2)^(J+1) := by rw [one_mul]
         _=_ := by nth_rw 1 [←hfac];ring
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,integral_comp_mul_left_Ioi f (2*δ) (by norm_num : 0<(1/2:ℝ))]
  simp only [smul_eq_mul,one_div,inv_inv,show (2:ℝ)⁻¹*(2*δ)=δ by ring]
  have hfac : (2:ℝ)^((a:ℝ)-1)*2=2^a := by
    calc (2:ℝ)^((a:ℝ)-1)*2=(2:ℝ)^((a:ℝ)-1)*(2:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
         _=_ := by rw [←Real.rpow_add (by norm_num : 0<(2:ℝ)),sub_add_cancel,Real.rpow_natCast]
  rw [←mul_assoc,hfac]
  have hc := mul_le_mul_of_nonneg_left htail (show 0≤(2:ℝ)^a by positivity)
  have hh := true_half_order_beta_ratio a ha hJ
  change _≤(8:ℝ)^a*b
  apply (div_le_div_of_nonneg_right hc hmass.le).trans
  calc (2:ℝ)^a*(b*realBetaMass a (J/2))/realBetaMass a J=(2:ℝ)^a*b*(realBetaMass a (J/2)/realBetaMass a J) := by ring
       _≤(2:ℝ)^a*b*4^a := mul_le_mul_of_nonneg_left hh (by positivity)
       _=_ := by rw [show (8:ℝ)=2*4 by norm_num,mul_pow];ring

end
end LinIsing.UISDC.Negative
