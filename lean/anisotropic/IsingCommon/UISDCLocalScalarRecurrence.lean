import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

/-! The scalar Stieltjes integral in the independent variable u=ξ².
The change of variables covers the integrable singular density u^(-1/2);
the value of that density at the single endpoint is irrelevant. -/
namespace LinIsing.UISDC.ScalarPeriod
noncomputable section
open Complex Set Filter Metric MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def J (a b : ℝ) (w : ℂ) : ℂ := ∫ u : ℝ in 0..b, (u^(a-1):ℝ)/(w+(u:ℂ))

theorem square_substitution (B : ℂ × ℂ → ℂ) (c z : ℂ) (m : ℕ) {b : ℝ} (hb : 0≤b) :
    (∫ t : ℝ in 0..b, 2*(t:ℂ)^m*B (z,(t:ℂ)^2)/(z+c*(t:ℂ)^2))=
    ∫ u : ℝ in 0..b^2, (u^(((m:ℝ)+1)/2-1):ℝ)*B (z,(u:ℂ))/(z+c*(u:ℂ)) := by
  let a := ((m:ℝ)+1)/2
  let g : ℝ → ℂ := fun u => (u^(a-1):ℝ)*B (z,(u:ℂ))/(z+c*(u:ℂ))
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*t) t := by simpa using! (hasDerivAt_id t).pow 2
  have he := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (f:=fun t : ℝ => t^2)
    (f':=fun t : ℝ => 2*t) (g:=g) (a:=(0:ℝ)) (b:=b) (by fun_prop) (fun t _ => hd t) (by
      intro t ht
      have ht0 : 0<t := by simpa only [min_eq_left hb] using ht.1
      positivity)
  have hr : (∫ u in 0..b^2,g u)=∫ t in 0..b,(2*t) • g (t^2) := by
    simpa only [zero_pow (by decide : 2≠0),Function.comp_apply] using he.symm
  rw [show (∫ u : ℝ in 0..b^2,(u^(((m:ℝ)+1)/2-1):ℝ)*B (z,(u:ℂ))/(z+c*(u:ℂ)))=∫ u in 0..b^2,g u from rfl,hr]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with t ht
  rw [uIoc_of_le hb] at ht
  have htp : 0<t := ht.1
  have hw : (t^2)^(a-1)*t=t^m := by
    rw [←Real.rpow_natCast t 2,←Real.rpow_mul htp.le]
    conv_lhs => arg 2;rw [←Real.rpow_one t]
    rw [←Real.rpow_add htp]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(a-1)+1=(m:ℝ) by dsimp [a];ring,Real.rpow_natCast]
  have hcast := congrArg Complex.ofReal hw
  push_cast at hcast
  dsimp only [g]
  rw [Complex.real_smul,ofReal_pow,ofReal_mul,ofReal_ofNat,←hcast]
  ring

theorem slit_add_real {w : ℂ} (hw : w∈slitPlane) {u : ℝ} (hu : 0≤u) : w+(u:ℂ)∈slitPlane := by
  rcases mem_slitPlane_iff.mp hw with h|h
  · exact mem_slitPlane_iff.mpr (Or.inl (by simpa using add_pos_of_pos_of_nonneg h hu))
  · exact mem_slitPlane_iff.mpr (Or.inr (by simpa using h))

theorem J_step {a b : ℝ} (ha : 0<a) (hb : 0≤b) {w : ℂ} (hw : w∈slitPlane) :
    J (a+1) b w=(b^a/a:ℝ)-w*J a b w := by
  have hiR : IntervalIntegrable (fun u : ℝ => u^(a-1)) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi : IntervalIntegrable (fun u : ℝ => ((u^(a-1):ℝ):ℂ)) volume 0 b := ⟨hiR.1.ofReal,hiR.2.ofReal⟩
  have hi' : IntervalIntegrable (fun u : ℝ => ((u^(a-1):ℝ):ℂ)/(w+(u:ℂ))) volume 0 b := by
    simp only [div_eq_mul_inv]
    apply hi.mul_continuousOn
    refine (continuous_const.add Complex.continuous_ofReal).continuousOn.inv₀ ?_
    intro u hu
    rw [uIcc_of_le hb] at hu
    exact slitPlane_ne_zero (slit_add_real hw hu.1)
  have e : J (a+1) b w=∫ u:ℝ in 0..b, (u^(a-1):ℝ)-w*(((u^(a-1):ℝ):ℂ)/(w+(u:ℂ))) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with u hu
    rw [uIoc_of_le hb] at hu
    have hu0 : 0<u := hu.1
    have he : u^((a+1)-1)=u^(a-1)*u := by
      rw [add_sub_cancel_right,←Real.rpow_add_one hu0.ne']
      congr 1
      ring
    have hn := slitPlane_ne_zero (slit_add_real hw hu0.le)
    change ((u^((a+1)-1):ℝ):ℂ)/(w+(u:ℂ))=_
    rw [he,ofReal_mul]
    field_simp
    ring
  have hwR : (∫ u:ℝ in 0..b, u^(a-1))=b^a/a := by
    rw [integral_rpow (Or.inl (by linarith)),sub_add_cancel,Real.zero_rpow ha.ne',sub_zero]
  rw [e,intervalIntegral.integral_sub hi (hi'.const_mul w),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal,hwR]
  rfl

theorem J_one {b : ℝ} (hb : 0≤b) {w : ℂ} (hw : w∈slitPlane) :
    J 1 b w=Complex.log (w+(b:ℂ))-Complex.log w := by
  let f : ℝ → ℂ := fun u => (w+(u:ℂ))⁻¹
  have hlog (u : ℝ) (hu : u∈uIcc 0 b) : HasDerivAt (fun v : ℝ => Complex.log (w+(v:ℂ))) (f u) u := by
    rw [uIcc_of_le hb] at hu
    have h := (Complex.hasDerivAt_log (slit_add_real hw hu.1)).comp (u:ℂ) ((hasDerivAt_id (u:ℂ)).const_add w)
    simpa only [Function.comp_apply,f,mul_one,smul_eq_mul] using h.comp_ofReal
  have hcont : ContinuousOn f (uIcc 0 b) := by
    apply (continuous_const.add Complex.continuous_ofReal).continuousOn.inv₀
    intro u hu
    rw [uIcc_of_le hb] at hu
    exact slitPlane_ne_zero (slit_add_real hw hu.1)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog hcont.intervalIntegrable
  simpa only [J,sub_self,Real.rpow_zero,Complex.ofReal_one,one_div,f,Complex.ofReal_zero,add_zero] using he

end
end LinIsing.UISDC.ScalarPeriod
