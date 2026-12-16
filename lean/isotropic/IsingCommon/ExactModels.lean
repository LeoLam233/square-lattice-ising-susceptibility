import IsingCommon.ExactMass

/-! Exact analytic branch normalization in the displacement η=E−x.
The only logarithmic correction here is an ordinary polynomial. -/
namespace LinIsing.ISO.Sharp
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000

def shapeFn (n : ℕ) : ℂ → ℂ :=
  if Odd n then complexLogMonomial (criticalOrder n) 1
  else complexHalfPrimitive (criticalOrder n) 1

def axisUnit (n : ℕ) (r : ℝ) : ℂ :=
  if Odd n then I * ((criticalOrder n).factorial:ℂ) / ((r^mu n:ℝ):ℂ)
  else -I * (Real.sqrt π:ℂ) * (Real.Gamma (mu n):ℂ) / ((r^mu n:ℝ):ℂ)

def axisRegular (n : ℕ) (r : ℝ) (z : ℂ) :=
  if Odd n then I / ((r^mu n:ℝ):ℂ) * (Real.log r⁻¹:ℂ) * z^criticalOrder n else 0

theorem regular_analytic (n : ℕ) (r : ℝ) : AnalyticAt ℂ (axisRegular n r) 0 := by
  unfold axisRegular
  by_cases h : Odd n
  · simp only [h,ite_true]
    exact analyticAt_const.mul (analyticAt_id.pow _)
  · simp only [h,ite_false]
    exact analyticAt_const

theorem shape_analytic (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (shapeFn n) z := by
  unfold shapeFn
  split
  · exact complexLogMonomial_analyticAt _ _ hz
  · exact complexHalfPrimitive_analyticAt _ _ hz

theorem odd_model (hm : 0<m) (ho : Odd (m+1)) {r : ℝ} (hr : 0<r)
    {z : ℂ} (hz : z≠0) :
    (I/(r:ℂ)) * collisionSingularity m (z*(r⁻¹:ℝ)) =
      axisRegular (m+1) r z + axisUnit (m+1) r * shapeFn (m+1) z := by
  have hn : 2≤m+1 := by omega
  have he := odd_mu hn ho
  have hk := k_odd hn
  rw [collisionSingularity_integer ((shape hm).trans he),integerCollisionSingularity,
    pow_succ,hk.neg_one_pow,Complex.log_mul_ofReal _ (inv_pos.mpr hr) z hz,mul_pow,
    axisRegular,axisUnit,shapeFn,ite_eq_left ho,ite_eq_left ho,ite_eq_left ho,complexLogMonomial,
    he,Real.rpow_add_one hr.ne',Real.rpow_natCast,ofReal_mul,ofReal_pow,ofReal_inv,inv_pow]
  have hf : ((criticalOrder (m+1)).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hr' := ofReal_ne_zero.mpr hr.ne'
  field_simp

theorem half_model (hm : 0<m) (he : Even (m+1)) {r : ℝ} (hr : 0<r)
    {z : ℂ} (hz : z≠0) :
    (I/(r:ℂ)) * collisionSingularity m (z*(r⁻¹:ℝ)) =
      axisRegular (m+1) r z + axisUnit (m+1) r * shapeFn (m+1) z := by
  have hn : 2≤m+1 := by omega
  have hu := even_mu hn he
  have hk := k_odd hn
  have ho := Nat.not_odd_iff_even.mpr he
  let k := criticalOrder (m+1)
  have e : (((r⁻¹:ℝ):ℂ)^((k:ℂ)-1/2)) =
      (r:ℂ)/((r^mu (m+1):ℝ):ℂ) := by
    have e1 : (k:ℂ)-1/2 = ((mu (m+1)-1:ℝ):ℂ) := by rw [hu];push_cast;unfold k;ring
    rw [e1,←ofReal_cpow (inv_pos.mpr hr).le,Real.inv_rpow hr.le,Real.rpow_sub_one hr.ne',
      inv_div,ofReal_div]
  have g : (Real.Gamma (mu (m+1)):ℂ)≠0 := ofReal_ne_zero.mpr
    (Real.Gamma_pos_of_pos (by rw [hu];positivity)).ne'
  have hp : (Real.sqrt π:ℂ)^2=(π:ℂ) := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  rw [collisionSingularity_half ((shape hm).trans hu),halfCollisionSingularity,
    stieltjes_half_integer_sine,hk.neg_one_pow,cpow_mul_positive_real hz (inv_pos.mpr hr),e,
    axisRegular,axisUnit,shapeFn,ite_eq_right ho,ite_eq_right ho,ite_eq_right ho,
    complexHalfPrimitive,halfPowerCoefficient,←hu,ofReal_div,ofReal_neg,ofReal_one,zero_add,←hp]
  have hr' := ofReal_ne_zero.mpr hr.ne'
  field_simp

theorem physical_model (hm : 0<m) {r : ℝ} (hr : 0<r) {t : ℝ} (ht : 0<t) (b : ℂ) :
    b / (-I*(r:ℂ)) * collisionSingularity m ((t:ℂ)/(-I*(r:ℂ))) =
    b * axisRegular (m+1) r (I*(t:ℂ)) + b * axisUnit (m+1) r * shapeFn (m+1) (I*(t:ℂ)) := by
  have hz : I*(t:ℂ)≠0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ht.ne')
  have he := (Nat.even_or_odd (m+1)).elim
    (fun h => half_model hm h hr hz) (fun h => odd_model hm h hr hz)
  have h (a : ℂ) : a/(-I*(r:ℂ)) = a*(I/(r:ℂ)) := by
    rw [div_eq_mul_inv,mul_inv_rev,inv_neg,inv_I,neg_neg,div_eq_mul_inv,mul_comm I]
  rw [h,h,show (t:ℂ)*(I/(r:ℂ))=I*(t:ℂ)*(r⁻¹:ℝ) by rw [ofReal_inv];ring,
    mul_assoc,he,mul_add,mul_assoc]

end
end LinIsing.ISO.Sharp
