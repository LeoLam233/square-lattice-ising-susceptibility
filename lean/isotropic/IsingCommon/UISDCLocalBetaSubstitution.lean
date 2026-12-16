import IsingCommon.UISDCLocalHessianCost
import IsingCommon.UISDCLocalFourthRadialLaw
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Literal positive half-line changes of variables for the radial image of
the constrained physical beta measure in 2468–2472. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter MeasureTheory

theorem real_radial_power_integral (d e : ℕ) (g : ℝ→ℝ) :
    (∫ r : Ioi (0:ℝ),r.val^e*g (r.val^2) ∂Measure.volumeIoiPow (d-1))=
      ∫ r in Ioi (0:ℝ),r^(d-1+e)*g (r^2) := by
  rw [Measure.volumeIoiPow,integral_withDensity_eq_integral_toReal_smul
    (measurable_subtype_coe.pow_const _).ennreal_ofReal (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  let f := fun r : ℝ => r^(d-1+e)*g (r^2)
  have h (r : Ioi (0:ℝ)) : (ENNReal.ofReal (r.val^(d-1))).toReal • (r.val^e*g (r.val^2))=f r.val := by
    simp [f,ENNReal.toReal_ofReal (pow_nonneg r.property.le _),pow_add,mul_assoc]
  simp_rw [h]
  exact integral_subtype_comap measurableSet_Ioi f

theorem squared_scaled_integral (e : ℕ) {s k : ℝ} (he : (e:ℝ)=2*s-1) (hk : 0<k) (g : ℝ→ℝ) :
    (∫ r in Ioi (0:ℝ),r^e*g (k*r^2))=1/(2*k^s)*(∫ x in Ioi (0:ℝ),x^(s-1)*g x) := by
  let f := fun x : ℝ => x^(s-1)*g x
  have hpow {r : ℝ} (hr : 0<r) : r*(r^2)^(s-1)=r^e := calc
    _ = r^(1+2*(s-1)) := by rw [Real.rpow_add hr,Real.rpow_one,Real.rpow_mul hr.le,Real.rpow_two]
    _ = _ := by rw [show 1+2*(s-1)=(e:ℝ) by linarith only [he],Real.rpow_natCast]
  have hSq := integral_comp_rpow_Ioi_of_pos (g:=fun y => f (k*y)) (by norm_num : (0:ℝ)<2)
  norm_num [smul_eq_mul] at hSq
  have hId : (2*k^(s-1))*(∫ r in Ioi (0:ℝ),r^e*g (k*r^2))=
      k⁻¹*(∫ x in Ioi (0:ℝ),f x) := calc
    _ = ∫ r in Ioi (0:ℝ),(2*r)*f (k*r^2) := by
      rw [←integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only [f]
      rw [Real.mul_rpow hk.le (sq_nonneg r),←hpow hr]
      ring
    _ = ∫ y in Ioi (0:ℝ),f (k*y) := hSq
    _ = _ := by simpa using integral_comp_mul_left_Ioi f 0 hk
  have heq : k^s=k*k^(s-1) := by
    calc k^s=k^(1+(s-1)) := by congr 1;ring
         _ = _ := by rw [Real.rpow_add hk,Real.rpow_one]
  change _=1/(2*k^s)*(∫ x in Ioi (0:ℝ),f x)
  apply mul_left_cancel₀ (show 2*k^(s-1)≠0 by positivity)
  rw [hId,heq]
  have hk' : k^(s-1)≠0 := (Real.rpow_pos_of_pos hk _).ne'
  field_simp

def betaRadialScale (n : ℕ) (a : ℝ) : ℝ := a/(2*(n:ℝ)*tau n)
def betaRadialDensity (n j : ℕ) (x : ℝ) : ℝ := x^(alpha n-1)/(1+x)^(j+1)
def betaRealKernel (d j : ℕ) (a : ℝ) (v : IsingBulk.AnisoF002.NegativeHT.Angular.constrainedPlane d) : ℝ :=
  IsingBulk.AnisoF002.NegativeHT.Angular.planeVandermonde v/(tau (d+1)+a/(2*((d+1:ℕ):ℝ))*‖v‖^2)^(j+1)

theorem beta_scale_pos {n : ℕ} (hn : 0<n) {a : ℝ} (ha : 0<a) : 0<betaRadialScale n a := by
  have hτ := IsingBulk.Anisotropic.NegativeDominance.tau_pos n hn
  unfold betaRadialScale
  positivity

theorem beta_power_shape {d : ℕ} (hd : 0<d) :
    ((d-1+2*(d+1).choose 2:ℕ):ℝ)=2*alpha (d+1)-1 := by
  have hdeg := IsingBulk.AnisoF002.RegularTail.vandermonde_degree (d+1)
  simp only [Nat.cast_add,Nat.cast_sub (by omega : 1≤d),Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at *
  unfold alpha
  push_cast
  nlinarith

end
end LinIsing.UISDC.Negative
