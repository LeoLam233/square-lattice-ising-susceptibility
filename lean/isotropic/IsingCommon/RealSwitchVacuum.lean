import IsingCommon.RealSwitchPairs

/-! The finite vacuum factor transforms by precisely the new
one-particle weight, including the square-root transfer normalization. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open External Finset
open scoped BigOperators

theorem vacuum_cancel {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (C t L b A B D : ℝ) :
    (a*A)^2 / (|(1-t^2)*r^2*B| * D) * (C*t*L*r/(b*a))^2 =
      (C^2*A^2/(b^2* |B| * D)) * (t^2*L^2/|1-t^2|) := by
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg r)]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,inv_pow]
  field_simp

theorem reciprocal_amplitude {t : ℝ} (ht : 0 < t) (L : ℝ) :
    (t⁻¹)^2*(L*t)^2 / |1-(t⁻¹)^2| = t^2*L^2 / |1-t^2| := by
  rw [show 1-(t⁻¹)^2 = -(1-t^2)/t^2 by field_simp;ring,
    abs_div,abs_neg,abs_of_pos (pow_pos ht _)]
  field_simp

namespace Fan
variable {m n : ℕ} [NeZero m] [NeZero n] {q : Phase} {x y : ℝ} (u : Fan m n)

def mixedRest (x y : ℝ) := ∏ i ∈ u.rest, Cauchy.rev (u.ra x y) (u.rp x y i)
def selfRest (x y : ℝ) := ∏ i ∈ u.rest, u.reduced x y (u.rp x y i)
def Rs (x y : ℝ) := corr (u.rp x y) (u.ra x y)
def Rt (x y : ℝ) := corr (u.rt x y) (u.ra x y)

theorem mixed_extract {p : Fin n → ℝ} (he : ∀ i,i ≠ u.z → p i = u.rp x y i) :
    Cauchy.crossRev p (u.ra x y) = Cauchy.rev (u.ra x y) (p u.z) * u.mixedRest x y := by
  change ∏ i,Cauchy.rev (u.ra x y) (p i) = _
  rw [u.extend]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [he _ (mem_erase.mp hi).1]

theorem self_extract {p : Fin n → ℝ} (he : ∀ i,i ≠ u.z → p i = u.rp x y i)
    (hv : ∀ t,Cauchy.rev p t = (1-t*p u.z)*u.reduced x y t) :
    Cauchy.crossRev p p = (1-p u.z^2)*u.reduced x y (p u.z)^2 * u.selfRest x y := by
  change ∏ i,Cauchy.rev p (p i) = _
  rw [u.extend,hv,←_root_.sq]
  have a : ∏ i ∈ u.rest,Cauchy.rev p (p i) =
      u.reduced x y (p u.z)*u.selfRest x y := by
    rw [reduced,selfRest,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [hv,he _ (mem_erase.mp hi).1,mul_comm (u.rp x y i)]
  rw [a];ring

theorem weighted_scale (p : Fin n → ℝ) (L : ℝ)
    (he : ∀ i,i ≠ u.z → p i = u.rp x y i)
    (hv : ∀ t,Cauchy.rev p t = (1-t*p u.z)*u.reduced x y t)
    (ha : 0 < Cauchy.rev (u.ra x y) (p u.z))
    (hr : 0 < u.reduced x y (p u.z)) :
    corr p (u.ra x y)^4 * u.baseWeight x y (p u.z) L ^ 2 =
     ((2*Real.sqrt (realB x y))^2 * u.mixedRest x y ^ 2 /
       ((n:ℝ)^2 * |u.selfRest x y| * Cauchy.crossRev (u.ra x y) (u.ra x y))) *
      ((p u.z)^2*L^2/|1-(p u.z)^2|) := by
  have hq : 0 ≤ Cauchy.crossRev (u.ra x y) (u.ra x y) := by rw [u.AA_prod];positivity
  rw [corr_fourth hq,u.mixed_extract he,u.self_extract he hv,baseWeight]
  exact vacuum_cancel ha hr _ _ _ _ _ _ _

theorem vacuum_switch (h : realPhase .high x y) :
    u.Rs x y = u.Rt x y * u.Wt x y u.z := by
  have a : 0 < Cauchy.rev (u.ra x y) (u.rp x y u.z) :=
    Finset.prod_pos (s:=univ) fun i _ => pole_positive h (u.θ u.z) (u.angleA_ne i)
  have b : 0 < Cauchy.rev (u.ra x y) (u.rt x y u.z) :=
    Finset.prod_pos (s:=univ) fun i _ => pole_small (u.rt_small h _) (u.ra_small h i) (u.ra_pos h.1 _ _)
  have e : u.Rs x y^4 * u.Ws x y u.z^2 = u.Rt x y^4 * u.Wt x y u.z^2 := by
    rw [u.Ws_eq h,u.Wt_eq h,Rs,Rt,
      u.weighted_scale _ _ (fun _ _ => rfl) (u.rev_signed _ _) a (u.reduced_pos h _),
      u.weighted_scale _ _ (fun _ => u.rt_rp x y) (u.rev_true _ _) b
        (u.reduced_small h (u.rt_small h _)),u.z_inv h,u.scale_switch h,
      reciprocal_amplitude (u.rp_pos h.1 _ _)]
  have s : 0 ≤ u.Rs x y := Real.sqrt_nonneg _
  have t : 0 ≤ u.Rt x y := Real.sqrt_nonneg _
  apply (pow_left_inj₀ s (mul_nonneg t (u.wt_positive h _).le) (show 4≠0 by decide)).mp
  calc
    _ = (u.Rs x y^4 * u.Ws x y u.z^2)*u.Wt x y u.z^2 := by
      rw [mul_assoc,←mul_pow,u.zero_product h,one_pow,mul_one]
    _ = _ := by rw [e];ring

end Fan
end
end LinIsing.UISDC.RealSpin.Curve
