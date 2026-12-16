import IsingCommon.ExactUniform

/-! Appendix B. Exact endpoint exclusion at every order, and the
possible values of the three- and five-particle angular cosines. -/
namespace LinIsing.ISO.Sharp.Five
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false


theorem exp_cos_ext (t : ℝ) (a : ℝ) (ha : a^2=1) (h : Real.cos t=a) :
    Complex.exp ((t:ℂ)*I)=(a:ℂ) := by
  have hs : Real.sin t=0 := by
    apply sq_eq_zero_iff.mp
    have he := Real.sin_sq_add_cos_sq t
    rw [h,ha] at he
    linarith
  apply Complex.ext
  · rw [exp_ofReal_mul_I_re,ofReal_re,h]
  · rw [exp_ofReal_mul_I_im,ofReal_im,hs]

theorem grid_cos (n : ℕ) (q : ℝ) :
    onGrid .minus n q ↔ Real.cos ((n:ℝ)*q)= -1 := by
  rw [onGrid_exp_iff,←mul_assoc,←ofReal_natCast,←ofReal_mul]
  constructor
  · intro h
    simpa only [exp_ofReal_mul_I_re,signValue,neg_re,one_re] using congrArg Complex.re h
  · intro h
    simpa only [ofReal_neg,ofReal_one,signValue] using exp_cos_ext _ _ (by norm_num) h

theorem no_endpoint_any (n : ℕ) (q : ℝ) (h : onGrid .minus n q) :
    1/2≠1+Real.cos q := by
  intro hq
  have hc : Real.cos q= -1/2 := by linarith
  have h3 : Real.cos (3*q)=1 := by rw [Real.cos_three_mul,hc];norm_num
  have he : Complex.exp ((q:ℂ)*I)^3=1 := by
    rw [←Complex.exp_nat_mul,←mul_assoc]
    have := exp_cos_ext _ _ (by norm_num) h3
    push_cast at this ⊢
    exact this
  change Complex.exp ((q:ℂ)*I)^n= -1 at h
  have e := congrArg (fun z : ℂ=>z^3) h
  rw [←pow_mul,Nat.mul_comm,pow_mul,he,one_pow] at e
  norm_num at e

theorem endpoints : NoEndpoint .high .minus (1/2) := fun n _=>no_endpoint_any n

theorem cos3 (h : onGrid .minus 3 q) : Real.cos q= -1 ∨ Real.cos q=1/2 := by
  have hc := (grid_cos 3 q).mp h
  norm_num only [Nat.cast_ofNat,Real.cos_three_mul] at hc
  have e : (Real.cos q+1)*(2*Real.cos q-1)^2=0 := by linarith
  rcases mul_eq_zero.mp e with he|he
  · left; linarith
  · right;linarith [sq_eq_zero_iff.mp he]

theorem no_three (q : ℝ) : ¬isCollision .minus (1/2) 3 q := by
  intro h
  obtain ⟨_,_,he⟩ := interior_phase (by norm_num : 0<(1/2:ℝ)) (by norm_num) h.1
  rcases cos3 h.2.1 with hq|hq <;> rcases cos3 h.2.2 with hr|hr <;> linarith

theorem cos_five (q : ℝ) :
    Real.cos (5*q)+1=(Real.cos q+1)*(4*Real.cos q^2-2*Real.cos q-1)^2 := by
  have e := Real.cos_add_cos (5*q) q
  rw [show (5*q+q)/2=3*q by ring,show (5*q-q)/2=2*q by ring,Real.cos_three_mul,Real.cos_two_mul] at e
  linarith

def a := π/5
def b := 3*π/5

theorem cos_a : Real.cos a=(1+Real.sqrt 5)/4 := Real.cos_pi_div_five

theorem cos_b : Real.cos b=(1-Real.sqrt 5)/4 := by
  rw [show b=3*a by unfold b a;ring,Real.cos_three_mul,cos_a]
  have hs : Real.sqrt 5 ^ 2=5 := Real.sq_sqrt (by norm_num)
  linear_combination (Real.sqrt 5+3)/16 * hs

theorem cos5 (h : onGrid .minus 5 q) :
    Real.cos q= -1 ∨ Real.cos q=Real.cos a ∨ Real.cos q=Real.cos b := by
  have hc := (grid_cos 5 q).mp h
  norm_num only [Nat.cast_ofNat] at hc
  have e := cos_five q
  rw [hc,neg_add_cancel,eq_comm,mul_eq_zero] at e
  rcases e with e|e
  · left;linarith
  right
  have u := sq_eq_zero_iff.mp e
  rw [cos_a,cos_b]
  have hs : Real.sqrt 5 ^ 2=5 := Real.sq_sqrt (by norm_num)
  have hv : (Real.cos q-(1+Real.sqrt 5)/4)*(Real.cos q-(1-Real.sqrt 5)/4)=0 := by
    linarith
  simpa only [sub_eq_zero] using mul_eq_zero.mp hv

end
end LinIsing.ISO.Sharp.Five

