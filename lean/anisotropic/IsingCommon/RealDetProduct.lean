import IsingCommon.RealPrefactor

/-! Recombining half-grid products. In the fourth power of the
determinant, only full-grid products and the two endpoints remain. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open External Spin Finset
open scoped BigOperators
variable {m n : ℕ} [NeZero m] [NeZero n] {q : Phase} {x y : ℝ}

def endpoints (x y : ℝ) := (1-top x y^2) * (1-bottom x y^2)
theorem endpoints_ne (h : realPhase q x y) : endpoints x y ≠ 0 := by
  rw [endpoints,←rad_zero,←rad_pi h]
  exact mul_ne_zero (diag_ne h _) (diag_ne h _)

namespace Fan
variable (u : Fan m n)

theorem PQ_pos (h : realPhase q x y) : 0 < u.PQ x y :=
  mul_pos (Finset.prod_pos fun _ _ => u.revQ_pos h _) (Finset.prod_pos fun _ _ => u.revQ_pos h _)

theorem QQ_pos (h : realPhase q x y) : 0 < u.QQ x y :=
  Finset.prod_pos (s:=Finset.univ) fun i _ => u.revQ_pos h (u.Y i)

theorem nonsingular (h : realPhase q x y) : (u.dMat x y).det ≠ 0 := by
  have a := u.dMat_ratio h
  have d : (refMat u.θ u.φ).det ≠ 0 := abs_ne_zero.mp (by
    rw [ref_abs_det u.hp u.ha u.pi u.ai];exact one_ne_zero)
  exact left_ne_zero_of_mul (show (u.dMat x y).det * (gap x y * u.PP x y * u.QQ x y) ≠ 0 by
    rw [a]; exact mul_ne_zero d (u.PQ_pos h).ne')

theorem fourth_ratio (h : realPhase q x y) :
    |(u.dMat x y).det|^4 * (gap x y * u.PP x y * u.QQ x y)^4 = u.PQ x y ^ 4 := by
  have a := congrArg (fun t : ℝ => t^4) (u.dMat_ratio h)
  have k (t : ℝ) : |t|^4=t^4 := Even.pow_abs (by decide : Even 4) t
  rw [mul_pow,mul_pow (refMat _ _).det,←k (refMat _ _).det,ref_abs_det u.hp u.ha u.pi u.ai,
    one_pow,one_mul] at a
  rw [k];exact a

theorem P_split (x y : ℝ) (g : ℝ → ℝ) :
    ∏ i, g (u.rp x y i) = (∏ i, g (u.rx x y false i)) * ∏ i, g (u.rx x y true i) :=
  u.X_prod (fun t => g (rad x y t)) (fun θ => by rw [rad_neg])

theorem A_split (x y : ℝ) (g : ℝ → ℝ) :
    ∏ i, g (u.ra x y i) = (∏ i, g (u.ry x y i))^2 :=
  u.Y_prod (fun t => g (rad x y t)) (fun θ => by rw [rad_neg])

theorem PA_prod (x y : ℝ) :
    Cauchy.crossRev (u.rp x y) (u.ra x y) = u.PQ x y ^ 2 := by
  rw [Cauchy.crossRev,u.P_split x y (fun t => ∏ j,Cauchy.den t (u.ra x y j))]
  simp only [u.A_split x y (Cauchy.den _),←Finset.prod_pow,PQ,Cauchy.crossRev,mul_pow]
  rw [mul_comm]

theorem AA_prod (x y : ℝ) :
    Cauchy.crossRev (u.ra x y) (u.ra x y) = u.QQ x y ^ 4 := by
  rw [Cauchy.crossRev,u.A_split x y (fun t => ∏ j,Cauchy.den t (u.ra x y j))]
  simp only [u.A_split x y (Cauchy.den _),←Finset.prod_pow,QQ,Cauchy.crossRev,←pow_mul]

theorem PP_split (x y : ℝ) :
    Cauchy.crossRev (u.rp x y) (u.rp x y) =
      Cauchy.crossRev (u.rx x y true) (u.rx x y true) *
      Cauchy.crossRev (u.rx x y false) (u.rx x y false) *
      Cauchy.crossRev (u.rx x y true) (u.rx x y false)^2 := by
  rw [Cauchy.crossRev,u.P_split x y (fun t => ∏ j,Cauchy.den t (u.rp x y j))]
  have a (b : Bool) :
      (∏ i,∏ j,Cauchy.den (u.rx x y b i) (u.rp x y j)) =
        Cauchy.crossRev (u.rx x y b) (u.rx x y false) *
        Cauchy.crossRev (u.rx x y b) (u.rx x y true) := by
    simp only [u.P_split x y (Cauchy.den _),Finset.prod_mul_distrib,Cauchy.crossRev]
  rw [a,a,Cauchy.cross_swap (u.rx x y false) (u.rx x y true)]
  ring

def common (x y : ℝ) := ∏ i ∈ univ.erase 0,u.interior x y (u.rx x y false i)

theorem side_pair (h : realPhase q x y) (a b : Bool) :
    Cauchy.crossRev (u.rx x y a) (u.rx x y b) =
      pole (endRad x y (!a)) (endRad x y (!b)) *
      u.interior x y (endRad x y (!a)) * u.interior x y (endRad x y (!b)) *
      u.common x y := by
  change (∏ i,Cauchy.rev (u.rx x y b) (u.rx x y a i)) = _
  rw [←Finset.mul_prod_erase _ _ (mem_univ (0:Fin m)),u.rx_zero h,u.rev_rx h]
  have e :
      (∏ i ∈ univ.erase 0,Cauchy.rev (u.rx x y b) (u.rx x y a i)) =
        u.interior x y (endRad x y (!b))*u.common x y := by
    rw [interior,common,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [u.rx_common x y a (mem_erase.mp hi).1,u.rev_rx h]
  rw [e,show pole (endRad x y (!b)) (endRad x y (!a)) =
    pole (endRad x y (!a)) (endRad x y (!b)) by rw [pole,pole,mul_comm]]
  ring

theorem PP_diag (h : realPhase q x y) :
    Cauchy.crossRev (u.rx x y true) (u.rx x y true) *
    Cauchy.crossRev (u.rx x y false) (u.rx x y false) = endpoints x y * u.PP x y^2 := by
  rw [Cauchy.cross_self,Cauchy.cross_self,u.diag_side h,u.diag_side h,endpoints,PP]
  simp only [Bool.not_true,Bool.not_false,endRad]
  ring

theorem PP_cross (h : realPhase q x y) :
    Cauchy.crossRev (u.rx x y true) (u.rx x y false)^2 = gap x y ^ 2 * u.PP x y^2 := by
  apply mul_left_cancel₀ (endpoints_ne h)
  rw [mul_left_comm _ (gap _ _ ^ 2),←u.PP_diag h]
  simp only [u.side_pair h,Bool.not_true,Bool.not_false,endRad,pole,gap,endpoints]
  ring

theorem PP_prod (h : realPhase q x y) :
    Cauchy.crossRev (u.rp x y) (u.rp x y) = endpoints x y * gap x y ^ 2 * u.PP x y ^ 4 := by
  rw [u.PP_split,u.PP_diag h,u.PP_cross h]
  ring

end Fan
end
end LinIsing.UISDC.RealSpin.Curve
