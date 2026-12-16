import IsingCommon.RealTransferPositive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Convert the couplings Kx and Ky to the two explicit transfer factors.
All constants are kept: the only scalar cancelled in a periodic trace ratio
is the same (2 sinh(2 Kx))^(N/2) on every row. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section

def realBoost (u v : ℝ) (h : u^2-v^2=1) : Boost where
  u := u
  v := v
  norm := by exact_mod_cast h
  ru := by simp
  rv := by simp

theorem half_exists {u v : ℝ} (h : u^2-v^2=1) (hp : 0 < u) :
    ∃ b : Boost, b.double = realBoost u v h := by
  let a := Real.sqrt ((u+1)/2)
  let b := v/(2*a)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have e : a^2 = (u+1)/2 := Real.sq_sqrt (by positivity)
  have f : b^2 = (u-1)/2 := by
    unfold b
    field_simp
    linear_combination -h - 2*(u-1)*e
  have g : a^2-b^2=1 := by rw [e,f]; ring
  have ga : a^2+b^2=u := by rw [e,f]; ring
  have gb : 2*a*b=v := by unfold b; field_simp
  have i : ((a:ℂ)^2+(b:ℂ)^2)=(u:ℂ) := by exact_mod_cast ga
  have j : 2*(a:ℂ)*(b:ℂ)=(v:ℂ) := by exact_mod_cast gb
  refine ⟨realBoost a b g,?_⟩
  simp only [Boost.double,Boost.c,Boost.s,realBoost,i,j]

def normX (x : ℝ) := Real.sqrt (2*Real.sinh (2*x))
theorem normX_pos {x : ℝ} (hx : 0 < x) : 0 < normX x :=
  Real.sqrt_pos.mpr (mul_pos two_pos (Real.sinh_pos_iff.mpr (by positivity)))

theorem normX_sq {x : ℝ} (hx : 0 < x) : normX x ^ 2 = 2*Real.sinh (2*x) :=
  Real.sq_sqrt (mul_pos two_pos (Real.sinh_pos_iff.mpr (by positivity))).le

def coupleY (y : ℝ) := realBoost (Real.cosh (y/2)) (Real.sinh (y/2)) (Real.cosh_sq_sub_sinh_sq _)

theorem exp_sq (x : ℝ) : Real.exp x ^ 2 = Real.exp (2*x) := by
  rw [two_mul,Real.exp_add,sq]

theorem normX_relation {x : ℝ} (hx : 0 < x) :
    (Real.exp x / normX x)^2 - (Real.exp (-x) / normX x)^2 = 1 := by
  have h : Real.sinh (2*x) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  rw [div_pow,div_pow,←sub_div,exp_sq,exp_sq,mul_neg,normX_sq hx,
    show Real.exp (2*x) - Real.exp (-(2*x)) = 2*Real.sinh (2*x) by rw [Real.sinh_eq];ring,
    div_self (mul_ne_zero two_ne_zero h)]

def coupleX (x : ℝ) (hx : 0 < x) :=
  realBoost (Real.exp x / normX x) (Real.exp (-x) / normX x) (normX_relation hx)

theorem coupleX_half {x : ℝ} (hx : 0 < x) : ∃ b : Boost, b.double = coupleX x hx :=
  half_exists (normX_relation hx) (div_pos (Real.exp_pos _) (normX_pos hx))

theorem coupleY_c (y : ℝ) : (coupleY y).c = (Real.cosh y:ℂ) := by
  have e := Real.cosh_two_mul (y/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at e
  change (Real.cosh (y/2):ℂ)^2 + (Real.sinh (y/2):ℂ)^2 = _
  exact_mod_cast e.symm

theorem coupleY_s (y : ℝ) : (coupleY y).s = (Real.sinh y:ℂ) := by
  have e := Real.sinh_two_mul (y/2)
  rw [mul_div_cancel₀ _ two_ne_zero,mul_right_comm] at e
  change 2*(Real.cosh (y/2):ℂ)*(Real.sinh (y/2):ℂ) = _
  exact_mod_cast e.symm

theorem coupleX_c {x : ℝ} (hx : 0 < x) :
    (coupleX x hx).c = ((Real.cosh (2*x) / Real.sinh (2*x) : ℝ):ℂ) := by
  have e : (Real.exp x / normX x)^2 + (Real.exp (-x) / normX x)^2 =
      Real.cosh (2*x) / Real.sinh (2*x) := by
    rw [div_pow,div_pow,←add_div,exp_sq,exp_sq,mul_neg,normX_sq hx,Real.cosh_eq,div_div]
  simp only [coupleX,realBoost,Boost.c]
  exact_mod_cast e

theorem coupleX_s {x : ℝ} (hx : 0 < x) :
    (coupleX x hx).s = ((1 / Real.sinh (2*x) : ℝ):ℂ) := by
  have e : 2 * (Real.exp x / normX x) * (Real.exp (-x) / normX x) = 1 / Real.sinh (2*x) := by
    rw [mul_assoc,div_mul_div_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,←sq,normX_sq hx]
    ring
  simp only [coupleX,realBoost,Boost.s]
  exact_mod_cast e

end
end LinIsing.UISDC.RealSpin.Spin
