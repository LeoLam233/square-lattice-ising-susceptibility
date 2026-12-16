import IsingCommon.UISDCLocalNegativeRay
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! Exact transport of the manuscript's chosen B logarithm and its
physical half power to integer exponents at every odd particle order. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex
open scoped Topology BigOperators

def integerShape (n : ℕ) : ℕ := (n*n-1)/2

theorem odd_integer_shape {n : ℕ} (hn : Odd n) : (integerShape n:ℝ)=alpha n := by
  rcases hn with ⟨k,hk⟩
  rw [hk]
  have e : (2*k+1)*(2*k+1)=2*(2*k*(k+1))+1 := by ring
  simp only [integerShape,e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0<2),alpha]
  push_cast
  ring

def chartRoot (k : ℤ) (b : ℂ) : ℂ := Complex.exp (chosenLog k b/2)

theorem exp_chosenLog (k : ℤ) {b : ℂ} (hb : b≠0) : Complex.exp (chosenLog k b)=b := by
  rw [chosenLog,Complex.exp_add,Complex.exp_log hb,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow,mul_one]

theorem chartRoot_sq (k : ℤ) {b : ℂ} (hb : b≠0) : chartRoot k b ^2=b := by
  rw [chartRoot,pow_two,←Complex.exp_add,show chosenLog k b/2+chosenLog k b/2=chosenLog k b by ring,exp_chosenLog k hb]

theorem chartRoot_ne (k : ℤ) (b : ℂ) : chartRoot k b≠0 := Complex.exp_ne_zero _

theorem half_integer_power (k : ℤ) {b : ℂ} (hb : b≠0) (a : ℕ) :
    Complex.exp (((a:ℂ)-1/2)*chosenLog k b)=b^a/chartRoot k b := by
  rw [show ((a:ℂ)-1/2)*chosenLog k b=(a:ℂ)*chosenLog k b-chosenLog k b/2 by ring,
    Complex.exp_sub,Complex.exp_nat_mul,exp_chosenLog k hb]
  rfl

theorem prefactor_integral_powers {d : ℕ} (F : Family d) (η : Fin d → ℂ) {n : ℕ} (hn : Odd n) (j : ℕ)
    (hB : F.chart (tau n:ℂ) η≠0) (ht : 0≤tau n) :
    let B := F.chart (tau n:ℂ) η
    let a := integerShape n
    model F η n j =
      -(((2:ℝ)^(2-(a:ℝ)):ℝ):ℂ) * (B^a/chartRoot F.logSheet B) *
        (factorialProduct n:ℂ) * (((n:ℝ)^((a:ℝ)-3/2):ℝ):ℂ) /
        (((Real.pi^(((n:ℝ)-1)/2):ℝ):ℂ)*((Real.sin (phase F):ℂ)^(2*a))) *
        (modelH F η n)^(-(a:ℤ)) * (tau n:ℂ)^((a:ℤ)-(j:ℤ)-1) *
        ((Real.Gamma ((j:ℝ)+1-a)/Real.Gamma ((j:ℝ)+1):ℝ):ℂ) := by
  let a := integerShape n
  let B := F.chart (tau n:ℂ) η
  have ha : (a:ℝ)=alpha n := odd_integer_shape hn
  have hs : ((Real.sin (phase F)^(2*(a:ℝ)):ℝ):ℂ)=(Real.sin (phase F):ℂ)^(2*a) := by
    rw [show 2*(a:ℝ)=((2*a:ℕ):ℝ) by push_cast;ring,Real.rpow_natCast,ofReal_pow]
  have hh : (modelH F η n)^((-((a:ℝ)):ℝ):ℂ)=(modelH F η n)^(-(a:ℤ)) := by
    rw [←Complex.cpow_intCast,ofReal_neg,ofReal_natCast,Int.cast_neg,Int.cast_natCast]
  have ht' : (((tau n)^((a:ℝ)-j-1):ℝ):ℂ)=(tau n:ℂ)^((a:ℤ)-(j:ℤ)-1) := by
    rw [Complex.ofReal_cpow ht,←Complex.cpow_intCast]
    push_cast
    rfl
  have hb' : Complex.exp ((((a:ℝ)-1/2 : ℝ):ℂ)*chosenLog F.logSheet B)=B^a/chartRoot F.logSheet B := by
    push_cast
    exact half_integer_power F.logSheet hB a
  dsimp only
  unfold model
  rw [ofReal_neg] at hh
  rw [←ha,hs,hh,ht']
  simpa only [B,a] using congrArg
    (fun t : ℂ => -((2^(2-(a:ℝ)):ℝ):ℂ)*t*(factorialProduct n:ℂ)*((n^((a:ℝ)-3/2):ℝ):ℂ)/
      (((Real.pi^(((n:ℝ)-1)/2):ℝ):ℂ)*((Real.sin (phase F):ℂ)^(2*a)))*
      (modelH F η n)^(-(a:ℤ))*(tau n:ℂ)^((a:ℤ)-(j:ℤ)-1)*
      ((Real.Gamma ((j:ℝ)+1-a)/Real.Gamma ((j:ℝ)+1):ℝ):ℂ)) hb'

end
end LinIsing.UISDC.Negative
