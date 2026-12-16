import IsingCommon.ExactFiveCenters
import IsingCommon.ExactOddFormula

/-! Appendix B numerical factors, derived in ℝ with no floating point. -/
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


theorem multiplicity : (collisionCenters .minus (1/2) 4).card=4 := by
  obtain ⟨ha,hab,_⟩ := angle_bounds
  have e1 : a∉({-a,b,-b}:Finset ℝ) := by simp only [Finset.mem_insert,Finset.mem_singleton];push Not; constructor <;> first | linarith | (constructor <;> linarith)
  have e2 : -a∉({b,-b}:Finset ℝ) := by simp only [Finset.mem_insert,Finset.mem_singleton];push Not; constructor <;> linarith
  have e3 : b∉({-b}:Finset ℝ) := by rw [Finset.mem_singleton];linarith
  rw [centers,Finset.card_insert_of_notMem e1,Finset.card_insert_of_notMem e2,
    Finset.card_insert_of_notMem e3,Finset.card_singleton]

theorem k5 : criticalOrder 5=11 := by rfl
theorem μ5 : mu 5=12 := by norm_num [mu]
theorem P5 : P 5=9/32 := by norm_num [P,Finset.prod_range_succ,Nat.factorial]

theorem c5 : constant 5=(5/2)^11*(9/32) /
    (Real.sqrt 5*π^2*(11).factorial) := by
  rw [constant_odd (by decide) (by decide : Odd 5),μ5,P5,
    show (12:ℝ)-1=((11:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    show (((5-1:ℕ):ℝ)/2)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    show (12:ℝ)=(11:ℕ)+1 by norm_num,Real.Gamma_nat_eq_factorial]
  norm_num

theorem A5 : amplitude .minus (1/2) 5=4*constant 5*(8/5)^12 := by
  have e (q : ℝ) (hq : q∈collisionCenters .minus (1/2) 4) :
      base (1/2) q^(-mu 5)=(8/5:ℝ)^12 := by
    rw [base_all (collisionCenters_mem.mp hq),μ5,Real.rpow_neg (by norm_num),
      show (12:ℝ)=((12:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    norm_num
  rw [amplitude,show 5-1=4 by rfl,Finset.sum_congr rfl e,Finset.sum_const,multiplicity,nsmul_eq_mul]
  push_cast
  ring

def coefficient : ℝ := -8/(86625*Real.sqrt 5*π^2)

theorem normalized : -(1/2:ℝ)^11 * amplitude .minus (1/2) 5 = coefficient := by
  rw [A5,c5,coefficient]
  norm_num [Nat.factorial]
  ring

theorem gamma12 : Real.Gamma 12=(11).factorial := by
  rw [show (12:ℝ)=(11:ℕ)+1 by norm_num,Real.Gamma_nat_eq_factorial]

theorem radial_each (s : ℝ) :
    (coefficient:ℂ)*(-4*I*(s:ℂ))^11 / 4 =
      (5*I*(s:ℂ))^11 * (P 5:ℂ) /
        ((Real.sqrt 5:ℂ)*(π:ℂ)^2*(Real.Gamma 12:ℂ)*(5/8:ℂ)^12) := by
  rw [coefficient,P5,gamma12]
  push_cast
  norm_num [Nat.factorial]
  ring

end
end LinIsing.ISO.Sharp.Five

