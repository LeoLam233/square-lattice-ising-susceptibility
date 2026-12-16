import IsingCommon.ExactSurface

/-! Appendix B closed formula for all odd orders in Proposition 6. -/
namespace LinIsing.ISO.Sharp
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000

theorem power_den (hn : 2≤n) (ho : Odd n) :
    (2*π)^(n-1) * 4^(pairCount n) =
      2^(criticalOrder n+2) * 2^criticalOrder n * (π^(((n-1:ℕ):ℝ)/2))^2 := by
  have hm : n-1+2*pairCount n=criticalOrder n+2+criticalOrder n := by
    have a := twice_pairCount_add n
    have b := criticalOrder_odd hn (Nat.odd_iff.mp ho)
    omega
  have he : (π^(((n-1:ℕ):ℝ)/2))^2 = π^(n-1) := by
    rw [←Real.rpow_two,←Real.rpow_mul Real.pi_pos.le,div_mul_cancel₀ _ (by norm_num : (2:ℝ)≠0),
      Real.rpow_natCast]
  rw [mul_pow,show (4:ℝ)=2^2 by norm_num,←pow_mul,mul_right_comm,←pow_add,hm,pow_add,he]

theorem constant_odd (hn : 2≤n) (ho : Odd n) :
    constant n = ((n:ℝ)/2)^(mu n-1)*P n /
      (Real.sqrt n * π^(((n-1:ℕ):ℝ)/2) * Real.Gamma (mu n)) := by
  have hg : 0 < Real.Gamma (mu n) :=
    Real.Gamma_pos_of_pos (by rw [odd_mu hn ho];positivity)
  have hJ : J n=(π^(((n-1:ℕ):ℝ)/2) * (n.factorial:ℝ)*P n / Real.sqrt n) *
      2 / Real.Gamma (mu n) := by
    obtain _|m := n
    · omega
    rw [Nat.add_sub_cancel,← J_value (by omega : 0<m)]
    field_simp
  have h1 : mu n-1=(criticalOrder n:ℝ) := by rw [odd_mu hn ho];ring
  have h2 : mu n+1=((criticalOrder n+2:ℕ):ℝ) := by rw [odd_mu hn ho];push_cast;ring
  rw [constant,hJ,T,ite_eq_left ho, mul_assoc (n.factorial:ℝ),power_den hn ho,h1,h2,
    Real.rpow_natCast,Real.rpow_natCast,Real.rpow_natCast,div_pow]
  have hp := Real.rpow_pos_of_pos Real.pi_pos (((n-1:ℕ):ℝ)/2)
  have hf : 0<(n.factorial:ℝ) := by positivity
  field_simp

end
end LinIsing.ISO.Sharp

