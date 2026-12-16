import IsingCommon.ExactModels
import IsingCommon.ExactVertical

/-! Exact complex phase of the physical amplitude; all collision
centers of a fixed order have the same phase. -/
namespace LinIsing.ISO.Sharp
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000


def phase (n : ℕ) : ℂ := if Odd n then 1 else -I
def jetUnit (n : ℕ) := phase n * ((criticalOrder n).factorial:ℂ)

theorem i_square_power (n : ℕ) : I^(n^2) = if Odd n then I else 1 := by
  have hi : I^4=1 := by rw [show 4=2*2 by rfl,pow_mul,I_sq];norm_num
  rcases Nat.even_or_odd n with he|ho
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr he)]
    obtain ⟨a,ha⟩ := he
    rw [ha,show (a+a)^2=4*(a*a) by ring,pow_mul,hi,one_pow]
  · rw [ite_eq_left ho]
    obtain ⟨a,ha⟩ := ho
    rw [ha,show (2*a+1)^2=4*(a*a+a)+1 by ring,pow_succ,pow_mul,hi,one_pow,one_mul]

theorem phase_identity (hn : 2≤n) (r : ℝ) :
    (I^(n^2))⁻¹ * axisUnit n r =
      jetUnit n * ((2*T n:ℝ):ℂ) / ((r^mu n:ℝ):ℂ) := by
  rw [i_square_power,jetUnit,phase,axisUnit]
  by_cases ho : Odd n
  · rw [ite_eq_left ho,ite_eq_left ho,ite_eq_left ho,T,ite_eq_left ho,
      ←mul_div_assoc,←mul_assoc,inv_mul_cancel₀ I_ne_zero]
    norm_num
  · have e : 2*T n=Real.Gamma (mu n)*Real.sqrt π/(criticalOrder n).factorial := by
      rw [T,ite_eq_right ho,even_mu hn (Nat.not_odd_iff_even.mp ho),even_integral]
    rw [ite_eq_right ho,ite_eq_right ho,ite_eq_right ho,e,ofReal_div,ofReal_mul,ofReal_natCast,
      inv_one,one_mul]
    have hf : ((criticalOrder n).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
    congr 1
    field_simp

theorem phase_center (hm : 0<m) (hx : 0<x) (hx' : x<2)
    (hc : isCollision σ x (m+1) q) :
    let n := m+1
    collisionAmplitudeCenter m (center n x q) (D n x q) * axisUnit n (scale n x q) =
      jetUnit n * (weight n x q:ℂ) := by
  dsimp only
  rw [collisionAmplitudeCenter,center,shape hm,positive_mass hm hx hx' hc]
  have e := phase_identity (n:=m+1) (by omega) (scale (m+1) x q)
  simp only [ofReal_div,ofReal_mul,ofReal_ofNat] at e ⊢
  calc
    _ = (centerWeight (m+1) (boundaryPhase x q):ℂ) * (constrainedGaussianIntegral m:ℂ) /
        ((D (m+1) x q:ℂ) * (Real.Gamma (mu (m+1)):ℂ)) *
        ((I^((m+1)^2))⁻¹ * axisUnit (m+1) (scale (m+1) x q)) := by ring
    _ = _ := by rw [e];simp only [div_eq_mul_inv,mul_inv_rev];ring

end
end LinIsing.ISO.Sharp

