import IsingCommon.ExactEvenIntegral

/-! Cancellation of the collision-angle powers. -/
namespace LinIsing.ISO.Sharp
noncomputable section
open LinIsing.UISDC.Radial.Chart
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped BigOperators Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}

def D (n : ℕ) (x q : ℝ) := (n:ℝ)/Real.sin (boundaryPhase x q)
def H (x q : ℝ) := -phaseCurvature x q / 2
def scale (n : ℕ) (x q : ℝ) := H x q / D n x q
def weight (n : ℕ) (x q : ℝ) := constant n * (base x q)^(-mu n)

theorem DH (hn : 0<n) (hx : 0<x) (hx' : x<2) (hc : isCollision σ x n q) :
    0<D n x q ∧ 0<H x q := collision_quadratic_constants_pos hn hx hx' hc

theorem scale_pos (hn : 0<n) (hx : 0<x) (hx' : x<2) (hc : isCollision σ x n q) :
    0 < scale n x q := by
  obtain ⟨hd,hh⟩ := DH hn hx hx' hc
  exact div_pos hh hd

theorem center_mass (n : ℕ) (ψ : ℝ) :
    centerWeight n ψ =
      2/((n.factorial:ℝ)*(2*π)^(n-1)*4^(pairCount n)*Real.sin ψ^(n^2)) := by
  have e : n^2 = 2*pairCount n+n := by rw [twice_pairCount_add,pow_two]
  have z : ((2:ℝ)⁻¹ * (Real.sin ψ)⁻¹)^2 = (4:ℝ)⁻¹ * ((Real.sin ψ)^2)⁻¹ := by
    rw [mul_pow,inv_pow,inv_pow,show (2:ℝ)^2 = 4 by norm_num]
  rw [e,pow_add,pow_mul,centerWeight,z,mul_pow ((4:ℝ)⁻¹),inv_pow,inv_pow,inv_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem sine_mass {s : ℝ} (hs : 0<s) :
    (s^2)^(mu n) * s = s^(n^2) := by
  calc
    _ = s^((2:ℝ)*mu n + 1) := by rw [Real.rpow_add hs,Real.rpow_one,Real.rpow_mul hs.le,Real.rpow_two]
    _ = _ := by rw [show (2:ℝ)*mu n+1=((n^2:ℕ):ℝ) by unfold mu;push_cast;ring,Real.rpow_natCast]

theorem ratio (hn : 0<n) (hx : 0<x) (hx' : x<2) (hc : isCollision σ x n q) :
    scale n x q = base x q / (2*n*Real.sin (boundaryPhase x q)^2) := by
  obtain ⟨a,b,_⟩ := interior_phase hx hx' hc.1
  have hs := Real.sin_pos_of_pos_of_lt_pi a b
  unfold scale H phaseCurvature D base
  field_simp

theorem weight_mass (hn : 0<n) (hx : 0<x) (hx' : x<2) (hc : isCollision σ x n q) :
    weight n x q = centerWeight n (boundaryPhase x q) * J n * T n /
      (D n x q * scale n x q ^ (mu n)) := by
  have hb := base_pos hx hx' hc
  obtain ⟨a,b,_⟩ := interior_phase hx hx' hc.1
  have hs := Real.sin_pos_of_pos_of_lt_pi a b
  have hn' : 0<(n:ℝ) := by positivity
  have r : (2:ℝ)^(mu n+1)=2^(mu n)*2 := by rw [Real.rpow_add_one (by norm_num)]
  rw [weight,constant,r,Real.rpow_sub_one hn'.ne',Real.rpow_neg hb.le,center_mass,
    ←sine_mass (n:=n) hs,D,ratio hn hx hx' hc,Real.div_rpow hb.le (by positivity),
    Real.mul_rpow (by positivity) (sq_nonneg _),Real.mul_rpow (by norm_num) hn'.le]
  field_simp

theorem positive_mass (hm : 0<m) (hx : 0<x) (hx' : x<2)
    (hc : isCollision σ x (m+1) q) :
    let n := m+1
    weight n x q =
      2*centerWeight n (boundaryPhase x q)*constrainedGaussianIntegral m*T n /
      (D n x q * Real.Gamma (mu n) * scale n x q ^ mu n) := by
  dsimp only
  have hg : 0 < Real.Gamma (mu (m+1)) := by
    rw [←shape hm]; exact Real.Gamma_pos_of_pos (radialShape_pos m)
  rw [weight_mass (Nat.succ_pos _) hx hx' hc,←J_gaussian hm]
  field_simp

end
end LinIsing.ISO.Sharp
