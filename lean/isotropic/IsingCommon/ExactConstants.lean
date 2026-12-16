import IsingCommon.UISDCEqualProofVerticalPeriod
import IsingCommon.UISDCEqualProofUnrotated
import IsingCommon.UISDCLocalBetaReal
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Short paper, Proposition 6, equations (leading) and (positive).
The collision measure is the polar image of the first n−1 independent
coordinates, so that its Euclidean normalizing factor is retained. -/
namespace LinIsing.ISO.Sharp
noncomputable section
open Filter Set MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular LinIsing.UISDC.Radial.Chart
open scoped Topology BigOperators Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}

def mu (n : ℕ) := ((n:ℝ)^2-1)/2
def J (n : ℕ) := ∫ θ,angularWeight θ ∂angularSurface (n-1)
def P (n : ℕ) := ∏ i ∈ Finset.range n, (i.factorial:ℝ) / (2:ℝ)^i
def evenIntegral (k : ℕ) := ∫ u in Ioi (0:ℝ), u^(2*k)/(1+u^2)^(k+1)
def T (n : ℕ) := if Odd n then (1/2:ℝ) else evenIntegral (criticalOrder n)
def constant (n : ℕ) :=
  2^(mu n+1) * (n:ℝ)^(mu n-1) * J n * T n /
    ((n.factorial:ℝ) * (2*π)^(n-1) * 4^(pairCount n))
def base (x q : ℝ) := x*(1-Real.cos q * Real.cos (boundaryPhase x q))
def amplitude (σ : Sign) (x : ℝ) (n : ℕ) :=
  constant n * ∑ q ∈ collisionCenters σ x (n-1),(base x q)^(-mu n)

theorem shape (hm : 0<m) : radialShape m = mu (m+1) := (radial_shape_order hm).1

theorem odd_mu (hn : 2≤n) (ho : Odd n) : mu n = (criticalOrder n:ℝ)+1 := by
  have h : 2*(criticalOrder n:ℝ)+3=(n:ℝ)*(n:ℝ) := by
    exact_mod_cast criticalOrder_odd hn (Nat.odd_iff.mp ho)
  unfold mu
  nlinarith

theorem even_mu (hn : 2≤n) (he : Even n) : mu n = (criticalOrder n:ℝ)+1/2 := by
  have h : 2*(criticalOrder n:ℝ)+2=(n:ℝ)*(n:ℝ) := by
    exact_mod_cast criticalOrder_even hn (Nat.even_iff.mp he)
  unfold mu
  nlinarith

theorem k_odd (hn : 2≤n) : Odd (criticalOrder n) := by
  rcases Nat.even_or_odd n with he|ho
  · have h := criticalOrder_even hn (Nat.even_iff.mp he)
    obtain ⟨a,ha⟩ := he
    rw [ha] at h ⊢
    rw [show (a+a)*(a+a)=4*(a*a) by ring] at h
    rw [Nat.odd_iff]
    omega
  · have h := criticalOrder_odd hn (Nat.odd_iff.mp ho)
    obtain ⟨a,ha⟩ := ho
    rw [ha] at h ⊢
    rw [show (2*a+1)*(2*a+1)=4*(a*a+a)+1 by ring] at h
    rw [Nat.odd_iff]
    omega

theorem J_gaussian (hm : 0<m) :
    1/2 * J (m+1) * Real.Gamma (mu (m+1)) = constrainedGaussianIntegral m := by
  have h := gaussianMeasure_mass_factorization hm
  rw [gaussianMeasure_mass_exact,radialWeighted_mass_gamma,angularWeighted,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (angularWeight_integrable m)
      (Filter.Eventually.of_forall angularWeight_nonneg)] at h
  have hJ : 0 ≤ ∫ θ,angularWeight θ ∂angularSurface m := integral_nonneg angularWeight_nonneg
  have hG := Real.Gamma_pos_of_pos (radialShape_pos m)
  apply_fun ENNReal.toReal at h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (constrainedGaussianIntegral_pos m).le,
    ENNReal.toReal_ofReal hJ,ENNReal.toReal_ofReal (by positivity),shape hm] at h
  change constrainedGaussianIntegral m = J (m+1) * (1/2 * Real.Gamma (mu (m+1))) at h
  rw [h]
  ring

theorem J_positive (hm : 0<m) : 0 < J (m+1) := by
  have ht := constrainedGaussianIntegral_pos m
  rw [← J_gaussian hm] at ht
  have hG : 0 < Real.Gamma (mu (m+1)) := by
    rw [←shape hm]; exact Real.Gamma_pos_of_pos (radialShape_pos m)
  exact pos_of_mul_pos_right (pos_of_mul_pos_left ht hG.le) (by norm_num)

theorem J_value (hm : 0<m) :
    1/2 * J (m+1) * Real.Gamma (mu (m+1)) =
      π^((m:ℝ)/2) * ((m+1).factorial:ℝ) * P (m+1) / Real.sqrt ((m+1:ℕ):ℝ) := by
  rw [J_gaussian hm,UISDC.LocalPeriod.literal_gaussian_value]
  exact radial_literal_gaussian m hm

theorem base_pos (hx : 0<x) (hx' : x<2) (hc : isCollision σ x n q) :
    0 < base x q := by
  have z := phaseCurvature_neg hx hx' hc.1
  obtain ⟨a,b,_⟩ := interior_phase hx hx' hc.1
  have h := Real.sin_pos_of_pos_of_lt_pi a b
  rw [phaseCurvature,neg_mul,neg_div,neg_lt_zero] at z
  exact (div_pos_iff_of_pos_right (pow_pos h 3)).mp z

end
end LinIsing.ISO.Sharp
