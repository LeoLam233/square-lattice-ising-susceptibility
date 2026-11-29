import IsingCommon.ISOObjects
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The pair identity and its removable angular factor in (1), 108–121.
The representation on which all actual integrals are built is holomorphic
at reciprocal *angular* points whenever the physical reciprocal gap holds. -/
namespace LinIsing.ISO

noncomputable section

def pairH (a b : ℂ) : ℂ := (a-b)/(1-a*b)

theorem anglePoint_trace (q : ℂ) : anglePoint q + (anglePoint q)⁻¹ = 2*Complex.cos q := by
  unfold anglePoint
  rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.cos_neg, Complex.sin_neg]
  ring

theorem canceled_pair_eq_H {u v z w : ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (hU : 1-u*v ≠ 0) (hZ : 1-z*w ≠ 0)
    (he : (u + u⁻¹) + (z + z⁻¹) = (v + v⁻¹) + (w + w⁻¹)) :
    pairSquared u v z w = pairH z w * pairH u v := by
  have h : (u-v)*(1-u*v)*(z*w) = -(z-w)*(1-z*w)*(u*v) := by
    field_simp [hu, hv, hz, hw] at he
    linear_combination -he
  unfold pairSquared pairH
  field_simp [hz, hw, hZ, hU]
  linear_combination -(z-w) * h

theorem reciprocal_gap_in_disk {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    1-u*v ≠ 0 := by
  intro h
  have hh : u*v = 1 := (sub_eq_zero.mp h).symm
  have hm : ‖u*v‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg u) hv.le).trans_lt hu
  rw [hh, norm_one] at hm
  exact lt_irrefl _ hm

/-- The actual disk roots on the same physical E-fiber satisfy the hypotheses
of the algebraic identity; the root reciprocal gap follows from the disk. -/
theorem physical_pair_eq_H {E : ℂ} (hE : E.im ≠ 0 ∨ 2 < |E.re|) (q r : ℝ)
    (hZ : 1-anglePoint (q : ℂ)*anglePoint (r : ℂ) ≠ 0) :
    pairSquared (angleRoot E q) (angleRoot E r) (anglePoint q) (anglePoint r) =
      pairH (anglePoint q) (anglePoint r) * pairH (angleRoot E q) (angleRoot E r) := by
  have hslit (s : ℝ) : offSegment (E - Complex.cos (s : ℂ)) := by
    rw [← Complex.ofReal_cos]
    exact energy_angle_offSegment hE s
  have hu (s : ℝ) : solvesDispersion (E - Complex.cos (s : ℂ)) (angleRoot E s) ∧ ‖angleRoot E s‖ < 1 :=
    diskRoot_spec (hslit s)
  apply canceled_pair_eq_H (dispersion_ne_zero (hu q).1) (dispersion_ne_zero (hu r).1)
    (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (reciprocal_gap_in_disk (hu q).2 (hu r).2) hZ
  rw [dispersion_sum (hu q).1, dispersion_sum (hu r).1]
  change 2*(E-Complex.cos (q:ℂ)) + (anglePoint q + (anglePoint q)⁻¹) =
    2*(E-Complex.cos (r:ℂ)) + (anglePoint r + (anglePoint r)⁻¹)
  rw [anglePoint_trace, anglePoint_trace]
  ring

/-- At z*w=1 or elsewhere, the canceled expression supplies an analytic value
whenever z,w are nonzero and 1−uv is nonzero. No angular reciprocal gap is assumed. -/
theorem canceled_pair_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u v z w : E → ℂ} {a : E} (hu : AnalyticAt ℂ u a) (hv : AnalyticAt ℂ v a)
    (hz : AnalyticAt ℂ z a) (hw : AnalyticAt ℂ w a) (hz₀ : z a ≠ 0) (hw₀ : w a ≠ 0)
    (hU : 1-u a*v a ≠ 0) :
    AnalyticAt ℂ (fun t => pairSquared (u t) (v t) (z t) (w t)) a := by
  unfold pairSquared
  have h₁ := (hu.mul hv).neg.div (hz.mul hw) (mul_ne_zero hz₀ hw₀)
  have h₂ := (hz.sub hw).div (analyticAt_const.sub (hu.mul hv)) hU
  exact h₁.mul (h₂.pow 2)

end
end LinIsing.ISO
