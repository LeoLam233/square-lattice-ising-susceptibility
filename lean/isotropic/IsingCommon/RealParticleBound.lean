import IsingCommon.RealRiemann
import IsingCommon.UISDCRealSiteFourier

/-! A bound uniform in particle dimension on the real angular grids.
Every pair costs at most one, including coincidences. -/
namespace LinIsing.UISDC.RealSpin.Particles
noncomputable section
open Curve External PhysicalResidues Mesh Filter Set
open scoped BigOperators Real Topology
variable {q : Phase} {x y : ℝ} {d : ℕ}

theorem sine_half (h : realPhase q x y) (θ : ℝ) :
    Real.sqrt (realB x y)*|Real.sin (θ/2)| ≤ Real.sinh (gamma x y θ/2) := by
  have a := Real.cosh_two_mul (gamma x y θ/2)
  rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num),Real.cosh_sq,
    show Real.cosh (gamma x y θ) = realW x y θ from Real.cosh_arcosh (realW_gt_one q h θ).le] at a
  have b : realW x y θ = realW x y 0 + 2 * realB x y * Real.sin (θ/2)^2 := by
    rw [W_eq,W_eq,Real.cos_zero,beta_eq]
    have z : 2 * Real.sin (θ/2)^2 = 1-Real.cos θ := s_sq θ
    linear_combination - (B x * D y) * z
  apply le_of_sq_le_sq _ (Real.sinh_nonneg_iff.mpr (half_pos (gamma_pos q h θ)).le)
  rw [mul_pow,Real.sq_sqrt (Curve.beta_pos h).le,sq_abs]
  linarith [realW_gt_one q h 0]

theorem sine_bound (h : realPhase q x y) (θ φ : ℝ) :
    Real.sqrt (realB x y)*|Real.sin ((θ-φ)/2)| ≤ Real.sinh ((gamma x y θ+gamma x y φ)/2) := by
  have e : |Real.sin ((θ-φ)/2)| ≤ |Real.sin (θ/2)|+|Real.sin (φ/2)| := by
    rw [sub_div,Real.sin_sub]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  apply (mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg _)).trans
  rw [mul_add,add_div,Real.sinh_add]
  refine (add_le_add (sine_half h θ) (sine_half h φ)).trans (add_le_add ?_ ?_)
  · exact le_mul_of_one_le_right (Real.sinh_nonneg_iff.mpr (half_pos (gamma_pos q h θ)).le)
      (Real.one_le_cosh _)
  · exact le_mul_of_one_le_left (Real.sinh_nonneg_iff.mpr (half_pos (gamma_pos q h φ)).le)
      (Real.one_le_cosh _)

theorem site_pair_bound (h : realPhase q x y) (θ φ : ℝ) :
    |realSitePair x y θ φ| ≤ 1 := by
  have hβ := Curve.beta_pos h
  have e := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    (sine_bound h θ φ) 2
  rw [mul_pow,Real.sq_sqrt hβ.le,sq_abs] at e
  rw [realSitePair,abs_of_nonneg (by positivity),div_le_one (pow_pos
    (Real.sinh_pos_iff.mpr (half_pos (add_pos (gamma_pos q h θ) (gamma_pos q h φ)))) _)]
  exact e

theorem one_body (h : realPhase q x y) (θ : ℝ) :
    |1/Real.sinh (gamma x y θ)| ≤ 1/trueH x y 0 := by
  have a := (radial_mem h θ).2
  rw [trueR,trueR,Real.exp_le_exp,neg_le_neg_iff] at a
  change |1/trueH x y θ| ≤ _
  rw [abs_of_pos (one_div_pos.mpr (trueH_pos h θ))]
  exact one_div_le_one_div_of_le (trueH_pos h _) (Real.sinh_le_sinh.mpr a)

theorem abs_prod_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ) {B : ℝ}
    (h : ∀ i ∈ s, |f i| ≤ B) :
    |∏ i ∈ s,f i| ≤ B ^ s.card := by
  rw [Finset.abs_prod,←Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) h

theorem base_bound (h : realPhase q x y) (a : ℕ) (z : Fin d → ℝ) :
    |realSiteBase x y a z| ≤ (1/trueH x y 0)^d := by
  rw [realSiteBase,abs_mul,abs_mul,abs_pow]
  refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_).trans ?_
  · apply pow_le_one₀ (abs_nonneg _)
    simpa only [one_pow] using abs_prod_bound Finset.univ
      (fun i => Real.exp (-gamma x y (z i))) (B:=1)
      (fun i _ => by rw [abs_of_pos (Real.exp_pos _)]; exact (trueR_lt h (z i)).le)
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans ?_
  · simpa only [one_pow] using abs_prod_bound Finset.univ
      (fun i => ∏ j∈Finset.univ.filter (i<·),realSitePair x y (z i) (z j)) (B:=1)
      (fun i _ => by
        simpa only [one_pow] using abs_prod_bound (Finset.univ.filter (i<·))
          (fun j => realSitePair x y (z i) (z j)) (B:=1) (fun j _ => site_pair_bound h _ _))
  simpa only [Finset.card_univ,Fintype.card_fin] using abs_prod_bound Finset.univ
    (fun i => 1/Real.sinh (gamma x y (z i))) (fun i _ => one_body h _)

end
end LinIsing.UISDC.RealSpin.Particles
