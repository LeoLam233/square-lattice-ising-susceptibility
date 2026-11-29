import IsingCommon.ISODoubleGeometry
import IsingCommon.ISOSiteMarginal
import IsingCommon.ISOInnerResidue
import Mathlib.MeasureTheory.Integral.CircleAverage

/-! The double torus uses the normalized logarithmic measure on each
circle. Relate the m-dimensional physical angular cube to successive
one-dimensional Cauchy residue evaluations. -/
namespace LinIsing.ISO

noncomputable section
open MeasureTheory Complex Set Metric
open scoped Topology BigOperators

def torusMean {n : ℕ} (ρ : ℝ) (G : (Fin n → ℂ) → ℂ) : ℂ :=
  ((2*(Real.pi:ℂ))^n)⁻¹ * ∫ a in angularCube n, G (fun i => siteCirclePoint ρ (a i))

theorem circleMean_window (ρ : ℝ) (g : ℂ → ℂ) :
    Real.circleAverage g 0 ρ=(2*(Real.pi:ℂ))⁻¹ * ∫ t in angleWindow, g (siteCirclePoint ρ t) := by
  let F := fun t : ℝ => g (siteCirclePoint ρ t)
  have hp : Function.Periodic F (2*Real.pi) := by
    intro t
    dsimp [F,siteCirclePoint]
    rw [shifted_anglePoint]
  have h:= hp.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add,show -Real.pi+2*Real.pi=Real.pi by ring] at h
  have hfun (t : ℝ) : circleMap (0:ℂ) ρ t=siteCirclePoint ρ t := by simp [circleMap_zero,siteCirclePoint,anglePoint]
  rw [Real.circleAverage_def]
  simp_rw [hfun]
  change (2*Real.pi)⁻¹ • (∫ t in 0..2*Real.pi,F t)=_
  rw [h,intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),←integral_Icc_eq_integral_Ioc,Complex.real_smul]
  simp [angleWindow,F]

theorem torusMean_zero (ρ : ℝ) (G : (Fin 0 → ℂ) → ℂ) : torusMean ρ G=G 0 := by
  have hset : angularCube 0=univ := by ext q; simp [angularCube]
  rw [torusMean,hset,setIntegral_univ,Measure.volume_pi_eq_dirac (0:Fin 0 → ℝ),integral_dirac]
  simp only [pow_zero,inv_one,one_mul]
  exact congrArg G (Subsingleton.elim _ _)

theorem torusMean_snoc {m : ℕ} (ρ : ℝ) (G : (Fin (m+1) → ℂ) → ℂ)
    (hc : Continuous (fun a : Fin (m+1) → ℝ => G (fun i => siteCirclePoint ρ (a i)))) :
    torusMean ρ G=Real.circleAverage (fun w => torusMean ρ (fun z => G (Fin.snoc z w))) 0 ρ := by
  rw [circleMean_window]
  unfold torusMean
  rw [cube_integral_last _ hc,integral_const_mul]
  have hrec (a : Fin m → ℝ) (t : ℝ) :
      (fun i => siteCirclePoint ρ ((Fin.snoc (α:=fun _ : Fin (m+1) => ℝ) a t) i)) =
      Fin.snoc (fun i => siteCirclePoint ρ (a i)) (siteCirclePoint ρ t) := by
    funext i
    cases i using Fin.lastCases <;> simp
  simp_rw [hrec]
  rw [←mul_assoc,pow_succ,mul_inv_rev]

theorem residue_circleMean {W u : ℂ} (hs : solvesDispersion W u) {ρ : ℝ}
    (huρ : ‖u‖<ρ) (hρ : ρ≤1) (A : ℕ) (G : ℂ → ℂ) (ha : AnalyticOnNhd ℂ G (closedBall 0 ρ)) :
    Real.circleAverage (fun v => v^A*G v/reciprocalEnergy W v) 0 ρ=u^A*G u*oneBody u := by
  rw [Real.circleAverage_eq_circleIntegral ((norm_nonneg _).trans_lt huρ).ne']
  simpa [smul_eq_mul,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using inner_physical_residue hs huρ hρ A G ha

end
end LinIsing.ISO
