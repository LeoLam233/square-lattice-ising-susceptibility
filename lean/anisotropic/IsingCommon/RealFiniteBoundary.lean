import IsingCommon.RealPeriodicComparison
import IsingCommon.ManuscriptPlaneIdentification

/-! Literal finite rectangle comparison at the manuscript interface. -/
namespace LinIsing.UISDC.RealSpin.Edges
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter
open scoped BigOperators Topology

theorem free_eq (x y : ℝ) (v : Λ) (R : ℕ) :
    freeTwoSpin x y v R = avg (free (squareBox R) x y)
      (fun σ => plusSpin σ 0 * plusSpin σ v) := by
  rw [avg_eq]
  simp only [freeTwoSpin, freeWeight, numerator, partition, free_weight, mul_assoc]

theorem finite_comparison (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    FiniteBoundaryComparison x y := by
  intro v R hv
  rw [free_eq]
  exact periodic_bounds x y hx hy v R hv

end
end LinIsing.UISDC.RealSpin.Edges
