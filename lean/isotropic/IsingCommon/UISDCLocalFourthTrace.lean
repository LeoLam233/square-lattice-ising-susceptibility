import IsingCommon.UISDCLocalFourthPairSum
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! True Fréchet divergence on the zero-sum plane. Each basis vector
is projected orthogonally before the trace is taken, giving 1-1/n. -/
namespace LinIsing.UISDC.Fourth
noncomputable section
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped BigOperators

def coordMap {d : ℕ} (i : Fin (d+1)) : constrainedPlane d →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin (d+1) => ℝ) i).comp (constrainedPlane d).subtypeL

@[simp] theorem coordMap_apply {d : ℕ} (i : Fin (d+1)) (x : constrainedPlane d) : coordMap i x=coord x i := rfl

theorem coord_finset_sum {d : ℕ} {ι : Type*} (i : Fin (d+1)) (s : Finset ι) (f : ι→constrainedPlane d) :
    coord (∑ j∈s,f j) i=∑ j∈s,coord (f j) i := map_sum (coordMap i) f s

theorem coord_smul {d : ℕ} (i : Fin (d+1)) (r : ℝ) (x : constrainedPlane d) : coord (r • x) i=r*coord x i := rfl

def projectedAxis {d : ℕ} (i : Fin (d+1)) : constrainedPlane d :=
  ⟨WithLp.toLp 2 (fun j => (if i=j then (1:ℝ) else 0)-1/((d+1:ℕ):ℝ)),by
    change (∑ j : Fin (d+1), ((if i=j then (1:ℝ) else 0)-1/((d+1:ℕ):ℝ)))=0
    rw [Finset.sum_sub_distrib]
    simp [nsmul_eq_mul]
    field_simp
    norm_num⟩

theorem projected_coord {d : ℕ} (i j : Fin (d+1)) :
    coord (projectedAxis i) j=(if i=j then 1 else 0)-1/((d+1:ℕ):ℝ) := rfl

theorem cube_in_axes (d : ℕ) :
    (tangentCube (d:=d))=fun x => ∑ i,coord x i^3 • projectedAxis i := by
  funext x
  apply Subtype.ext
  ext j
  change coord (tangentCube x) j=coord (∑ i,coord x i^3 • projectedAxis i) j
  simp only [coord_tangentCube,coord_finset_sum,coord_smul,projected_coord,mul_sub,
    mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,←Finset.sum_mul]
  simp [meanCube,div_eq_mul_inv]

def cubeJacobian {d : ℕ} (x : constrainedPlane d) : constrainedPlane d →L[ℝ] constrainedPlane d :=
  ∑ i,((3*coord x i^2) • coordMap i).smulRight (projectedAxis i)

theorem cube_hasFDerivAt {d : ℕ} (x : constrainedPlane d) : HasFDerivAt tangentCube (cubeJacobian x) x := by
  rw [cube_in_axes d]
  apply HasFDerivAt.fun_sum
  intro i _
  have h := (((coordMap i).hasFDerivAt (x:=x)).pow 3).smul_const (projectedAxis i)
  simpa [nsmul_eq_mul] using h

def divergence {d : ℕ} (F : constrainedPlane d → constrainedPlane d) (x : constrainedPlane d) : ℝ :=
  LinearMap.trace ℝ (constrainedPlane d) (fderiv ℝ F x).toLinearMap

theorem rank_trace {d : ℕ} (f : constrainedPlane d →L[ℝ] ℝ) (z : constrainedPlane d) :
    LinearMap.trace ℝ (constrainedPlane d) (f.smulRight z).toLinearMap=f z := by
  exact LinearMap.trace_smulRight f.toLinearMap z

theorem cube_divergence {d : ℕ} (x : constrainedPlane d) :
    divergence tangentCube x=3*(1-1/((d+1:ℕ):ℝ))*quadratic x := by
  rw [divergence,(cube_hasFDerivAt x).fderiv,cubeJacobian,ContinuousLinearMap.toLinearMap_sum,map_sum]
  simp only [rank_trace,smul_apply,smul_eq_mul,coordMap_apply,projected_coord,ite_true,eq_self]
  unfold quadratic
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end LinIsing.UISDC.Fourth
