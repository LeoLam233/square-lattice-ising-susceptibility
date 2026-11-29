import IsingCommon.UISDCLocalFourthBallFlux

/-! Homogeneity of the actual polynomial moment field and its Fréchet
divergence before integrating radially on H0. -/
namespace LinIsing.UISDC.Fourth
noncomputable section
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped BigOperators

theorem P4_smul {d : ℕ} (r : ℝ) (x : constrainedPlane d) : P4 (r • x)=r^4*P4 x := by
  change (∑ i,coord (r • x) i^4)=r^4*∑ i,coord x i^4
  simp only [coord_smul,mul_pow,Finset.mul_sum]

theorem tangentCube_smul {d : ℕ} (r : ℝ) (x : constrainedPlane d) : tangentCube (r • x)=r^3 • tangentCube x := by
  rw [cube_in_axes d]
  simp only [coord_smul,mul_pow,Finset.smul_sum,smul_smul]

def divDegree (d q : ℕ) : ℕ := 4*q+2*(d+1).choose 2+2

theorem momentField_homogeneous {d : ℕ} (q : ℕ) (r : ℝ) (x : constrainedPlane d) :
    momentField q (r • x)=r^(divDegree d q+1) • momentField q x := by
  unfold momentField weightedCube
  rw [P4_smul,planeVandermonde_scaling,tangentCube_smul,mul_pow]
  simp only [smul_smul,divDegree,pow_add,pow_mul]
  congr 1
  ring

theorem homogeneous_fderiv {d e : ℕ} {F : constrainedPlane d → constrainedPlane d}
    (hf : Differentiable ℝ F) (hom : ∀ r : ℝ,0<r → ∀ x,F (r • x)=r^(e+1) • F x)
    {r : ℝ} (hr : 0<r) (x : constrainedPlane d) :
    fderiv ℝ F (r • x)=r^e • fderiv ℝ F x := by
  let A := ContinuousLinearMap.id ℝ (constrainedPlane d)
  have hin : HasFDerivAt (fun y : constrainedPlane d => r • y) (r • A) x :=
    (hasFDerivAt_id x).const_smul r
  have hleft := (hf (r • x)).hasFDerivAt.comp x hin
  have hright := (hf x).hasFDerivAt.const_smul (r^(e+1))
  have he : (F ∘ (fun y : constrainedPlane d => r • y)) = (fun y => r^(e+1) • F y) := funext (hom r hr)
  rw [he] at hleft
  have heq := hleft.unique hright
  apply ContinuousLinearMap.ext
  intro v
  have hh := congrArg (fun L : constrainedPlane d →L[ℝ] constrainedPlane d => L v) heq
  change fderiv ℝ F (r • x) (r • v)=r^(e+1) • fderiv ℝ F x v at hh
  rw [map_smul,pow_succ',mul_smul] at hh
  exact smul_right_injective _ hr.ne' hh

theorem moment_divergence_homogeneous {d : ℕ} (q : ℕ) {r : ℝ} (hr : 0<r) (x : constrainedPlane d) :
    divergence (momentField q) (r • x)=r^(divDegree d q)*divergence (momentField q) x := by
  unfold divergence
  rw [homogeneous_fderiv ((smooth_momentField d q (k:=1)).differentiable one_ne_zero)
    (fun t _ y => momentField_homogeneous q t y) hr x,ContinuousLinearMap.toLinearMap_smul,map_smul]
  rfl

theorem moment_flux_homogeneous {d : ℕ} (q : ℕ) (r : ℝ) (x : constrainedPlane d) :
    inner ℝ (r • x) (momentField q (r • x))=r^(divDegree d q+2)*inner ℝ x (momentField q x) := by
  rw [momentField_homogeneous,inner_smul_left x (r^(divDegree d q+1) • momentField q x) r,
    inner_smul_right x (momentField q x) (r^(divDegree d q+1))]
  simp only [conj_trivial,pow_succ]
  ring

end
end LinIsing.UISDC.Fourth
