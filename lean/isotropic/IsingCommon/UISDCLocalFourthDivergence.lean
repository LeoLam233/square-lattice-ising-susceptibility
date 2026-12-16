import IsingCommon.UISDCLocalFourthTrace

/-! Weighted divergence, physical Vandermonde, and exact flux on
the unit sphere, manuscript 2419–2433. -/
namespace LinIsing.UISDC.Fourth
noncomputable section
open IsingBulk.AnisoF002.NegativeHT.Angular
open IsingBulk.AnisoF002.Isotropic IsingBulk.AnisoF002.RegularTail
open scoped BigOperators RealInnerProductSpace

@[fun_prop] theorem smooth_coordinate {d : ℕ} (i : Fin (d+1)) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : constrainedPlane d => coord x i) := (coordMap i).contDiff

@[fun_prop] theorem smooth_P4 (d : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (P4 (d:=d)) := by
  change ContDiff ℝ k (fun x : constrainedPlane d => ∑ i,coord x i^4)
  fun_prop

@[fun_prop] theorem smooth_vandermonde (d : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (planeVandermonde (d:=d)) := by
  change ContDiff ℝ k (fun x : constrainedPlane d => ∏ e∈indexPairs (d+1),(coord x e.1-coord x e.2)^2)
  fun_prop

@[fun_prop] theorem smooth_cube (d : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (tangentCube (d:=d)) := by
  rw [cube_in_axes d]
  fun_prop

theorem divergence_smul {d : ℕ} {f : constrainedPlane d → ℝ} {V : constrainedPlane d → constrainedPlane d}
    {x : constrainedPlane d} (hf : DifferentiableAt ℝ f x) (hV : DifferentiableAt ℝ V x) :
    divergence (fun y => f y • V y) x=f x*divergence V x+fderiv ℝ f x (V x) := by
  rw [divergence,fderiv_fun_smul hf hV,ContinuousLinearMap.toLinearMap_add,map_add,
    ContinuousLinearMap.toLinearMap_smul,map_smul,rank_trace]
  rfl

theorem fderiv_along {d : ℕ} {f : constrainedPlane d → ℝ} {x v : constrainedPlane d} {s : ℝ}
    (hf : DifferentiableAt ℝ f x) (h : HasDerivAt (fun t : ℝ => f (x+t • v)) s 0) : fderiv ℝ f x v=s := by
  exact ((hf.hasFDerivAt.hasLineDerivAt v) : HasDerivAt _ _ _).unique h

def weightedCube {d : ℕ} (x : constrainedPlane d) : constrainedPlane d := planeVandermonde x • tangentCube x

def momentField {d : ℕ} (q : ℕ) (x : constrainedPlane d) : constrainedPlane d := P4 x^q • weightedCube x

@[fun_prop] theorem smooth_weightedCube (d : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (weightedCube (d:=d)) := by
  unfold weightedCube
  fun_prop

@[fun_prop] theorem smooth_momentField (d q : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (momentField (d:=d) q) := by
  unfold momentField
  fun_prop

theorem weighted_divergence {d : ℕ} (x : constrainedPlane d) :
    divergence weightedCube x=(2*((d+1:ℕ):ℝ)-3/((d+1:ℕ):ℝ))*quadratic x*planeVandermonde x := by
  have hv := (smooth_vandermonde d (k:=1)).differentiable (by norm_num) x
  unfold weightedCube
  rw [divergence_smul hv (cube_hasFDerivAt x).differentiableAt,cube_divergence,
    fderiv_along hv (vandermonde_tangent_exact x)]
  ring

theorem flux_inner {d : ℕ} (x : constrainedPlane d) :
    inner ℝ x (tangentCube x)=P4 x := by
  change inner ℝ (x:Ambient d) (tangentCube x:Ambient d)=_
  rw [PiLp.inner_apply]
  simpa only [RCLike.inner_apply, conj_trivial,coord,mul_comm] using tangent_flux x

theorem moment_flux {d : ℕ} (q : ℕ) (x : constrainedPlane d) :
    inner ℝ x (momentField q x)=P4 x^(q+1)*planeVandermonde x := by
  unfold momentField weightedCube
  rw [inner_smul_right x (planeVandermonde x • tangentCube x) (P4 x^q),
    inner_smul_right x (tangentCube x) (planeVandermonde x),flux_inner,pow_succ]
  ring

theorem sphere_divergence_bound {d : ℕ} (q : ℕ) (θ : AngularSphere d) :
    divergence (momentField q) θ.val ≤ (2*((d+1:ℕ):ℝ)-3/((d+1:ℕ):ℝ)+4*q)*
      P4 θ.val^q*planeVandermonde θ.val := by
  let x := θ.val
  have hq : quadratic x=1 := quadratic_sphere θ
  have hp : 0≤P4 x := Finset.sum_nonneg (fun _ _ => by positivity)
  have hV := planeVandermonde_nonneg x
  have hfield := (smooth_weightedCube d (k:=1)).differentiable (by norm_num) x
  have hp' := (smooth_P4 d (k:=1)).differentiable (by norm_num) x
  have hl : fderiv ℝ P4 x (tangentCube x)≤4*P4 x := by
    rw [fderiv_along hp' (quartic_tangent_derivative x)]
    have h := sphere_quartic_tangent_upper θ
    rwa [(quartic_tangent_derivative θ.val).deriv] at h
  have hd : DifferentiableAt ℝ (fun y => P4 y^q) x := (hp'.hasFDerivAt.pow q).differentiableAt
  unfold momentField
  rw [divergence_smul hd hfield,weighted_divergence,hq,mul_one,(hp'.hasFDerivAt.pow q).fderiv]
  simp only [weightedCube,map_smul,smul_apply,smul_eq_mul,nsmul_eq_mul]
  cases q with
  | zero => simp [x]
  | succ j =>
    simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    have hh := mul_le_mul_of_nonneg_left hl (show 0≤((j:ℝ)+1)*(P4 x)^j*planeVandermonde x by positivity)
    change _ ≤ _ at hh ⊢
    dsimp only [x] at hh
    nlinarith only [hh]

end
end LinIsing.UISDC.Fourth
