import IsingCommon.UISDCLocalFourthField

/-! The complete triangular logarithmic factor is evaluated without
cancelling a squared difference, so the identity holds on diagonals. -/
namespace LinIsing.UISDC.Fourth
noncomputable section
open IsingBulk.AnisoF002.NegativeHT.Angular
open IsingBulk.AnisoF002.Isotropic
open scoped BigOperators

theorem twice_upper_triangle {n : ℕ} (F : Fin n → Fin n → ℝ) (hs : ∀ i j,F i j=F j i) :
    2*(∑ e∈indexPairs n, F e.1 e.2)=(∑ i,∑ j,F i j)-∑ i,F i i := by
  classical
  let t := fun i j : Fin n => if i<j then F i j else 0
  have hp (i j : Fin n) : F i j=t i j+t j i+(if i=j then F i i else 0) := by
    rcases lt_trichotomy i j with hj|rfl|hi
    · simp [t,hj,not_lt_of_gt hj,ne_of_lt hj]
    · simp [t]
    · simp [t,hi,not_lt_of_gt hi,ne_of_gt hi,hs i j]
  have ht : (∑ e∈indexPairs n,F e.1 e.2)=∑ i,∑ j,t i j := by
    simp only [indexPairs,Finset.sum_filter,Finset.sum_product,t]
  have ht' : (∑ i,∑ j,t j i)=∑ i,∑ j,t i j := Finset.sum_comm
  have ht'' : (∑ i,∑ j,F i j)=(∑ i,∑ j,t i j)+(∑ i,∑ j,t j i)+∑ i,F i i := by
    calc
      _ = ∑ i,∑ j,(t i j+t j i+(if i=j then F i i else 0)) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hp i j))
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [ht,ht'',ht']
  ring

theorem pair_derivative_sum {d : ℕ} (x : constrainedPlane d) :
    (∑ e∈indexPairs (d+1), pairDerivative x e)=(2*((d+1:ℕ):ℝ)-3)*quadratic x := by
  let F := fun i j => coord x i^2+coord x i*coord x j+coord x j^2
  have hs : (∑ j,coord x j)=0 := constrained_sum x
  have hrow (i) : (∑ j,F i j)=((d+1:ℕ):ℝ)*coord x i^2+quadratic x := by
    simp only [F,quadratic,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,←Finset.mul_sum,hs,mul_zero,add_zero]
  have htotal : (∑ i,∑ j,F i j)=2*((d+1:ℕ):ℝ)*quadratic x := by
    simp only [hrow,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    unfold quadratic
    ring
  have hdiag : (∑ i,F i i)=3*quadratic x := by
    unfold quadratic
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by dsimp [F];ring)
  have h := twice_upper_triangle F (fun i j => by dsimp [F];ring)
  change (∑ e∈indexPairs (d+1),2*F e.1 e.2)=_
  rw [←Finset.mul_sum,h,htotal,hdiag]
  ring

theorem vandermonde_tangent_exact {d : ℕ} (x : constrainedPlane d) :
    HasDerivAt (fun t : ℝ => planeVandermonde (x+t • tangentCube x))
      (planeVandermonde x*((2*((d+1:ℕ):ℝ)-3)*quadratic x)) 0 := by
  simpa only [pair_derivative_sum] using vandermonde_along_tangent x

theorem quartic_tangent_derivative {d : ℕ} (x : constrainedPlane d) :
    HasDerivAt (fun t : ℝ => P4 (x+t • tangentCube x))
      (4*(∑ i,coord x i^6) - 4*(∑ i,coord x i^3)^2/((d+1:ℕ):ℝ)) 0 := by
  have h (i : Fin (d+1)) : HasDerivAt (fun t : ℝ => coord (x+t • tangentCube x) i^4)
      (4*coord x i^3*(coord x i^3-meanCube x)) 0 := by
    have hline : HasDerivAt (fun t : ℝ => coord x i+t*coord (tangentCube x) i) (coord (tangentCube x) i) 0 :=
      by simpa using ((hasDerivAt_id (0:ℝ)).mul_const (coord (tangentCube x) i)).const_add (coord x i)
    simpa [Pi.pow_def,coord_line,coord_tangentCube] using hline.pow 4
  have hsum := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => h i)
  change HasDerivAt (fun t : ℝ => ∑ i, coord (x+t • tangentCube x) i^4) _ 0
  apply hsum.congr_deriv
  rw [Finset.sum_congr rfl (fun i (_ : i∈(Finset.univ : Finset (Fin (d+1)))) =>
    show 4*coord x i^3*(coord x i^3-meanCube x)=4*coord x i^6-coord x i^3*(4*meanCube x) by ring)]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul]
  unfold meanCube
  ring

theorem sphere_quartic_tangent_upper {d : ℕ} (θ : AngularSphere d) :
    deriv (fun t : ℝ => P4 (θ.val+t • tangentCube θ.val)) 0 ≤ 4*P4 θ.val := by
  rw [(quartic_tangent_derivative θ.val).deriv]
  have hs : (∑ i,coord θ.val i^6)≤P4 θ.val := by
    apply Finset.sum_le_sum
    intro i _
    have h : coord θ.val i^2≤1 := by
      rw [←quadratic_sphere θ]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ((θ.val:Ambient d) j)) (Finset.mem_univ i)
    change coord θ.val i^6≤coord θ.val i^4
    calc
      _ = coord θ.val i^4*coord θ.val i^2 := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left h (by positivity : 0≤coord θ.val i^4)
  have hnon : 0≤4*(∑ i,coord θ.val i^3)^2/((d+1:ℕ):ℝ) := by positivity
  linarith

end
end LinIsing.UISDC.Fourth
