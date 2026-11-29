import IsingCommon.UISDCLocalFourthGeometry

/-! The actual tangential cubic field and directional differentiation
of the Vandermonde on its whole zero-sum plane, including collisions. -/
namespace LinIsing.UISDC.Fourth
noncomputable section
open Set Filter IsingBulk.AnisoF002.NegativeHT.Angular
open IsingBulk.AnisoF002.Isotropic IsingBulk.AnisoF002.RegularTail
open scoped BigOperators

def coord {d : ℕ} (x : constrainedPlane d) (i : Fin (d+1)) : ℝ := (x:Ambient d) i

def quadratic {d : ℕ} (x : constrainedPlane d) : ℝ := ∑ i, coord x i^2

def meanCube {d : ℕ} (x : constrainedPlane d) : ℝ := (∑ i,coord x i^3)/((d+1:ℕ):ℝ)

def tangentCube {d : ℕ} (x : constrainedPlane d) : constrainedPlane d :=
  ⟨WithLp.toLp 2 (fun i => coord x i^3-meanCube x),by
    change (∑ i : Fin (d+1), (coord x i^3-meanCube x))=0
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,meanCube]
    field_simp
    ring⟩

theorem coord_tangentCube {d : ℕ} (x : constrainedPlane d) (i : Fin (d+1)) :
    coord (tangentCube x) i=coord x i^3-meanCube x := rfl

theorem tangent_flux {d : ℕ} (x : constrainedPlane d) : (∑ i, coord x i*coord (tangentCube x) i)=P4 x := by
  simp only [coord_tangentCube,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
  have hs : (∑ i, coord x i)=0 := constrained_sum x
  rw [hs,zero_mul,sub_zero]
  unfold P4 coord
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem coord_line {d : ℕ} (x v : constrainedPlane d) (t : ℝ) (i : Fin (d+1)) :
    coord (x+t • v) i=coord x i+t*coord v i := rfl

theorem product_derivative_scaled {ι : Type*} (S : Finset ι) (f : ι→ℝ→ℝ) (g : ι→ℝ)
    (h : ∀ i∈S,HasDerivAt (f i) (f i 0*g i) 0) :
    HasDerivAt (fun t => ∏ i∈S,f i t) ((∏ i∈S,f i 0)*(∑ i∈S,g i)) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const (0:ℝ) (1:ℝ))
  | @insert i s hi ih =>
    have he := (h i (Finset.mem_insert_self _ _)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    convert he using 1
    ring

def pairDerivative {d : ℕ} (x : constrainedPlane d) (e : Fin (d+1) × Fin (d+1)) : ℝ :=
  2*(coord x e.1^2+coord x e.1*coord x e.2+coord x e.2^2)

theorem vandermonde_along_tangent {d : ℕ} (x : constrainedPlane d) :
    HasDerivAt (fun t : ℝ => planeVandermonde (x+t • tangentCube x))
      (planeVandermonde x*∑ e∈indexPairs (d+1),pairDerivative x e) 0 := by
  let f := fun e : Fin (d+1) × Fin (d+1) => fun t : ℝ =>
    ((coord x e.1+t*coord (tangentCube x) e.1)-(coord x e.2+t*coord (tangentCube x) e.2))^2
  have hd (i : Fin (d+1)) : HasDerivAt (fun t : ℝ => coord x i+t*coord (tangentCube x) i) (coord (tangentCube x) i) 0 :=
    by simpa using ((hasDerivAt_id (0:ℝ)).mul_const (coord (tangentCube x) i)).const_add (coord x i)
  have he (e : Fin (d+1) × Fin (d+1)) : HasDerivAt (f e) (f e 0*pairDerivative x e) 0 := by
    convert ((hd e.1).sub (hd e.2)).pow 2 using 1
    simp [f,pairDerivative,coord_tangentCube]
    ring
  have h := product_derivative_scaled (indexPairs (d+1)) f (pairDerivative x) (fun e _ => he e)
  have Hfun : (fun t : ℝ => planeVandermonde (x+t • tangentCube x))=(fun t => ∏ e∈indexPairs (d+1),f e t) := by
    funext t
    unfold planeVandermonde vandermondeSquared
    apply Finset.prod_congr rfl
    intro e _
    change (coord (x+t • tangentCube x) e.1-coord (x+t • tangentCube x) e.2)^2=_
    rw [coord_line,coord_line]
  have Hprod : (∏ e∈indexPairs (d+1), f e 0)=planeVandermonde x := by
    simp only [f,planeVandermonde,vandermondeSquared,coord,zero_mul,add_zero]
  rw [Hfun,←Hprod]
  exact h

end
end LinIsing.UISDC.Fourth
