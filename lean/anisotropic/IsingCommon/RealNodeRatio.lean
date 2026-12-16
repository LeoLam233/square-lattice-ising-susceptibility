import IsingCommon.RealCauchyRatio
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import IsingCommon.RealCauchyInterpolation

/-! Transforming one interpolation coefficient between cosine and
dispersion nodes. The diagonal removed from the nodal derivative
accounts for the factor 1−rᵢ². -/
namespace LinIsing.UISDC.RealSpin.Cauchy
noncomputable section
open Finset
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {d : ℝ} {x y u v : ι → ℝ}

omit [DecidableEq ι] in
theorem value_slope (hd : d ≠ 0) (hx : ∀ i,x i ≠ 0) (hy : ∀ j,y j ≠ 0)
    (h : ∀ i j,slope d (x i) (y j) (u i) (v j)) (i : ι) :
    value u v i * ((d*x i)^Fintype.card ι * ∏ j,y j) = value x y i * rev y (x i) := by
  have a (j : ι) : (u i-v j)*(d*x i*y j) = (x i-y j)*(1-x i*y j) :=
    (eq_div_iff (mul_ne_zero (mul_ne_zero hd (hx _)) (hy _))).mp (h i j)
  have e := Finset.prod_congr (s₁:=univ) (s₂:=univ) rfl (fun j _ => a j)
  simp only [Finset.prod_mul_distrib,Finset.prod_const,card_univ] at e
  rw [mul_pow]
  exact e

theorem node_slope (hd : d ≠ 0) (hx : ∀ i,x i ≠ 0)
    (h : ∀ i j,slope d (x i) (x j) (u i) (u j)) (i : ι) :
    node u i * ((d*x i)^Fintype.card ι * ∏ j,x j) * (1-x i^2) =
      node x i * rev x (x i) * (d*x i^2) := by
  have a (j : ι) : (u i-u j)*(d*x i*x j) = (x i-x j)*(1-x i*x j) :=
    (eq_div_iff (mul_ne_zero (mul_ne_zero hd (hx _)) (hx _))).mp (h i j)
  have e := Finset.prod_congr (s₁:=univ.erase i) (s₂:=univ.erase i) rfl (fun j _ => a j)
  have p : (d*x i)^Fintype.card ι * ∏ j,x j =
      (d*x i*x i) * ∏ j ∈ univ.erase i,d*x i*x j := by
    rw [show d*x i*x i * ∏ j ∈ univ.erase i,d*x i*x j =
      ∏ j,d*x i*x j from Finset.mul_prod_erase _ (fun j => d*x i*x j) (mem_univ i)]
    simp only [Finset.prod_mul_distrib,Finset.prod_const,card_univ,mul_pow]
  have z : rev x (x i) = (1-x i*x i)*∏ j ∈ univ.erase i,(1-x i*x j) :=
    (Finset.mul_prod_erase _ _ (mem_univ i)).symm
  rw [node,p,mul_left_comm _ (d*x i*x i),←Finset.prod_mul_distrib,e,z,
    Finset.prod_mul_distrib,node]
  ring

theorem node_ne (hu : Function.Injective u) (i : ι) : node u i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hj => sub_ne_zero.mpr (hu.ne (mem_erase.mp hj).1.symm)

theorem node_ratio (hd : d ≠ 0) (hx : ∀ i,x i ≠ 0) (hy : ∀ j,y j ≠ 0)
    (hi : Function.Injective x) (hu : Function.Injective u)
    (h : ∀ i j,slope d (x i) (x j) (u i) (u j))
    (k : ∀ i j,slope d (x i) (y j) (u i) (v j))
    (hr : ∀ i j,1-x i*x j ≠ 0) (ht : ∀ i j,1-x i*y j ≠ 0) (i : ι) :
    value x y i / node x i =
      value u v i / node u i * (d*x i^2/(1-x i^2)) * ((∏ j,y j)/(∏ j,x j)) *
        (rev x (x i)/rev y (x i)) := by
  have a := value_slope hd hx hy k i
  have b := node_slope hd hx h i
  have r : rev y (x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => ht i j)
  have p : (∏ j,x j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hx j)
  have e : 1-x i^2 ≠ 0 := by rw [_root_.sq];exact hr i i
  have v' := node_ne hi i
  have u' := node_ne hu i
  field_simp
  linear_combination -node u i * (∏ j,x j) * (1-x i^2) * a +
    value u v i * (∏ j,y j) * b

end
end LinIsing.UISDC.RealSpin.Cauchy
