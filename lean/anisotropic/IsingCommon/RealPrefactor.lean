import IsingCommon.RealBlockDet

/-! Simplification of the pointwise factors in the two determinants.
The singletons contribute the one additional factor (1−r₀rπ)⁻¹. -/
namespace LinIsing.UISDC.RealSpin
noncomputable section
open Finset
open scoped BigOperators Real

namespace Cauchy
variable {m : ℕ}
def diag (v : Fin m → ℝ) := ∏ i,(1-v i^2)

theorem cross_self (v : Fin m → ℝ) : crossRev v v = diag v * (pairs den v)^2 := by
  induction m with
  | zero => simp [crossRev,diag,pairs]
  | succ m ih =>
    rw [crossRev_step,ih,pairs,diag,diag,Fin.prod_univ_succ,Finset.prod_mul_distrib]
    simp only [den,Function.comp_apply,←_root_.sq,mul_comm (v _) (v 0)]
    ring

theorem cross_swap (u v : Fin m → ℝ) : crossRev u v = crossRev v u := by
  unfold crossRev den
  rw [Finset.prod_comm]
  simp only [mul_comm]

end Cauchy

namespace Curve
variable {m n : ℕ} [NeZero m] [NeZero n] {q : Phase} {x y : ℝ}

theorem pref_pair (h : realPhase q x y) (θ : ℝ) :
    gap x y * pref x y true θ * pref x y false θ * (1-rad x y θ^2) = 1 := by
  have a := pole_top h θ
  have b := pole_bottom h θ
  simp only [pref,endRad]
  field_simp
  linear_combination u_factor h θ

theorem U_endpoint (h : realPhase q x y) {θ : ℝ} (hs : Real.sin θ = 0) :
    U x y θ = 1 := by
  have a := UV_unit h θ
  rw [V,hs,mul_zero,neg_zero,zero_div] at a
  nlinarith [U_pos h θ]

namespace Fan
variable (u : Fan m n)

def diagonalI (x y : ℝ) := ∏ i ∈ univ.erase 0,(1-u.rx x y false i ^ 2)
def diagonalP (x y : ℝ) (i : Fin m) := if i=0 then gap x y else 1-u.rx x y false i ^ 2

theorem pref_zero (h : realPhase q x y) (b : Bool) :
    pref x y b (u.X b 0) = 1 / gap x y := by
  have hs : Real.sin (u.X b 0) = 0 := by cases b <;>simp [X_0]
  rw [pref,U_endpoint h hs,show rad x y (u.X b 0) = endRad x y (!b) from u.rx_zero h b,
    pole,end_mul h,gap,endpoint_mul h.1]

theorem diag_side (h : realPhase q x y) (b : Bool) :
    Cauchy.diag (u.rx x y b) = (1-endRad x y (!b)^2)*u.diagonalI x y := by
  rw [Cauchy.diag,←Finset.mul_prod_erase _ _ (mem_univ (0:Fin m)),u.rx_zero h]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [u.rx_common x y b (mem_erase.mp hi).1]

theorem diag_prod (x y : ℝ) :
    ∏ i, u.diagonalP x y i = gap x y * u.diagonalI x y := by
  rw [←Finset.mul_prod_erase _ _ (mem_univ (0:Fin m)),show u.diagonalP x y 0 = gap x y by
    simp [diagonalP]]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp only [diagonalP,(mem_erase.mp hi).1,ite_false]

theorem point_pref (h : realPhase q x y) (i : Fin m) :
    gap x y * pref x y true (u.X true i) * pref x y false (u.X false i) *
      u.diagonalP x y i = 1 := by
  by_cases a : i=0
  · subst i
    simp only [u.pref_zero h,diagonalP,ite_true]
    have hp := gap_pos h
    field_simp
  · rw [u.X_ne true a,u.X_E]
    simp only [diagonalP,a,ite_false,rx,X_E]
    exact pref_pair h _

theorem two_pref (h : realPhase q x y) :
    u.prefactor x y true * u.prefactor x y false * (gap x y * u.diagonalI x y) *
      Cauchy.diag (u.ry x y) = 1 := by
  have e : ∏ i,gap x y * pref x y true (u.X true i) * pref x y false (u.X false i) *
      u.diagonalP x y i = 1 := Finset.prod_eq_one (fun _ _ => u.point_pref h _)
  have k : ∏ i,gap x y * pref x y true (u.Y i) * pref x y false (u.Y i) *
      (1-u.ry x y i^2) = 1 := Finset.prod_eq_one (fun _ _ => pref_pair h _)
  simp only [Finset.prod_mul_distrib,Finset.prod_const,card_univ,Fintype.card_fin,u.diag_prod] at e k
  simp only [prefactor,Bool.not_false,Bool.not_true,Cauchy.diag]
  have p := congrArg₂ (· * ·) e k
  rw [mul_one] at p
  linear_combination p

def PP (x y : ℝ) := Cauchy.pairs Cauchy.den (u.rx x y true) *
  Cauchy.pairs Cauchy.den (u.rx x y false) * u.diagonalI x y
def PQ (x y : ℝ) := Cauchy.crossRev (u.rx x y true) (u.ry x y) *
  Cauchy.crossRev (u.rx x y false) (u.ry x y)
def QQ (x y : ℝ) := Cauchy.crossRev (u.ry x y) (u.ry x y)

theorem dMat_ratio (h : realPhase q x y) :
    (u.dMat x y).det * (gap x y * u.PP x y * u.QQ x y) = (refMat u.θ u.φ).det * u.PQ x y := by
  have a := u.both_ratio h
  rw [PP,QQ,Cauchy.cross_self]
  change _ = _ * u.PQ x y at a
  linear_combination gap x y * u.diagonalI x y * Cauchy.diag (u.ry x y) * a +
    (refMat u.θ u.φ).det * u.PQ x y * u.two_pref h

end Fan
end Curve
end
end LinIsing.UISDC.RealSpin
