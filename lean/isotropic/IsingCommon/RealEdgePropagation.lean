import IsingCommon.RealEdgeLimit
import IsingCommon.RealCutEdge

/-! Saturation propagates to arbitrary displacements by deleting one
positive edge. Neither equality of whole Gibbs measures nor a general
classification theorem is needed. -/
namespace LinIsing.UISDC.RealSpin.Edges
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory
open scoped BigOperators Topology

variable {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]

def strength (x y : ℝ) (d : Λ) := if d = east then x else y

theorem erase_bond (d : W) :
    Positive (fun σ => dir d σ - twoAt 0 d σ) := by
  have e : (fun σ => dir d σ - twoAt 0 d σ) =
      fun σ => ∑ i ∈ Finset.univ.erase 0, bond d i σ := by
    funext σ
    rw [dir, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    simp [bond,twoAt]
  rw [e]
  exact Positive.sum _ _ (fun i _ => bond_pos _ i)

theorem positive_cut (φ : Λ →+ W) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {d : Λ} (hd : direction d) :
    Positive (cut (periodic φ x y) (twoAt 0 (φ d)) (strength x y d)) := by
  rcases hd with rfl | rfl
  · have h := ((Positive.const hx).mul (erase_bond (φ east))).add
      ((Positive.const hy).mul (dir_pos (φ north)))
    convert h using 1
    funext σ
    simp only [strength, cut, periodic,ite_true]
    ring
  · have h := ((Positive.const hx).mul (dir_pos (φ east))).add
      ((Positive.const hy).mul (erase_bond (φ north)))
    have hn : north ≠ east := by simp [north,east]
    convert h using 1
    funext σ
    simp only [strength, cut, periodic,ite_eq_right hn]
    ring

omit [AddCommGroup W] [Fintype W] [DecidableEq W] in
theorem twoAt_pm (a b : W) (σ : W → Bool) : twoAt a b σ = 1 ∨ twoAt a b σ = -1 := by
  cases ha : σ a <;> cases hb : σ b <;> simp [twoAt,sgn,ha,hb]

omit [AddCommGroup W] [Fintype W] [DecidableEq W] in
theorem multiply_twoAt (a b c : W) :
    (fun σ => twoAt b c σ * twoAt a b σ) = twoAt a c := by
  funext σ
  have h : sgn σ b ^ 2 = 1 := by simp [sgn]
  unfold twoAt
  linear_combination (sgn σ a * sgn σ c) * h

theorem periodic_twoAt (x y : ℝ) (i j : Λ) (w l : ℕ) :
    avg (periodic (reduce w l) x y) (twoAt (reduce w l i) (reduce w l j)) =
      periodicPair x y (j-i) w l := by
  rw [avg_twoAt, periodic_eq, map_sub]
  rfl

theorem cut_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {d : Λ} (hd : direction d) (v : Λ) (R : ℕ)
    (hd' : d ∈ squareBox R) (hv : v+d ∈ squareBox R) :
    let J := strength x y d
    ∀ᶠ w : ℕ in atTop, ∀ᶠ l : ℕ in atTop,
      (alpha J * periodicPair x y v w l - beta J * periodicPair x y (v+d) w l) *
       (alpha J - beta J * atPlus x y (squareBox R) 0 d) ≤
      (alpha J * atPlus x y (squareBox R) d (v+d) - beta J * atPlus x y (squareBox R) 0 (v+d)) *
       (alpha J - beta J * periodicPair x y d w l) := by
  let D := squareBox R
  filter_upwards [eventual_collar D] with w hw
  filter_upwards [hw] with l hl
  let φ := reduce w l
  let S := outside (incl D φ (hl.mono (inside_collar D)))
  have g := cut_comparison (periodic φ x y) (twoAt 0 (φ d)) (twoAt (φ d) (φ (v+d))) S
    (strength x y d) (twoAt_pm _ _) (positive_cut φ hx.le hy.le hd) (twoAt_pos _ _)
  rw [multiply_twoAt] at g
  have ho := inside_collar D (square_origin R)
  have ha := inside_collar D hd'
  have hb := inside_collar D hv
  have e (i j : Λ) : avg (periodic φ x y) (twoAt (φ i) (φ j)) =
      periodicPair x y (j-i) w l := periodic_twoAt x y i j w l
  have e' {i j : Λ} (hi : i ∈ collar D) (hj : j ∈ collar D) :
      tilted (periodic φ x y) (pin S) (twoAt (φ i) (φ j)) = atPlus x y D i j :=
    pinned_twoAt D φ hl x y hi hj
  have h₁ := e 0 d
  have h₂ := e 0 (v+d)
  have h₃ := e d (v+d)
  have h₄ := e' ho ha
  have h₅ := e' ho hb
  simp only [map_zero,sub_zero,add_sub_cancel_right] at h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,h₄,h₅,e' ha hb] at g
  exact g

end
end LinIsing.UISDC.RealSpin.Edges
