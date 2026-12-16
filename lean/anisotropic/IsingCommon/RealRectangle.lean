import IsingCommon.RealCycleRatio
import IsingCommon.RealEdgePropagation

/-! Identify the cycle partition and its marked trace with the exact
even-by-even ZMod rectangle in the manuscript. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR Matching RealPlane Graph Edges
open scoped Matrix BigOperators

abbrev len (w : ℕ) := 2*w+4
def idx (w : ℕ) (i : Side w) : Fin (len w) := i

theorem idx_add (w : ℕ) (i : Side w) : idx w (i+1) = finRotate _ (idx w i) := by
  rw [finRotate_apply]
  rfl

theorem idx_cast_val (w : ℕ) (i : Side w) : (idx w i).val = i.val := rfl

theorem idx_small (w d : ℕ) (h : d < len w) : idx w (d:Side w) = ⟨d,h⟩ := by
  ext
  exact ZMod.val_natCast_of_lt h

def rows (w l : ℕ) : (Rectangle w l → Bool) ≃ (Fin (len l) → Row (Fin (len w))) :=
  Equiv.curry (Side l) (Side w) Bool

theorem rectangle_energy (x y : ℝ) (w l : ℕ) (σ : Rectangle w l → Bool) :
    cycleEnergy x y (rows w l σ) = periodic (reduce w l) x y σ := by
  rw [cycleEnergy_eq]
  simp only [verticalSum,betweenSum,Edges.periodic,dir,bond,reduce,east,north,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk,Prod.add_def,Int.cast_one,Int.cast_zero,add_zero,
    Fintype.sum_prod_type,finRotate_apply]
  rfl

theorem rectangle_pair (x y : ℝ) (v : ℤ × ℤ) (w l : ℕ) :
    periodicPair x y v w l = cyclePair x y (idx l (v.1:Side l)) (idx w (v.2:Side w)) := by
  rw [periodic_eq,Two.avg_eq,cyclePair,←Equiv.sum_comp (rows w l)
    (fun σ => Real.exp (cycleEnergy x y σ) * value (σ 0) 0 *
      value (σ (idx l (v.1:Side l))) (idx w (v.2:Side w))),
    ←Equiv.sum_comp (rows w l) (fun σ => Real.exp (cycleEnergy x y σ))]
  simp only [Two.numerator,Two.partition,rectangle_energy,mul_assoc]
  rfl

theorem periodic_neg (x y : ℝ) (v : ℤ × ℤ) (w l : ℕ) :
    periodicPair x y (-v) w l = periodicPair x y v w l := by
  have h := periodic_twoAt x y v 0 w l
  rw [zero_sub,map_zero] at h
  have f : twoAt (reduce w l v) 0 = twoAt 0 (reduce w l v) := by
    funext σ; unfold twoAt; ring
  rw [←h,f,periodic_eq]
  rfl

theorem rectangle_trace {x y : ℝ} {w : ℕ} (g : Grid (len w) x y anti) (a : ℕ) (b : ℤ)
    (l : ℕ) (ha : a < len l) :
    (periodicPair x y (a,b) w l:ℂ) =
      tracePair g.scaled (len l) a (idx w (b:Side w)) := by
  rw [rectangle_pair]
  simp only [Int.cast_natCast,idx_small _ _ ha]
  exact (g.cycle_pair ⟨a,ha⟩ _).symm

end
end LinIsing.UISDC.RealSpin.Spin
