import IsingCommon.RealCouplings
import IsingCommon.RealTransferEntries

/-! Matrix entries of the physical transfer are the ferromagnetic row
weights divided by the common positive normalization. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR
open scoped Matrix BigOperators
variable {n : ℕ} {x : ℝ}

def value (σ : Row (Fin n)) (j : Fin n) : ℝ := if σ j then 1 else -1
def verticalSum (σ : Row (Fin n)) := ∑ i, value σ i * value σ (finRotate n i)
def betweenSum (σ τ : Row (Fin n)) := ∑ i, value σ i * value τ i
def rowEnergy (x y : ℝ) (σ τ : Row (Fin n)) :=
  x * betweenSum σ τ + y/2 * (verticalSum σ+verticalSum τ)
def realEntry (x y : ℝ) (σ τ : Row (Fin n)) :=
  Real.exp (rowEnergy x y σ τ) / (normX x)^n

theorem entry_pos (hx : 0 < x) (y : ℝ) (σ τ : Row (Fin n)) :
    0 < realEntry x y σ τ := div_pos (Real.exp_pos _) (pow_pos (normX_pos hx) _)

theorem value_cast (σ : Row (Fin n)) (j : Fin n) : (value σ j:ℂ) = spin j σ := by
  cases e : σ j <;> simp [value,spin,e]

theorem couple_pair (hx : 0 < x) (σ τ : Row (Fin n)) (i : Fin n) :
    pairFactor (coupleX x hx).u (coupleX x hx).v σ τ i =
      ((Real.exp (x*(value σ i * value τ i)) / normX x:ℝ):ℂ) := by
  cases e : σ i <;> cases d : τ i <;> simp [coupleX,realBoost,pairFactor,value,e,d]

theorem couple_edge (y : ℝ) (σ : Row (Fin n)) (i : Fin n) :
    (coupleY y).u + (coupleY y).v * edgeValue σ i =
      (Real.exp (y/2*(value σ i * value σ (finRotate n i))) : ℂ) := by
  rw [edgeValue,←value_cast,←value_cast,coupleY,realBoost]
  dsimp only
  rw [←Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_add]
  congr 1
  cases e : σ i <;> cases d : σ (finRotate n i) <;>
    simp only [value,e,d,ite_true,Bool.false_eq_true,ite_false,mul_neg,mul_one,
      neg_neg,Real.cosh_eq,Real.sinh_eq] <;> ring

theorem couple_side (y : ℝ) (σ : Row (Fin n)) :
    sideValue (coupleY y) σ = (Real.exp (y/2 * verticalSum σ):ℂ) := by
  simp only [sideValue,couple_edge,verticalSum,Finset.mul_sum,Real.exp_sum,Complex.ofReal_prod]

theorem couple_between (hx : 0 < x) (σ τ : Row (Fin n)) :
    (∏ i,pairFactor (coupleX x hx).u (coupleX x hx).v σ τ i) =
      ((Real.exp (x * betweenSum σ τ) / (normX x)^n : ℝ):ℂ) := by
  simp only [couple_pair,betweenSum,Finset.mul_sum,Real.exp_sum,Complex.ofReal_prod,
    Complex.ofReal_div,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Complex.ofReal_pow]

theorem entry (hx : 0 < x) (y : ℝ) (σ τ : Row (Fin n)) :
    physical (coupleX x hx) (coupleY y) n σ τ = (realEntry x y σ τ:ℂ) := by
  rw [physical_entry,couple_side,couple_side,couple_between,realEntry,rowEnergy,
    mul_add (y/2),Real.exp_add,Real.exp_add,←Complex.ofReal_mul,←Complex.ofReal_mul]
  congr 1
  ring

end
end LinIsing.UISDC.RealSpin.Spin
