import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! The actual interpolating polynomial and evaluation at zero, for both lists of centres. -/
namespace AppendixB.Semantics
noncomputable section
open Polynomial Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000

def x (m : ℕ) : ℂ := (m:ℂ)⁻¹
def interpolant (s : Finset ℕ) (f : ℕ→ℂ) := Lagrange.interpolate s x f
def intercept (s : Finset ℕ) (f : ℕ→ℂ) := eval 0 (interpolant s f)

theorem interpolation (s : Finset ℕ) (f : ℕ→ℂ) :
    (interpolant s f).degree < s.card ∧ ∀ m∈s,eval (x m) (interpolant s f)=f m := by
  have hi : Set.InjOn x (s:Set ℕ) := by
    intro a _ b _ he
    unfold x at he
    exact_mod_cast inv_injective he
  exact ⟨Lagrange.degree_interpolate_lt f hi, fun _ hm=>Lagrange.eval_interpolate_at_node f hi hm⟩

theorem at_zero (s : Finset ℕ) (f : ℕ→ℂ) :
    intercept s f=∑ i ∈ s, f i * (∏ j ∈ s.erase i, (x i-x j)⁻¹ * (-x j)) := by
  simp only [intercept,interpolant,Lagrange.interpolate_apply,eval_finsetSum,
    eval_mul,eval_C,Lagrange.basis,eval_prod,Lagrange.basisDivisor,eval_sub,eval_X,zero_sub]

def nodes5 : Finset ℕ := {950,1050,1150,1250,1350,1450}

theorem intercept5 (f : ℕ → ℂ) :
    intercept nodes5 f = ((-1)*950^5*f 950 +
      (5)*1050^5*f 1050 +
      (-10)*1150^5*f 1150 +
      (10)*1250^5*f 1250 +
      (-5)*1350^5*f 1350 +
      (1)*1450^5*f 1450) / (100^5*120) := by
  rw [at_zero]
  norm_num [nodes5,x,erase_insert,erase_insert_of_ne]
  ring

def nodes6 : Finset ℕ := {850,950,1050,1150,1250,1350,1450}

theorem intercept6 (f : ℕ → ℂ) :
    intercept nodes6 f = ((1)*850^6*f 850 +
      (-6)*950^6*f 950 +
      (15)*1050^6*f 1050 +
      (-20)*1150^6*f 1150 +
      (15)*1250^6*f 1250 +
      (-6)*1350^6*f 1350 +
      (1)*1450^6*f 1450) / (100^6*720) := by
  rw [at_zero]
  norm_num [nodes6,x,erase_insert,erase_insert_of_ne]
  ring

end
end AppendixB.Semantics
