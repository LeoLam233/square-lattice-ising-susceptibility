import IsingCommon.UISDCLocalSaddle
import IsingCommon.UISDCLocalNegativeBranch
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-! Declaration-level support for the negative-edge model increment at 2571–2597. Each original mathematical claim, source range and license is recorded in midpoint-reuse-declarations.tsv. -/

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section
open scoped BigOperators

/-- The positive rising product, with an arbitrary real initial argument. -/
def risingProduct (x : ℝ) (a : ℕ) : ℝ :=
  ∏ k ∈ Finset.range a, (x + k)

/-- Exact recurrence, for arbitrary integer shift, rather than a Stirling approximation. -/
theorem gamma_add_nat_eq_risingProduct {x : ℝ} (hx : 0 < x) (a : ℕ) :
    Real.Gamma (x + a) = risingProduct x a * Real.Gamma x := by
  induction a with
  | zero => simp [risingProduct]
  | succ a ih =>
      have hp : 0 < x + a := by positivity
      rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hp.ne', ih]
      simp only [risingProduct, Finset.prod_range_succ]
      ring

/-- Exact Gamma quotient for every positive real base and every integer shift. -/
theorem gamma_ratio_eq_inv_risingProduct {x : ℝ} (hx : 0 < x) (a : ℕ) :
    Real.Gamma x / Real.Gamma (x + a) = (risingProduct x a)⁻¹ := by
  rw [gamma_add_nat_eq_risingProduct hx]
  have hg := (Real.Gamma_pos_of_pos hx).ne'
  field_simp

/-- Exact logarithm of the Gamma quotient. The finite logarithmic sum is
retained at the growing shift used by the saddle selection. -/
theorem log_gamma_ratio_eq_sum {x : ℝ} (hx : 0 < x) (a : ℕ) :
    Real.log (Real.Gamma x / Real.Gamma (x + a)) =
      -∑ k ∈ Finset.range a, Real.log (x + k) := by
  rw [gamma_ratio_eq_inv_risingProduct hx, Real.log_inv]
  congr 1
  exact Real.log_prod (fun k _ => (show 0 < x + k by positivity).ne')

/-- The exact descending-log formula used in (5.28), including its entire
finite correction. It holds for simultaneously growing `a` and `j`. -/
theorem log_gamma_jet_ratio (a j : ℕ) (h : a ≤ j) (hj : 0 < j) :
    Real.log (Real.Gamma ((j : ℝ) + 1 - a) / Real.Gamma ((j : ℝ) + 1)) =
      -(a : ℝ) * Real.log j -
        ∑ m ∈ Finset.range a, Real.log (1 - (m : ℝ) / j) := by
  have hcast : (a : ℝ) ≤ j := by exact_mod_cast h
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hx : 0 < (j : ℝ) + 1 - a := by linarith
  have heq : (j : ℝ) + 1 - a + a = j + 1 := by ring
  have hlog := log_gamma_ratio_eq_sum hx a
  rw [heq] at hlog
  rw [hlog, ← Finset.sum_range_reflect
    (fun k => Real.log ((j : ℝ) + 1 - a + k)) a]
  have hs : (∑ m ∈ Finset.range a,
      Real.log ((j : ℝ) + 1 - a + (a - 1 - m : ℕ))) =
      ∑ m ∈ Finset.range a, (Real.log j + Real.log (1 - (m : ℝ) / j)) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hma : m < a := Finset.mem_range.mp hm
    have hmj : (m : ℝ) < j := by exact_mod_cast (lt_of_lt_of_le hma h)
    have hca : ((a - 1 - m : ℕ) : ℝ) = (a : ℝ) - 1 - m := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hca]
    have he : (j : ℝ) + 1 - a + ((a : ℝ) - 1 - m) =
        j * (1 - (m : ℝ) / j) := by field_simp; ring
    rw [he, Real.log_mul hjr.ne' (by
      have : (m : ℝ) / j < 1 := (div_lt_one hjr).mpr hmj
      linarith)]
  rw [hs, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section
open scoped BigOperators

def cumulative (f : ℕ → ℝ) (a : ℕ) : ℝ := ∑ m ∈ Finset.range a, f m

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section
open scoped BigOperators

def gammaCorrection (a : ℕ) (j : ℝ) : ℝ :=
  cumulative (fun m => -Real.log (1 - (m : ℝ) / j)) a

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section
open scoped BigOperators

def gammaLogRealOrder (a : ℕ) (j : ℝ) : ℝ :=
  -∑ m ∈ Finset.range a, Real.log (j - (m : ℝ))

theorem gammaLogRealOrder_eq_correction (a : ℕ) (j : ℝ) (h : (a : ℝ) < j) :
    gammaLogRealOrder a j = -(a : ℝ) * Real.log j + gammaCorrection a j := by
  have hj : 0 < j := lt_of_le_of_lt (Nat.cast_nonneg a) h
  have he (m : ℕ) (hm : m ∈ Finset.range a) :
      Real.log (j - (m : ℝ)) = Real.log j + Real.log (1 - (m : ℝ) / j) := by
    have hmj : (m : ℝ) < j := lt_trans (by exact_mod_cast Finset.mem_range.mp hm) h
    have hpos : 0 < 1 - (m : ℝ) / j := by linarith [(div_lt_one hj).mpr hmj]
    rw [← Real.log_mul hj.ne' hpos.ne']
    congr 1
    field_simp
  unfold gammaLogRealOrder gammaCorrection cumulative
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_neg_distrib]
  ring

/-- Identification with the exact integer-order Gamma quotient. -/
theorem gammaLogRealOrder_eq_log_gamma (a j : ℕ) (h : a < j) :
    gammaLogRealOrder a j =
      Real.log (Real.Gamma ((j : ℝ) + 1 - a) / Real.Gamma ((j : ℝ) + 1)) := by
  rw [gammaLogRealOrder_eq_correction a j (by exact_mod_cast h),
    log_gamma_jet_ratio a j (Nat.le_of_lt h) (lt_of_le_of_lt (Nat.zero_le a) h)]
  unfold gammaCorrection cumulative
  rw [Finset.sum_neg_distrib]
  ring

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section
open scoped BigOperators

def alpha (n : ℕ) : ℕ := (n * n - 1) / 2

def tau (n : ℕ) : ℝ := 1 - Real.cos (Real.pi / n)

def factorialProduct (n : ℕ) : ℝ :=
  ∏ r ∈ Finset.range n, (r.factorial : ℝ) / 2 ^ r

def hessianFactor (Bn : ℂ) (b s : ℝ) (n : ℕ) : ℂ :=
  (Real.cos (Real.pi / n) : ℂ) -
    Bn * b / (s : ℂ)^2 * (Real.sin (Real.pi / n) : ℂ)^2

/-- Exact complex coefficient (5.24). `rootBn` is the physical value of
`√B(τₙ)`; its branch and square identity are proved in the physical chart. -/
def model (Bn rootBn hn : ℂ) (s : ℝ) (n j : ℕ) : ℂ :=
  -(Real.rpow 2 (2 - (alpha n : ℝ)) : ℂ) * (Bn ^ alpha n / rootBn) *
    (factorialProduct n : ℂ) * (Real.rpow n ((alpha n : ℝ) - 3 / 2) : ℂ) /
    ((Real.rpow Real.pi (((n : ℝ) - 1) / 2) : ℂ) * (s : ℂ) ^ (2 * alpha n)) *
    hn ^ (-(alpha n : ℤ)) * (tau n : ℂ) ^ ((alpha n : ℤ) - j - 1) *
    (Real.Gamma ((j : ℝ) + 1 - alpha n) / Real.Gamma ((j : ℝ) + 1) : ℝ)

theorem factorialProduct_pos (n : ℕ) : 0 < factorialProduct n := by
  apply Finset.prod_pos
  intro r _
  exact div_pos (by positivity) (by positivity)

theorem factorialProduct_succ (n : ℕ) :
    factorialProduct (n + 1) = factorialProduct n * (n.factorial : ℝ) / 2 ^ n := by
  simp only [factorialProduct, Finset.prod_range_succ]
  ring

/-- The exact product is never zero, including all finite particle orders. -/
theorem factorialProduct_ne_zero (n : ℕ) : factorialProduct n ≠ 0 :=
  (factorialProduct_pos n).ne'

/-- The Gamma factor of the model is positive throughout its actual beta
convergence range. This does not assert a common phase for `model`. -/
theorem model_gamma_pos (n j : ℕ) (h : alpha n ≤ j) :
    0 < Real.Gamma ((j : ℝ) + 1 - alpha n) / Real.Gamma ((j : ℝ) + 1) := by
  have hc : (alpha n : ℝ) ≤ j := by exact_mod_cast h
  apply div_pos <;> apply Real.Gamma_pos_of_pos <;> linarith [show (0 : ℝ) ≤ j by positivity]

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section

theorem tau_bounds (n : ℕ) (hn : 0 < n) :
    2 / (n : ℝ)^2 ≤ tau n ∧ tau n ≤ Real.pi^2 / (2 * (n : ℝ)^2) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : |Real.pi / n| ≤ Real.pi := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_self Real.pi_pos.le hn1
  have hl := Real.cos_le_one_sub_mul_cos_sq hx
  have hu := Real.one_sub_sq_div_two_le_cos (x := Real.pi / n)
  have hlow : 2 / Real.pi^2 * (Real.pi / n)^2 = 2 / (n : ℝ)^2 := by
    field_simp
  have hhigh : (Real.pi / n)^2 / 2 = Real.pi^2 / (2 * (n : ℝ)^2) := by ring
  rw [hlow] at hl
  rw [hhigh] at hu
  unfold tau
  constructor <;> linarith

theorem tau_pos (n : ℕ) (hn : 0 < n) : 0 < tau n :=
  lt_of_lt_of_le (by positivity) (tau_bounds n hn).1

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section

def modelPrefactor (Bn rootBn hn : ℂ) (s : ℝ) (n : ℕ) : ℂ :=
  -(Real.rpow 2 (2 - (alpha n : ℝ)) : ℂ) * (Bn ^ alpha n / rootBn) *
    (factorialProduct n : ℂ) * (Real.rpow n ((alpha n : ℝ) - 3 / 2) : ℂ) /
    ((Real.rpow Real.pi (((n : ℝ) - 1) / 2) : ℂ) * (s : ℂ) ^ (2 * alpha n)) *
    hn ^ (-(alpha n : ℤ))

/-- Physical branch nonvanishing gives model-prefactor nonvanishing without
any shared-phase or real-positivity assumption on B or the Hessian. -/
theorem modelPrefactor_ne_zero (Bn rootBn hn : ℂ) (s : ℝ) (n : ℕ)
    (hB : Bn ≠ 0) (hroot : rootBn ≠ 0) (hh : hn ≠ 0) (hs : s ≠ 0) (hnpos : 0 < n) :
    modelPrefactor Bn rootBn hn s n ≠ 0 := by
  have hrpow (x y : ℝ) (hx : 0 < x) : (Real.rpow x y : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hx y).ne'
  have hfac : (factorialProduct n : ℂ) ≠ 0 := by exact_mod_cast factorialProduct_ne_zero n
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  unfold modelPrefactor
  apply mul_ne_zero _ (zpow_ne_zero _ hh)
  apply div_ne_zero
  · exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (hrpow _ _ (by norm_num)))
        (div_ne_zero (pow_ne_zero _ hB) hroot)) hfac)
      (hrpow _ _ (by exact_mod_cast hnpos))
  · exact mul_ne_zero (hrpow _ _ Real.pi_pos) (pow_ne_zero _ hs')

def modelOrderConstant (Bn rootBn hn : ℂ) (s : ℝ) (n : ℕ) : ℝ :=
  Real.log ‖modelPrefactor Bn rootBn hn s n‖ + ((alpha n : ℝ) - 1) * Real.log (tau n)

theorem model_factor_order (Bn rootBn hn : ℂ) (s : ℝ) (n j : ℕ) :
    model Bn rootBn hn s n j = modelPrefactor Bn rootBn hn s n *
      (tau n : ℂ) ^ ((alpha n : ℤ) - j - 1) *
      (Real.Gamma ((j : ℝ) + 1 - alpha n) / Real.Gamma ((j : ℝ) + 1) : ℝ) := rfl

/-- Exact logarithmic real-order representation of the complex model norm. -/
theorem log_norm_model_eq (Bn rootBn hn : ℂ) (s : ℝ) (n j : ℕ)
    (hnpos : 0 < n) (hj : alpha n < j)
    (hp : modelPrefactor Bn rootBn hn s n ≠ 0) :
    Real.log ‖model Bn rootBn hn s n j‖ = modelOrderConstant Bn rootBn hn s n -
      (j : ℝ) * Real.log (tau n) + gammaLogRealOrder (alpha n) j := by
  have ht := tau_pos n hnpos
  have hg := model_gamma_pos n j (Nat.le_of_lt hj)
  rw [model_factor_order, norm_mul, norm_mul, norm_zpow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg,
    Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr hp) (zpow_ne_zero _ ht.ne')) hg.ne',
    Real.log_mul (norm_ne_zero_iff.mpr hp) (zpow_ne_zero _ ht.ne'), Real.log_zpow,
    ← gammaLogRealOrder_eq_log_gamma (alpha n) j hj]
  unfold modelOrderConstant
  push_cast
  ring

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section

theorem log_norm_modelPrefactor (Bn rootBn hn : ℂ) (s : ℝ) (n : ℕ)
    (hB : Bn ≠ 0) (hr : rootBn ≠ 0) (hh : hn ≠ 0) (hs : s ≠ 0) (hnpos : 0 < n) :
    Real.log ‖modelPrefactor Bn rootBn hn s n‖ =
      (2 - (alpha n : ℝ)) * Real.log 2 +
      (alpha n : ℝ) * Real.log ‖Bn‖ - Real.log ‖rootBn‖ +
      Real.log (factorialProduct n) + ((alpha n : ℝ) - 3 / 2) * Real.log n -
      (((n : ℝ) - 1) / 2) * Real.log Real.pi -
      (2 * alpha n : ℕ) * Real.log |s| - (alpha n : ℝ) * Real.log ‖hn‖ := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
  have h2 : 0 < Real.rpow 2 (2 - (alpha n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hnp : 0 < Real.rpow (n : ℝ) ((alpha n : ℝ) - 3 / 2) := Real.rpow_pos_of_pos hnr _
  have hpp : 0 < Real.rpow Real.pi (((n : ℝ) - 1) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hnB : ‖Bn‖ ≠ 0 := norm_ne_zero_iff.mpr hB
  have hnrB : ‖rootBn‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hnh : ‖hn‖ ≠ 0 := norm_ne_zero_iff.mpr hh
  have hsa : |s| ≠ 0 := abs_ne_zero.mpr hs
  have hnBpos : 0 < ‖Bn‖ := norm_pos_iff.mpr hB
  have hnrootpos : 0 < ‖rootBn‖ := norm_pos_iff.mpr hr
  have hnhpos : 0 < ‖hn‖ := norm_pos_iff.mpr hh
  have hspos : 0 < |s| := abs_pos.mpr hs
  have hfpos := factorialProduct_pos n
  unfold modelPrefactor
  simp only [norm_mul, norm_div, norm_neg, norm_pow, norm_zpow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos h2, abs_of_pos hnp, abs_of_pos hpp,
    abs_of_pos (factorialProduct_pos n)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_pow, Real.log_zpow]
  simp only [Real.rpow_eq_pow]
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow hnr, Real.log_rpow Real.pi_pos]
  push_cast
  ring

/-- The norm identity follows from the physical square-root equation, so its
phase and sign never need to be replaced by an artificial positive root. -/
theorem log_norm_root_eq_half {B rootB : ℂ} (hsq : rootB^2 = B) :
    Real.log ‖rootB‖ = Real.log ‖B‖ / 2 := by
  have hh := congrArg (fun z : ℂ => Real.log ‖z‖) hsq
  rw [norm_pow, Real.log_pow] at hh
  norm_num at hh
  linarith

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section
open Set

def particleLog (x : ℝ) : ℝ := (x^2 / 2 - 1) * Real.log x

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section
open scoped BigOperators

/-- A single logarithmic increment of the exact Mehta factorial product. -/
theorem log_factorialProduct_succ (n : ℕ) :
    Real.log (factorialProduct (n + 1)) = Real.log (factorialProduct n) +
      Real.log (n.factorial : ℝ) - n * Real.log 2 := by
  rw [factorialProduct_succ,
    Real.log_div (mul_ne_zero (factorialProduct_ne_zero n) (by positivity)) (by positivity),
    Real.log_mul (factorialProduct_ne_zero n) (by positivity), Real.log_pow]

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section
open scoped BigOperators

def entropyPart (n : ℕ) : ℝ := Real.log (factorialProduct n) - particleLog n

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance

 theorem alpha_two_mul_add_one (k : ℕ) : alpha (2 * k + 1) = 2 * k * (k + 1) := by
  unfold alpha
  rw [show (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * (k + 1)) + 1 by ring]
  omega

/-- Odd particle dimensions give exactly the integer exponent stated in
the manuscript, not a rounded approximation. -/
theorem two_mul_alpha_add_one (n : ℕ) (hn : Odd n) : 2 * alpha n + 1 = n * n := by
  obtain ⟨k, rfl⟩ := hn
  rw [alpha_two_mul_add_one]
  ring

/-- Exact increment of α along an even particle step. -/
theorem alpha_even_step (n p : ℕ) (hn : Odd n) :
    alpha (n + 2 * p) = alpha n + 2 * p * n + 2 * p^2 := by
  obtain ⟨k, rfl⟩ := hn
  rw [show 2 * k + 1 + 2 * p = 2 * (k + p) + 1 by ring,
    alpha_two_mul_add_one, alpha_two_mul_add_one]
  ring

end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section

def modelQuadraticConstant (B0 : ℂ) (s : ℝ) : ℝ :=
  -Real.log 2 + Real.log ‖B0‖ - 2 * Real.log |s| + Real.log (Real.pi^2 / 2)

def modelAdditiveConstant (B0 : ℂ) : ℝ :=
  2 * Real.log 2 - Real.log ‖B0‖ / 2 - Real.log (Real.pi^2 / 2)

def modelAnalyticError (B0 Bn hn : ℂ) (n : ℕ) : ℝ :=
  ((alpha n : ℝ) - 1 / 2) * (Real.log ‖Bn‖ - Real.log ‖B0‖) -
    (alpha n : ℝ) * Real.log ‖hn‖ - ((alpha n : ℝ) - 1) *
      (Real.log (Real.pi^2 / 2) - 2 * Real.log n - Real.log (tau n))

end
end IsingBulk.Anisotropic.NegativeDominance

namespace IsingBulk.Anisotropic.NegativeNormalForm
noncomputable section
open scoped Topology

/-- The exact constrained Hessian factor, prior to specializing d=π/n. -/
def centralHessian (B : ℂ → ℂ) (phi : ℝ) (d : ℂ) : ℂ :=
  Complex.cos d - B (1 - Complex.cos d) * (Real.cos phi : ℂ) /
    (Real.sin phi : ℂ)^2 * Complex.sin d ^ 2

theorem centralHessian_at_winding (B : ℂ → ℂ) (phi : ℝ) (n : ℕ) :
    centralHessian B phi (Real.pi / n : ℝ) =
      IsingBulk.Anisotropic.NegativeDominance.hessianFactor
        (B (IsingBulk.Anisotropic.NegativeDominance.tau n))
        (Real.cos phi) (Real.sin phi) n := by
  simp only [centralHessian, IsingBulk.Anisotropic.NegativeDominance.hessianFactor,
    IsingBulk.Anisotropic.NegativeDominance.tau, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_cos, Complex.ofReal_sin]

end
end IsingBulk.Anisotropic.NegativeNormalForm

namespace IsingBulk.Anisotropic.NegativeNormalForm
noncomputable section
open scoped Topology

theorem analyticAt_dslope_center {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) :
    AnalyticAt ℂ (dslope f a) a := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [hf.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hne
    exact (differentiableAt_dslope_of_ne hne).2 hz.differentiableAt
  · exact continuousAt_dslope_same.2 hf.differentiableAt

end
end IsingBulk.Anisotropic.NegativeNormalForm

namespace IsingBulk.Anisotropic.NegativeNormalForm
noncomputable section
open scoped Topology

theorem centralHessian_zero (B : ℂ → ℂ) (phi : ℝ) : centralHessian B phi 0 = 1 := by
  simp [centralHessian]

theorem centralHessian_even (B : ℂ → ℂ) (phi : ℝ) (d : ℂ) :
    centralHessian B phi (-d) = centralHessian B phi d := by
  simp [centralHessian]

theorem centralHessian_analyticAt_zero (B : ℂ → ℂ) (phi : ℝ)
    (hB : AnalyticAt ℂ B 0) : AnalyticAt ℂ (centralHessian B phi) 0 := by
  have hC : AnalyticAt ℂ (fun z : ℂ => B (1 - Complex.cos z)) 0 :=
    hB.comp_of_eq (analyticAt_const.sub Complex.analyticAt_cos) (by simp)
  exact Complex.analyticAt_cos.sub
    (((hC.mul analyticAt_const).div_const).mul (Complex.analyticAt_sin.pow 2))

theorem centralHessian_eventually_nonzero (B : ℂ → ℂ) (phi : ℝ)
    (hB : AnalyticAt ℂ B 0) : ∀ᶠ d in 𝓝 (0 : ℂ), centralHessian B phi d ≠ 0 :=
  (centralHessian_analyticAt_zero B phi hB).continuousAt.eventually_ne (by simp [centralHessian_zero])

end
end IsingBulk.Anisotropic.NegativeNormalForm

namespace IsingBulk.Anisotropic.NegativeDominance
noncomputable section
open Filter
open scoped Topology
open IsingBulk.Anisotropic.NegativeNormalForm

theorem winding_angle_tendsto_zero :
    Tendsto (fun n : ℕ => Real.pi / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem winding_angle_complex_tendsto_zero :
    Tendsto (fun n : ℕ => ((Real.pi / (n : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp winding_angle_tendsto_zero

theorem tau_tendsto_zero : Tendsto tau atTop (𝓝 0) := by
  have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub (Real.continuous_cos.tendsto 0 |>.comp winding_angle_tendsto_zero)
  change Tendsto (fun n : ℕ => 1 - Real.cos (Real.pi / n)) atTop (𝓝 0)
  simpa [Function.comp_def] using hh

theorem tau_complex_tendsto_zero :
    Tendsto (fun n : ℕ => (tau n : ℂ)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp tau_tendsto_zero

theorem hessianFactor_eventually_nonzero (B : ℂ → ℂ) (phi : ℝ)
    (hB : AnalyticAt ℂ B 0) :
    ∀ᶠ n : ℕ in atTop, hessianFactor (B (tau n)) (Real.cos phi) (Real.sin phi) n ≠ 0 := by
  have hh := winding_angle_complex_tendsto_zero.eventually
    (centralHessian_eventually_nonzero B phi hB)
  simpa only [centralHessian_at_winding] using hh

end
end IsingBulk.Anisotropic.NegativeDominance
