import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Factorial summability for the precise 3/4-power estimate of ISO
183–184, including every fixed real constant. -/
namespace LinIsing.ISO

noncomputable section
open Filter
open scoped Topology

theorem particle_majorant_geometric (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ‖(C*(n:ℝ)^(3/4:ℝ))^n/(n.factorial:ℝ)‖ ≤ (1/2:ℝ)^n := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/4:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ => (|C| *Real.exp 1)*(n:ℝ)^(-(1/4:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (|C| *Real.exp 1)
  filter_upwards [ht'.eventually_lt_const (by norm_num : (0:ℝ)<1/2),eventually_ge_atTop 1] with n hn hn1
  have hn0 : 0<(n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn1
  have hfac : 0 < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have hn' : 0 ≤ (n:ℝ)^(3/4:ℝ) := Real.rpow_nonneg hn0.le _
  have hbase : |C| *(n:ℝ)^(3/4:ℝ)/(n:ℝ)*Real.exp 1 = (|C| *Real.exp 1)*(n:ℝ)^(-(1/4:ℝ)) := by
    rw [show -(1/4:ℝ)=3/4-1 by norm_num,Real.rpow_sub hn0,Real.rpow_one]
    ring
  calc
    _ = (|C| *(n:ℝ)^(3/4:ℝ))^n/(n.factorial:ℝ) := by
      rw [Real.norm_eq_abs,abs_div,abs_pow,abs_mul,abs_of_nonneg hn',abs_of_nonneg hfac.le]
    _ = (|C| *(n:ℝ)^(3/4:ℝ)/(n:ℝ))^n*((n:ℝ)^n/(n.factorial:ℝ)) := by
      rw [div_pow]; field_simp [hn0.ne',hfac.ne']
    _ ≤ (|C| *(n:ℝ)^(3/4:ℝ)/(n:ℝ))^n*Real.exp (n:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (n:ℝ) hn0.le n) (by positivity)
    _ = ((|C| *Real.exp 1)*(n:ℝ)^(-(1/4:ℝ)))^n := by
      rw [show Real.exp (n:ℝ)=Real.exp 1^n by simp,←mul_pow,hbase]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hn.le _

theorem particle_majorant_summable (C : ℝ) :
    Summable (fun n : ℕ => (C*(n:ℝ)^(3/4:ℝ))^n/(n.factorial:ℝ)) :=
  summable_geometric_two.of_norm_bounded_eventually_nat (particle_majorant_geometric C)

end
end LinIsing.ISO
