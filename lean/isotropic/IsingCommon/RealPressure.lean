import IsingCommon.RealHardPins
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A finite directional pressure sandwich. The entropy cost of every pinned
site is bounded by log 2. This is a direct exponential tangent inequality;
it uses neither differentiability of the infinite-volume pressure nor
interchange of limits. -/
namespace LinIsing.UISDC.RealSpin.Two
noncomputable section
open Replica BoundaryJets.Physical Graph IsingBulk.Anisotropic.PhysicalField
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {H K A : Obs V}

def pressure (H : Obs V) (S : Finset V) := Real.log (numerator H (pin S))

theorem pressure_empty (H : Obs V) : pressure H ∅ = Real.log (partition H) := by
  simp [pressure,numerator,pin,partition]

theorem pressure_lower (hh : Positive H) (S : Finset V) :
    Real.log (partition H) - S.card * Real.log 2 ≤ pressure H S := by
  have h := Real.log_le_log (by positivity) (pin_lower hh S)
  rw [avg_eq, Real.log_div (numerator_pin_pos H S).ne' (partition_pos H).ne',
    Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one] at h
  unfold pressure
  linarith

theorem pressure_upper (H : Obs V) (S : Finset V) : pressure H S ≤ Real.log (partition H) := by
  apply Real.log_le_log (numerator_pin_pos H S)
  exact Finset.sum_le_sum fun σ _ =>
    mul_le_of_le_one_right (Real.exp_pos _).le (pin_le S σ)

omit [Fintype V] [DecidableEq V] in
theorem new_weight (H K : Obs V) (S : Finset V) (σ : V → Bool) :
    Real.exp (K σ) * pin S σ = Real.exp (H σ) * pin S σ * Real.exp (K σ - H σ) := by
  rw [Real.exp_sub]
  field_simp

theorem pressure_tangent (H K : Obs V) (S : Finset V) :
    tilted H (pin S) (fun σ => K σ-H σ) ≤ pressure K S - pressure H S := by
  let c := pressure K S - pressure H S
  have e : Real.exp c = numerator K (pin S) / numerator H (pin S) := by
    unfold c pressure
    rw [Real.exp_sub,
      Real.exp_log (numerator_pin_pos K S), Real.exp_log (numerator_pin_pos H S)]
  have hp := numerator_pin_pos H S
  have ht (σ : V → Bool) :
      Real.exp (H σ) * ((K σ-H σ)*pin S σ) + (1-c) * (Real.exp (H σ) * pin S σ) ≤
        Real.exp (K σ) * pin S σ / Real.exp c := by
    rw [new_weight H K, mul_div_assoc, ← Real.exp_sub]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (K σ - H σ - c))
      (mul_nonneg (Real.exp_pos (H σ)).le (pin_nonneg S σ))
    linarith only [h]
  have hi := Finset.sum_le_sum (s:=Finset.univ) (fun σ _ => ht σ)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hi
  change numerator H (fun σ => (K σ-H σ)*pin S σ) + (1-c)*numerator H (pin S) ≤
    numerator K (pin S) / Real.exp c at hi
  rw [e, div_div_eq_mul_div, mul_div_cancel_left₀ _ (numerator_pin_pos K S).ne'] at hi
  rw [tilted_eq, div_le_iff₀ hp]
  change _ ≤ c * numerator H (pin S)
  linarith only [hi]

theorem tilt_empty (H A : Obs V) : tilted H (pin ∅) A = avg H A := by
  simp [tilted,pin_empty,avg_const]

theorem tilt_scale (H A : Obs V) (S : Finset V) (t : ℝ) :
    tilted H (pin S) (fun σ => t * A σ) = t * tilted H (pin S) A := by
  simp only [tilted,mul_assoc,avg_scale, mul_div_assoc]

theorem pressure_sandwich (hh : Positive H) (S : Finset V) (δ : ℝ)
    (hk : ∀ σ, K σ = H σ + δ * A σ) :
    δ * tilted H (pin S) A ≤ δ * avg K A + S.card * Real.log 2 := by
  have h := pressure_tangent H K S
  have g := pressure_tangent K H ∅
  have hk' : (fun σ => K σ-H σ) = fun σ => δ * A σ := by funext σ; rw [hk]; ring
  have hk'' : (fun σ => H σ-K σ) = fun σ => (-δ) * A σ := by funext σ; rw [hk]; ring
  rw [hk', tilt_scale] at h
  rw [hk'', tilt_scale, tilt_empty, pressure_empty, pressure_empty] at g
  linarith only [h,g,pressure_upper K S,pressure_lower hh S]

theorem avg_sum {ι : Type} (s : Finset ι) (H : Obs V) (A : ι → Obs V) :
    avg H (fun σ => ∑ i ∈ s, A i σ) = ∑ i ∈ s, avg H (A i) := by
  simp only [avg, mean, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem tilt_sum {ι : Type} (s : Finset ι) (H : Obs V) (S : Finset V) (A : ι → Obs V) :
    tilted H (pin S) (fun σ => ∑ i ∈ s, A i σ) = ∑ i ∈ s, tilted H (pin S) (A i) := by
  simp only [tilted, Finset.sum_mul, avg_sum s H (fun i σ => A i σ * pin S σ), Finset.sum_div]

theorem tilted_nonneg (hh : Positive H) (ha : Positive A) (S : Finset V) :
    0 ≤ tilted H (pin S) A :=
  (gks_one hh ha).trans (avg_pin_le hh ha S)

end
end LinIsing.UISDC.RealSpin.Two
