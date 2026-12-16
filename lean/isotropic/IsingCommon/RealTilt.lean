import IsingCommon.RealFiniteGKS

/-! Exact comparison identities at finite volume. A hard positive pin is
the finite polynomial (1+σᵥ)/2; hence no infinite field limit is needed. -/
namespace LinIsing.UISDC.RealSpin.Two
noncomputable section
open Replica BoundaryJets.Physical Graph IsingBulk.Anisotropic.PhysicalField
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A B H : Obs V}

def numerator (H A : Obs V) := ∑ σ, Real.exp (H σ) * A σ
def partition (H : Obs V) := ∑ σ, Real.exp (H σ)
def avg (H A : Obs V) := mean (Graph.weights H) A
def tilted (H B A : Obs V) := avg H (fun σ => A σ * B σ) / avg H B

theorem partition_pos (H : Obs V) : 0 < partition H :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem avg_eq (H A : Obs V) : avg H A = numerator H A / partition H := by
  simp only [avg, mean, Graph.weights, div_mul_eq_mul_div, ← Finset.sum_div, numerator, partition]

theorem tilted_eq (H B A : Obs V) :
    tilted H B A = numerator H (fun σ => A σ * B σ) / numerator H B := by
  rw [tilted, avg_eq, avg_eq, div_div_div_cancel_right₀ (partition_pos H).ne']

theorem tilt_mono (hh : Positive H) (ha : Positive A) (hb : Positive B)
    (hp : 0 < avg H B) : avg H A ≤ tilted H B A := by
  rw [tilted, le_div_iff₀ hp]
  exact sub_nonneg.mp (covariance_nonneg hh ha hb)

theorem tilt_exp (H B A : Obs V) :
    tilted H (fun σ => Real.exp (B σ)) A = avg (fun σ => H σ + B σ) A := by
  rw [tilted_eq, avg_eq]
  simp only [partition, numerator, Real.exp_add]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  ring

theorem avg_mono (hh : Positive H) (ha : Positive A) (hb : Positive B) :
    avg H A ≤ avg (fun σ => H σ + B σ) A := by
  rw [← tilt_exp]
  apply tilt_mono hh ha hb.exp
  rw [avg_eq]
  exact div_pos (Finset.sum_pos (fun _ _ => mul_pos (Real.exp_pos _) (Real.exp_pos _))
    Finset.univ_nonempty) (partition_pos _)

theorem avg_mono_sub {K : Obs V} (hh : Positive H) (ha : Positive A)
    (hd : Positive (fun σ => K σ - H σ)) : avg H A ≤ avg K A := by
  simpa only [add_sub_cancel] using avg_mono hh ha hd

def pin (S : Finset V) (σ : V → Bool) := ∏ i ∈ S, (1 + sgn σ i) * (1/2 : ℝ)

theorem pin_positive (S : Finset V) : Positive (pin S) :=
  Positive.prod S _ (fun i _ => ((Positive.const zero_le_one).add (Positive.spin i)).mul
    (Positive.const (by norm_num : (0:ℝ) ≤ 1/2)))

theorem pin_eq (S : Finset V) (σ : V → Bool) :
    pin S σ = if ∀ i ∈ S, σ i = true then 1 else 0 := by
  by_cases h : ∀ i ∈ S, σ i = true
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro i hi
    norm_num [sgn, h i hi]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi,hf⟩ := h
    apply Finset.prod_eq_zero hi
    simp [sgn, hf]

theorem pin_avg_pos (H : Obs V) (S : Finset V) : 0 < avg H (pin S) := by
  rw [avg_eq]
  apply div_pos _ (partition_pos _)
  apply Finset.sum_pos'
  · intro σ _
    rw [pin_eq]
    split <;> positivity
  · refine ⟨fun _ => true, Finset.mem_univ _, ?_⟩
    rw [pin_eq, ite_eq_left (by simp), mul_one]
    exact Real.exp_pos _

theorem avg_pin_le (hh : Positive H) (ha : Positive A) (S : Finset V) :
    avg H A ≤ tilted H (pin S) A :=
  tilt_mono hh ha (pin_positive S) (pin_avg_pos _ _)

/-- An exact obstruction to a large discrepancy of a long pair. In each
of the two measures, reweight by 1−t e, where e is a bond and 0<t<1.
If A and e agree in the limit, the upper inequality for tilted A
forces the reverse inequality for A e. -/
theorem transfer_equality {a b c d t : ℝ} (ht : 0 < t) (hd : 0 < 1 - t * d)
    (h : a ≤ b)
    (htilt : (c - t * a) / (1 - t * d) ≤ (c - t * b) / (1 - t * d)) : a = b := by
  have r := (div_le_div_iff_of_pos_right hd).mp htilt
  exact le_antisymm h (le_of_mul_le_mul_left (by linarith only [r]) ht)

theorem transfer_limits {a b c d t : ℝ} {aₗ bₗ cₗ cᵤ dₗ dᵤ : ℕ → ℝ}
    (ht : 0 < t) (hd : 0 < 1 - t * d) (h : a ≤ b)
    (ha : Filter.Tendsto aₗ Filter.atTop (nhds a))
    (hb : Filter.Tendsto bₗ Filter.atTop (nhds b))
    (hc : Filter.Tendsto cₗ Filter.atTop (nhds c))
    (hc' : Filter.Tendsto cᵤ Filter.atTop (nhds c))
    (hdₗ : Filter.Tendsto dₗ Filter.atTop (nhds d))
    (hdᵤ : Filter.Tendsto dᵤ Filter.atTop (nhds d))
    (htilt : ∀ᶠ n in Filter.atTop,
      (cₗ n - t * aₗ n) / (1 - t * dₗ n) ≤ (cᵤ n - t * bₗ n) / (1 - t * dᵤ n)) : a = b :=
  transfer_equality ht hd h (le_of_tendsto_of_tendsto
    ((hc.sub (ha.const_mul t)).div (tendsto_const_nhds.sub (hdₗ.const_mul t)) hd.ne')
    ((hc'.sub (hb.const_mul t)).div (tendsto_const_nhds.sub (hdᵤ.const_mul t)) hd.ne') htilt)

end
end LinIsing.UISDC.RealSpin.Two
