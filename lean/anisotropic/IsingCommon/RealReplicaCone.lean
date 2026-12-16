import IsingCommon.UISDCGraphGHS
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Finite tensor cones for replicated spin systems

A row is the vector of all replicas at a single site. The only hypothesis on
the family of monomial tests at one site is nonnegativity of its *unweighted*
row sum. We tensor the tests and construct multipliers preserving that cone,
including the exponential of any admissible interaction. No graph inequality
is assumed here.
-/
namespace LinIsing.UISDC.RealSpin.Replica
noncomputable section
open Filter
open scoped Topology BigOperators
variable {R V : Type} [Fintype R] [Fintype V] [DecidableEq V]

def Cone (L : (R → ℝ) → Prop) (f : (V → R) → ℝ) : Prop :=
  ∀ u : V → R → ℝ, (∀ v, L (u v)) → 0 ≤ ∑ s, f s * ∏ v, u v (s v)

def Acts (L : (R → ℝ) → Prop) (g : (V → R) → ℝ) : Prop :=
  ∀ f : (V → R) → ℝ, Cone L f → Cone L (fun s => f s * g s)

variable {L : (R → ℝ) → Prop} {g h : (V → R) → ℝ}

theorem Acts.const {c : ℝ} (hc : 0 ≤ c) : Acts L (fun _ : V → R => c) := by
  intro f hf u hu
  simpa only [Finset.mul_sum, mul_left_comm, mul_assoc, mul_comm] using
    mul_nonneg hc (hf u hu)

theorem Acts.add (hg : Acts L g) (hh : Acts L h) : Acts L (fun s => g s + h s) := by
  intro f hf u hu
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  exact add_nonneg (hg f hf u hu) (hh f hf u hu)

theorem Acts.mul (hg : Acts L g) (hh : Acts L h) : Acts L (fun s => g s * h s) := by
  intro f hf
  simp only [← mul_assoc]
  exact hh _ (hg f hf)

theorem Acts.finset_sum {ι : Type} (I : Finset ι) (a : ι → (V → R) → ℝ)
    (ha : ∀ i, Acts L (a i)) : Acts L (fun s => ∑ i ∈ I, a i s) := by
  intro f hf u hu
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun i _ => ha i f hf u hu

theorem Acts.pow (hg : Acts L g) (n : ℕ) : Acts L (fun s => g s ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (Acts.const (L:=L) (V:=V) zero_le_one)
  | succ n ih => simpa only [pow_succ] using ih.mul hg

theorem Acts.of_limit {a : ℕ → (V → R) → ℝ} (ha : ∀ n, Acts L (a n))
    (ht : ∀ s, Tendsto (fun n => a n s) atTop (𝓝 (g s))) : Acts L g := by
  intro f hf u hu
  apply ge_of_tendsto (tendsto_finsetSum Finset.univ (fun s _ =>
    ((ht s).const_mul (f s)).mul_const (∏ v, u v (s v))))
  exact .of_forall (fun n => ha n f hf u hu)

theorem Acts.exp (hg : Acts L g) : Acts L (fun s => Real.exp (g s)) := by
  apply Acts.of_limit (a := fun n s => ∑ k ∈ Finset.range n, g s ^ k / (k.factorial : ℝ))
  · intro n
    apply Acts.finset_sum (Finset.range n) (fun k s => g s ^ k / (k.factorial : ℝ))
    intro k
    simp only [div_eq_mul_inv]
    exact (hg.pow k).mul (Acts.const (by positivity))
  · intro s
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (g s)).tendsto_sum_nat

theorem Acts.at_site (x : V) (b : R → ℝ)
    (hb : ∀ u : R → ℝ, L u → L (fun r => u r * b r)) :
    Acts L (fun s => b (s x)) := by
  intro f hf u hu
  let v : V → R → ℝ := fun y r => u y r * (if y = x then b r else 1)
  have hv (y) : L (v y) := by
    by_cases h : y = x
    · subst y
      simpa only [v, ite_true] using hb (u x) (hu x)
    · simpa only [v, ite_eq_right h, mul_one] using hu y
  have he (s : V → R) : (∏ y, v y (s y)) = (∏ y, u y (s y)) * b (s x) := by
    simp only [v, Finset.prod_mul_distrib]
    simp
  have h := hf v hv
  simp_rw [he] at h
  simpa only [mul_left_comm, mul_comm, mul_assoc] using h

theorem Acts.sum_nonneg (hg : Acts L g) (one : L (fun _ => 1))
    (local_pos : ∀ u : R → ℝ, L u → 0 ≤ ∑ r, u r) :
    0 ≤ ∑ s, g s := by
  have h : Cone L (fun _ : V → R => 1) := by
    intro u hu
    simp only [one_mul]
    rw [← Fintype.prod_sum]
    exact Finset.prod_nonneg fun v _ => local_pos _ (hu v)
  simpa using hg _ h (fun _ _ => 1) (fun _ => one)

end
end LinIsing.UISDC.RealSpin.Replica
