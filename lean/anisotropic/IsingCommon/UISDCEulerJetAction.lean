import IsingCommon.UISDCEulerTriangular
import IsingCommon.ISOJetProductChain

/-! Lines 2831–2833. The rows of the triangular matrix are the actual
iterates of t d/dt on any holomorphic germ, including germs at t=0. -/

noncomputable section
namespace LinIsing.UISDC.Euler
open Filter
open scoped Topology BigOperators

def temperatureDeriv (g : ℂ → ℂ) (t : ℂ) : ℂ := t * deriv g t

def weightedJet (g : ℂ → ℂ) (i : ℕ) (t : ℂ) : ℂ := t^i * iteratedDeriv i g t

theorem weighted_jet_derivative {g : ℂ → ℂ} {t : ℂ} (hg : AnalyticAt ℂ g t) (i : ℕ) :
    HasDerivAt (weightedJet g i)
      ((i : ℂ)*t^(i-1)*iteratedDeriv i g t+t^i*iteratedDeriv (i+1) g t) t := by
  have hd := (ISO.analytic_energy_derivative hg i).differentiableAt.hasDerivAt
  simpa [weightedJet, iteratedDeriv_succ, mul_assoc] using! (hasDerivAt_pow i t).mul hd

theorem weighted_jet_euler (g : ℂ → ℂ) (t : ℂ) (i : ℕ) :
    t * ((i : ℂ)*t^(i-1)*iteratedDeriv i g t + t^i*iteratedDeriv (i+1) g t) =
      (i : ℂ)*weightedJet g i t + weightedJet g (i+1) t := by
  cases i with
  | zero => simp [weightedJet]
  | succ i =>
    simp only [weightedJet, Nat.succ_sub_one, pow_succ]
    ring

theorem stirling_sum_step (j : ℕ) (v : ℕ → ℂ) :
    ∑ i ∈ Finset.range (j+1), (Nat.stirlingSecond j i : ℂ)*((i : ℂ)*v i+v (i+1)) =
      ∑ i ∈ Finset.range (j+2), (Nat.stirlingSecond (j+1) i : ℂ)*v i := by
  have hshift := ISO.sum_shift_if_last_zero
    (fun i => (Nat.stirlingSecond j i : ℂ)*((i : ℂ)*v i)) j
      (by simp [Nat.stirlingSecond_eq_zero_of_lt j.lt_succ_self])
  rw [Finset.sum_range_succ' (fun i => (Nat.stirlingSecond (j+1) i : ℂ)*v i) (j+1)]
  simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero,
    Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_mul,
    mul_add, Finset.sum_add_distrib] at *
  rw [hshift]
  simp only [mul_zero, zero_add]
  congr 1
  apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring

theorem temperature_iterates {g : ℂ → ℂ} (j : ℕ) {t : ℂ} (hg : AnalyticAt ℂ g t) :
    (temperatureDeriv^[j]) g t =
      ∑ i ∈ Finset.range (j+1), (Nat.stirlingSecond j i : ℂ)*weightedJet g i t := by
  induction j generalizing t with
  | zero => simp [weightedJet]
  | succ j ih =>
    have he : (temperatureDeriv^[j]) g =ᶠ[𝓝 t]
        fun u => ∑ i ∈ Finset.range (j+1), (Nat.stirlingSecond j i : ℂ)*weightedJet g i u :=
      hg.eventually_analyticAt.mono fun _ hu => ih hu
    have hd := HasDerivAt.fun_sum (u := Finset.range (j+1)) (fun i _ =>
      (weighted_jet_derivative hg i).const_mul (Nat.stirlingSecond j i : ℂ))
    rw [Function.iterate_succ_apply', temperatureDeriv, he.deriv_eq, hd.deriv, Finset.mul_sum]
    convert stirling_sum_step j (fun i => weightedJet g i t) using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm, weighted_jet_euler]

theorem temperature_matrix_action {g : ℂ → ℂ} {t : ℂ} (hg : AnalyticAt ℂ g t)
    {n : ℕ} (j : Fin n) :
    (stirlingMatrix n t).mulVec (fun i : Fin n => iteratedDeriv i.val g t) j =
      (temperatureDeriv^[j.val]) g t := by
  rw [temperature_iterates j.val hg]
  change ∑ i : Fin n, (Nat.stirlingSecond j.val i.val : ℂ)*t^i.val*iteratedDeriv i.val g t = _
  rw [Fin.sum_univ_eq_sum_range (fun i => (Nat.stirlingSecond j.val i : ℂ)*t^i*iteratedDeriv i g t)]
  simp only [weightedJet, mul_assoc]
  symm
  apply Finset.sum_subset (Finset.range_mono j.isLt)
  intro i _ hi
  have hj : j.val < i := by simpa [Finset.mem_range] using hi
  simp [Nat.stirlingSecond_eq_zero_of_lt hj]

end LinIsing.UISDC.Euler
