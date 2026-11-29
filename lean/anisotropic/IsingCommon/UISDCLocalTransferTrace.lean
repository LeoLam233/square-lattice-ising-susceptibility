import IsingCommon.UISDCLocalTransferCollar
import IsingCommon.UISDCLocalTransferSeries

/-! Genuine interior derivatives, closed-collar traces and parity-dependent
moduli for the double sequence of transfer integrals. -/
namespace BoundaryJets.Tails
noncomputable section
open Filter
open scoped Topology

/-- The exponent of the Gaussian period on an (N-1)-dimensional plane,
with all pair zeros retained on n labels. -/
def shapeExponent (N n : ℕ) : ℝ :=
  ((N : ℝ) - 1 + (n : ℝ) * ((n : ℝ) - 1)) / 2

/-- The greatest integer admitted by the strict whole-tail budget. -/
def maxTailOrder (n : ℕ) : ℕ := (n ^ 2 - 4) / 2

theorem shapeExponent_diagonal (n : ℕ) :
    shapeExponent n n = ((n : ℝ) ^ 2 - 1) / 2 := by
  unfold shapeExponent
  ring

theorem shapeExponent_mono {N n : ℕ} (hN : n ≤ N) :
    shapeExponent n n ≤ shapeExponent N n := by
  have hn : (n : ℝ) ≤ N := by exact_mod_cast hN
  unfold shapeExponent
  linarith

theorem strict_budget_iff {n J : ℕ} (hn : 2 ≤ n) :
    2 * J < n ^ 2 - 3 ↔ J ≤ maxTailOrder n := by
  have hs : 4 ≤ n ^ 2 := by nlinarith
  unfold maxTailOrder
  omega

theorem transfer_exponent_lt_neg_one {n N j : ℕ} (hn : 2 ≤ n)
    (hN : n ≤ N) (hj : 2 * j < n ^ 2 - 3) :
    (j : ℝ) - shapeExponent N n < -1 := by
  have hs : 3 ≤ n ^ 2 := by nlinarith
  have hb : 2 * j + 3 < n ^ 2 := by omega
  have hb' : 2 * (j : ℝ) + 3 < (n : ℝ) ^ 2 := by exact_mod_cast hb
  have hm := shapeExponent_mono hN
  rw [shapeExponent_diagonal] at hm
  linarith

theorem even_max_exponent {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    (maxTailOrder n : ℝ) - shapeExponent n n = -(3 / 2 : ℝ) := by
  have hs : 4 ≤ n ^ 2 := by nlinarith
  have hm : n ^ 2 % 2 = 0 := by simp [Nat.pow_mod, Nat.even_iff.mp he]
  have heq : n ^ 2 = 2 * maxTailOrder n + 4 := by unfold maxTailOrder; omega
  have heq' : (n : ℝ) ^ 2 = 2 * (maxTailOrder n : ℝ) + 4 := by exact_mod_cast heq
  rw [shapeExponent_diagonal]
  linarith

theorem odd_max_exponent {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) :
    (maxTailOrder n : ℝ) - shapeExponent n n = -(2 : ℝ) := by
  have hs : 4 ≤ n ^ 2 := by nlinarith
  have hm : n ^ 2 % 2 = 1 := by simp [Nat.pow_mod, Nat.odd_iff.mp ho]
  have heq : n ^ 2 = 2 * maxTailOrder n + 5 := by unfold maxTailOrder; omega
  have heq' : (n : ℝ) ^ 2 = 2 * (maxTailOrder n : ℝ) + 5 := by exact_mod_cast heq
  rw [shapeExponent_diagonal]
  linarith


end
end BoundaryJets.Tails

namespace BoundaryJets.Tails
noncomputable section
open Set
open scoped BigOperators
set_option maxHeartbeats 900000

theorem transferExponent_minimum (m : ℕ) :
    transferExponent m (m+1)=shapeExponent (m+1) (m+1) := by
  unfold transferExponent shapeExponent
  push_cast
  ring

theorem transferExponent_increases (m r ell : ℕ) :
    transferExponent m ell≤transferExponent (m+r) ell := by
  unfold transferExponent
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) r]

theorem transfer_weight_summable {D kappa : ℝ} (hD : 0≤D) (hk : 0≤kappa) (m : ℕ) :
    Summable (fun r : ℕ => D^(m+r+1)/((m+r+1).factorial : ℝ)*
      Real.exp (-kappa*((m+r+1 : ℕ) : ℝ)^2)) := by
  have hs : Summable (fun N : ℕ => D^N/(N.factorial : ℝ)*Real.exp (-kappa*(N : ℝ)^2)) := by
    apply (Real.summable_pow_div_factorial D).of_nonneg_of_le
    · intro N
      positivity
    · intro N
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (sq_nonneg _)))
  exact hs.comp_injective (fun i j h => by omega)

namespace TransferCollarInput
variable {m : ℕ} {S : Set ℂ} (a : TransferCollarInput m S)

def boundaryJet (j : ℕ) (z : ℂ) : ℂ :=
  ∑' r : ℕ,∑' l : ℕ,iteratedDeriv j (a.coefficient r (l+1)) z

def fullSum (z : ℂ) : ℂ := ∑' r : ℕ,∑' l : ℕ,a.coefficient r (l+1) z

theorem boundaryJet_zero : a.boundaryJet 0=a.fullSum := rfl

theorem exists_uniform_jet_majorant (j : ℕ) :
    ∃ W : ℕ → ℝ,Summable W ∧ (∀ r,0≤W r) ∧
      ∀ r l : ℕ,∀ z∈S,‖iteratedDeriv j (a.coefficient r (l+1)) z‖≤
        W r*((l+1 : ℕ) : ℝ)^((j : ℝ)-transferExponent m (m+1)) := by
  obtain ⟨D,hD,hbound⟩ := a.exists_uniform_derivative_bound j
  let W := fun r : ℕ => D^(m+r+1)/((m+r+1).factorial : ℝ)*
    Real.exp (-a.kappa*((m+r+1 : ℕ) : ℝ)^2)
  have hW0 (r : ℕ) : 0≤W r := by dsimp [W]; positivity
  refine ⟨W,transfer_weight_summable hD.le a.kappa_pos.le m,hW0,?_⟩
  intro r l z hz
  refine (hbound r (l+1) (by omega) z hz).trans ?_
  apply mul_le_mul_of_nonneg_left _ (hW0 r)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤l+1 by omega))
  linarith [transferExponent_increases m r (m+1)]

theorem exists_adjacent_jet_majorant (j : ℕ) :
    ∃ W : ℕ → ℝ,Summable W ∧ (∀ r,0≤W r) ∧
      (∀ r l : ℕ,∀ z∈S,‖iteratedDeriv j (a.coefficient r (l+1)) z‖≤
        W r*((l+1 : ℕ) : ℝ)^((j : ℝ)-transferExponent m (m+1))) ∧
      ∀ r l : ℕ,∀ z∈S,‖deriv (iteratedDeriv j (a.coefficient r (l+1))) z‖≤
        W r*((l+1 : ℕ) : ℝ)^(1-(-(j : ℝ)+transferExponent m (m+1))) := by
  obtain ⟨W0,hW0,hW0p,h0⟩ := a.exists_uniform_jet_majorant j
  obtain ⟨W1,hW1,hW1p,h1⟩ := a.exists_uniform_jet_majorant (j+1)
  refine ⟨fun r => W0 r+W1 r,hW0.add hW1,fun r => add_nonneg (hW0p r) (hW1p r),?_,?_⟩
  · intro r l z hz
    exact (h0 r l z hz).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hW1p r))
      (Real.rpow_nonneg (by positivity) _))
  · intro r l z hz
    have he : ((j+1 : ℕ) : ℝ)-transferExponent m (m+1)=
        1-(-(j : ℝ)+transferExponent m (m+1)) := by push_cast; ring
    have h := h1 r l z hz
    rw [iteratedDeriv_succ,he] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hW0p r))
      (Real.rpow_nonneg (by positivity) _))

theorem boundaryJet_continuousOn {j : ℕ} (hm : 1≤m)
    (hbudget : 2*j<(m+1)^2-3) : ContinuousOn (a.boundaryJet j) S := by
  obtain ⟨W,hW,hW0,hb⟩ := a.exists_uniform_jet_majorant j
  have hα : 1<transferExponent m (m+1)-(j : ℝ) := by
    have h := transfer_exponent_lt_neg_one (by omega : 2≤m+1) le_rfl hbudget
    rw [← transferExponent_minimum] at h
    linarith
  apply transfer_double_continuousOn (a := transferExponent m (m+1)-(j : ℝ)) hα hW
  · intro r l z hz
    simpa only [iteratedDeriv_eq_iterate] using
      ((a.coefficient_analytic r (l+1) hz).iterated_deriv j).continuousAt.continuousWithinAt (s := S)
  · intro r l z hz
    convert hb r l z hz using 1; ring

end TransferCollarInput
end
end BoundaryJets.Tails

namespace BoundaryJets.Tails
noncomputable section
open Set Metric Filter
open scoped Topology
set_option maxHeartbeats 900000

namespace TransferCollarInput
variable {m : ℕ} {S : Set ℂ} (a : TransferCollarInput m S)

theorem exists_normal_common_disk (hm : 1≤m) {z : ℂ} (hz : z∈interior S) :
    ∃ r : ℝ,0<r ∧ ∃ H : ℕ×ℕ → ℝ,Summable H ∧
      (closedBall z r⊆S) ∧
      (∀ p : ℕ×ℕ,AnalyticOnNhd ℂ (a.coefficient p.1 (p.2+1)) (closedBall z r)) ∧
      ∀ p : ℕ×ℕ,∀ u∈closedBall z r,‖a.coefficient p.1 (p.2+1) u‖≤H p := by
  obtain ⟨W,hW,hW0,hb⟩ := a.exists_uniform_jet_majorant 0
  have hα : 1<transferExponent m (m+1) := by
    rw [transferExponent_minimum,shapeExponent_diagonal]
    have hm' : (2 : ℝ)≤(m+1 : ℕ) := by exact_mod_cast (show 2≤m+1 by omega)
    nlinarith
  have hH : Summable (fun p : ℕ×ℕ => W p.1*((p.2+1 : ℕ) : ℝ)^(-transferExponent m (m+1))) :=
    hW.mul_of_nonneg (transfer_pseries_summable hα) hW0
      (fun _ => Real.rpow_nonneg (by positivity) _)
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz)
  have hsub : closedBall z (r/2)⊆S := fun u hu => interior_subset
    (hrsub ((closedBall_subset_ball (half_lt_self hr)) hu))
  refine ⟨r/2,half_pos hr,_,hH,hsub,?_,?_⟩
  · exact fun p u hu => a.coefficient_analytic p.1 (p.2+1) (hsub hu)
  · intro p u hu
    simpa only [iteratedDeriv_zero,Nat.cast_zero,zero_sub] using hb p.1 p.2 u (hsub hu)

theorem fullSum_iteratedDeriv (hm : 1≤m) {z : ℂ} (hz : z∈interior S) (j : ℕ) :
    iteratedDeriv j a.fullSum z=a.boundaryJet j z := by
  obtain ⟨r,hr,H,hH,_,hf,hb⟩ := a.exists_normal_common_disk hm hz
  have hs (u : ℂ) (hu : u∈closedBall z r) :
      Summable (fun p : ℕ×ℕ => a.coefficient p.1 (p.2+1) u) :=
    hH.of_norm_bounded (fun p => hb p u hu)
  have heq : a.fullSum =ᶠ[𝓝 z] (fun u => ∑' p : ℕ×ℕ,a.coefficient p.1 (p.2+1) u) := by
    filter_upwards [ball_mem_nhds z hr] with u hu
    exact (hs u (ball_subset_closedBall hu)).tsum_prod.symm
  rw [Filter.EventuallyEq.iteratedDeriv_eq j heq,
    uniform_disk_iteratedDeriv_tsum hr hH hf hb (mem_ball_self (half_pos hr)) j]
  have hj : Summable (fun p : ℕ×ℕ => iteratedDeriv j (a.coefficient p.1 (p.2+1)) z) := by
    apply (hH.mul_left ((j.factorial : ℝ)/(r/2)^j)).of_norm_bounded
    intro p
    convert uniform_disk_jet_bound hr (hf p) (hb p) (mem_closedBall_self (half_pos hr).le) j using 1
    ring
  exact hj.tsum_prod

theorem fullSum_analytic (hm : 1≤m) {z : ℂ} (hz : z∈interior S) :
    AnalyticAt ℂ a.fullSum z := by
  obtain ⟨r,hr,H,hH,_,hf,hb⟩ := a.exists_normal_common_disk hm hz
  have heq : a.fullSum =ᶠ[𝓝 z] (fun u => ∑' p : ℕ×ℕ,a.coefficient p.1 (p.2+1) u) := by
    filter_upwards [ball_mem_nhds z hr] with u hu
    exact (hH.of_norm_bounded (fun p => hb p u (ball_subset_closedBall hu))).tsum_prod.symm
  exact (uniform_disk_analytic_tsum hr hH hf hb).congr heq.symm

/-- Every derivative in the strict original budget has an actual
continuous closed-collar extension, with no boundary-jet assumption. -/
theorem continuous_closed_collar_jet (hm : 1≤m) {j : ℕ}
    (hbudget : 2*j<(m+1)^2-3) :
    ContinuousOn (a.boundaryJet j) S ∧
      ∀ z∈interior S,iteratedDeriv j a.fullSum z=a.boundaryJet j z :=
  ⟨a.boundaryJet_continuousOn hm hbudget,fun _ hz => a.fullSum_iteratedDeriv hm hz j⟩

end TransferCollarInput
end
end BoundaryJets.Tails

namespace BoundaryJets.Tails
noncomputable section
open Set
set_option maxHeartbeats 900000

namespace TransferCollarInput
variable {m : ℕ} {S : Set ℂ} (a : TransferCollarInput m S)

theorem boundaryJet_sqrt_modulus (hm : 1≤m) (heven : Even (m+1)) (hS : Convex ℝ S) :
    ∃ C : ℝ,0≤C ∧ ∀ x∈S,∀ y∈S,0<‖y-x‖ → ‖y-x‖≤1 →
      ‖a.boundaryJet (maxTailOrder (m+1)) y-a.boundaryJet (maxTailOrder (m+1)) x‖≤
        C*Real.sqrt ‖y-x‖ := by
  let j := maxTailOrder (m+1)
  obtain ⟨W,hW,hW0,hb,hdb⟩ := a.exists_adjacent_jet_majorant j
  have hexp : (j : ℝ)-transferExponent m (m+1)=-(3/2 : ℝ) := by
    rw [transferExponent_minimum]
    exact even_max_exponent (by omega) heven
  have hexp1 : 1-(-(j : ℝ)+transferExponent m (m+1))=1-(3/2 : ℝ) := by linarith
  refine ⟨6*(∑' n,W n),mul_nonneg (by norm_num) (tsum_nonneg hW0),?_⟩
  intro x hx y hy hxy hxy1
  apply transfer_double_sqrt_modulus hW hW0 hS
  · exact fun r l z hz => by simpa only [iteratedDeriv_eq_iterate] using
      ((a.coefficient_analytic r (l+1) hz).iterated_deriv j).differentiableAt
  · intro r l z hz
    simpa only [hexp] using hb r l z hz
  · intro r l z hz
    simpa only [hexp1] using hdb r l z hz
  · exact hx
  · exact hy
  · exact hxy
  · exact hxy1

theorem boundaryJet_log_modulus (hm : 1≤m) (hodd : Odd (m+1)) (hS : Convex ℝ S) :
    ∃ C : ℝ,0≤C ∧ ∀ x∈S,∀ y∈S,0<‖y-x‖ → ‖y-x‖≤1 →
      ‖a.boundaryJet (maxTailOrder (m+1)) y-a.boundaryJet (maxTailOrder (m+1)) x‖≤
        C*‖y-x‖*Real.log (Real.exp 1/‖y-x‖) := by
  let j := maxTailOrder (m+1)
  obtain ⟨W,hW,hW0,hb,hdb⟩ := a.exists_adjacent_jet_majorant j
  have hexp : (j : ℝ)-transferExponent m (m+1)=-(2 : ℝ) := by
    rw [transferExponent_minimum]
    exact odd_max_exponent (by omega) hodd
  have hexp1 : 1-(-(j : ℝ)+transferExponent m (m+1))=1-(2 : ℝ) := by linarith
  refine ⟨3*(∑' n,W n),mul_nonneg (by norm_num) (tsum_nonneg hW0),?_⟩
  intro x hx y hy hxy hxy1
  apply transfer_double_log_modulus hW hW0 hS
  · exact fun r l z hz => by simpa only [iteratedDeriv_eq_iterate] using
      ((a.coefficient_analytic r (l+1) hz).iterated_deriv j).differentiableAt
  · intro r l z hz
    simpa only [hexp] using hb r l z hz
  · intro r l z hz
    simpa only [hexp1] using hdb r l z hz
  · exact hx
  · exact hy
  · exact hxy
  · exact hxy1

theorem lower_boundaryJet_lipschitz (hm : 1≤m) {j : ℕ}
    (hj : j<maxTailOrder (m+1)) (hS : Convex ℝ S) :
    ∃ C : ℝ,0≤C ∧ ∀ x∈S,∀ y∈S,‖a.boundaryJet j y-a.boundaryJet j x‖≤C*‖y-x‖ := by
  obtain ⟨W,hW,hW0,hb,hdb⟩ := a.exists_adjacent_jet_majorant j
  let p := transferExponent m (m+1)-(j : ℝ)
  have hp : 2<p := by
    have hj' : 2*(j+1)<(m+1)^2-3 := (strict_budget_iff (by omega : 2≤m+1)).mpr (by omega)
    have h := transfer_exponent_lt_neg_one (by omega : 2≤m+1) le_rfl hj'
    rw [← transferExponent_minimum] at h
    dsimp [p]
    push_cast at h
    linarith
  let C := (∑' n,W n)*(∑' l : ℕ,((l+1 : ℕ) : ℝ)^(1-p))
  have hC : 0≤C := mul_nonneg (tsum_nonneg hW0)
    (tsum_nonneg (fun _ => Real.rpow_nonneg (by positivity) _))
  refine ⟨C,hC,?_⟩
  intro x hx y hy
  apply transfer_double_lipschitz hp hW hW0 hS
  · exact fun r l z hz => by simpa only [iteratedDeriv_eq_iterate] using
      ((a.coefficient_analytic r (l+1) hz).iterated_deriv j).differentiableAt
  · intro r l z hz
    convert hb r l z hz using 1; dsimp [p]; ring
  · intro r l z hz
    convert hdb r l z hz using 1; dsimp [p]; ring
  · exact hx
  · exact hy

end TransferCollarInput
end
end BoundaryJets.Tails

