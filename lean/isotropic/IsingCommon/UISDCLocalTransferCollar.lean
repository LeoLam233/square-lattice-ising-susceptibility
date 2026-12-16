import IsingCommon.UISDCLocalTransferPowers
import Mathlib.Analysis.SpecificLimits.Normed

/-! The radius, amplitude, logarithmic derivative, and ellipticity constants
are common to every physical particle number and collar center in the family. -/
namespace BoundaryJets.Tails
noncomputable section
open LinIsing.UISDC LinIsing.UISDC.Transfer Set Metric MeasureTheory
open scoped BigOperators

/-- The only analytic data are those on the actual individual logarithms and
the divided angular numerator of A.3. The lower edge is reached later by continuity. -/
structure TransferCollarInput (m : ℕ) (S : Set ℂ) where
  positiveBlock : 1≤m
  rho : ℝ
  c : ℝ
  C : ℝ
  kappa : ℝ
  M : ℝ
  rho_pos : 0<rho
  c_pos : 0<c
  C_pos : 0<C
  kappa_pos : 0<kappa
  M_nonneg : 0≤M
  im_nonneg : ∀ z∈S,0≤z.im
  q₀ : ℝ
  total : ℝ
  factors : (r : ℕ) → Factors (m+r)
  inputs : ∀ r z,z∈S → DiskHypotheses (factors r) q₀
    (Winding.centeredAngle (total-((m+r+1:ℕ):ℝ)*q₀)) z rho c
    (C^(m+r+1)*Real.exp (-kappa*((m+r+1:ℕ):ℝ)^2)) M

namespace TransferCollarInput
variable {m : ℕ} {S : Set ℂ} (a : TransferCollarInput m S)

def theta (r : ℕ) : ℝ := Winding.centeredAngle (a.total-((m+r+1:ℕ):ℝ)*a.q₀)

def coefficient (r L : ℕ) : ℂ → ℂ :=
  actualPower (a.factors r) (m+1) (by omega) a.q₀ (a.theta r) L

theorem coefficient_analytic (r L : ℕ) {z : ℂ} (hz : z∈S) :
    AnalyticAt ℂ (a.coefficient r L) z := by
  have hE : 0≤a.C^(m+r+1)*Real.exp (-a.kappa*((m+r+1:ℕ):ℝ)^2) :=
    mul_nonneg (pow_nonneg a.C_pos.le _) (Real.exp_nonneg _)
  unfold coefficient theta
  rw [power_eq_aggregate a.rho_pos a.c_pos hE a.M_nonneg (a.im_nonneg z hz) (a.inputs r z hz)]
  apply TransferDiskInput.coefficient_analytic
  exact mem_ball_self a.rho_pos

theorem exists_uniform_derivative_bound (j : ℕ) :
    ∃ D : ℝ,0<D ∧ ∀ r L : ℕ,1≤L → ∀ z∈S,
      ‖iteratedDeriv j (a.coefficient r L) z‖≤
        D^(m+r+1)/((m+r+1).factorial : ℝ)*Real.exp (-a.kappa*((m+r+1 : ℕ) : ℝ)^2)*
        (L : ℝ)^((j : ℝ)-transferExponent (m+r) (m+1)) := by
  obtain ⟨D,hD,hbound⟩ := transfer_power_derivative_estimate (m+1) j a.C_pos a.M_nonneg a.rho_pos a.c_pos
  refine ⟨D,hD,?_⟩
  intro r L hL z hz
  have hd : 0<m+r := by have := a.positiveBlock; omega
  have h := (hbound a.kappa hd (a.factors r) a.q₀ (a.theta r) z (Winding.centeredAngle_le _)
    (a.im_nonneg z hz) (a.inputs r z hz) (by omega) L hL).2
  have hN : 0<((m+r+1:ℕ):ℝ) := by positivity
  have hy := a.im_nonneg z hz
  have hx : Real.exp (-(a.c/2)*(L:ℝ)*(((m+r+1:ℕ):ℝ)*z.im+
      (Winding.windingDistance (a.theta r))^2/((m+r+1:ℕ):ℝ)))≤1 := by
    apply Real.exp_le_one_iff.mpr
    apply mul_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos a.c_pos).le) (Nat.cast_nonneg _)
    · positivity
  exact h.trans (mul_le_of_le_one_right (by positivity) hx)

end TransferCollarInput
end
end BoundaryJets.Tails
