import IsingCommon.UISDCLocalTransferRectangle
import IsingCommon.UISDCLocalTransferTrace

/-! Proposition A.3 for the physical constrained angular powers, complete
double sum, actual complex derivatives, and their closed-collar moduli. -/
namespace LinIsing.UISDC.Transfer.SourceData
noncomputable section
open Set Filter BoundaryJets.Tails
open scoped BigOperators Topology
variable {m : ℕ} {a b h : ℝ} (F : SourceData m a b h)

/-- Source index N=m+r+1; r=0 starts at the retained size n=m+1. -/
def particle (r L : ℕ) : ℂ → ℂ := actualPower (F.factors r) (m+1) (by omega) F.q₀
  (sourceTheta (m+r+1) F.total F.q₀) L

def totalPowers (z : ℂ) : ℂ := ∑' r : ℕ, ∑' l : ℕ,F.particle r (l+1) z

def derivativeTrace (j : ℕ) (z : ℂ) : ℂ :=
  ∑' r : ℕ, ∑' l : ℕ, iteratedDeriv j (F.particle r (l+1)) z

/-- The bound simultaneously over all particle numbers and winding powers,
with d_N the literal nearest distance for the prescribed total angle. -/
theorem particle_estimate (hm : 1≤m) (hab : a<b) (hh : 0<h) (j : ℕ) :
    ∃ D>(0:ℝ),∀ r L : ℕ, 1≤L → ∀ z∈closedRectangle a b h,
      ‖iteratedDeriv j (F.particle r L) z‖ ≤
        D^(m+r+1)/((m+r+1).factorial:ℝ)*Real.exp (-F.κ*((m+r+1:ℕ):ℝ)^2)*
        (L:ℝ)^((j:ℝ)-transferExponent (m+r) (m+1))*
        Real.exp (-(F.c/2)*(L:ℝ)*(((m+r+1:ℕ):ℝ)*z.im+
          (Winding.windingDistance (F.total-((m+r+1:ℕ):ℝ)*F.q₀))^2/((m+r+1:ℕ):ℝ))) := by
  let A := F.collar hm hab hh
  obtain ⟨D,hD,hb⟩ := transfer_power_derivative_estimate (m+1) j A.C_pos A.M_nonneg A.rho_pos A.c_pos
  refine ⟨D,hD,?_⟩
  intro r L hL z hz
  have hd : 0<m+r := by omega
  have he := (hb A.kappa hd (A.factors r) A.q₀ (A.theta r) z (Winding.centeredAngle_le _)
    (A.im_nonneg z hz) (A.inputs r z hz) (by omega) L hL).2
  simpa only [A,TransferCollarInput.theta,collar,particle,sourceTheta,windingDistance_centered] using he

/-- A single summable majorant dominates every derivative term on the
whole closed rectangle, so the boundary double sums have actual norm convergence. -/
theorem normal_jet_majorant (hm : 1≤m) (hab : a<b) (hh : 0<h) {j : ℕ}
    (hj : 2*j<(m+1)^2-3) :
    ∃ H : ℕ×ℕ→ℝ, Summable H ∧ (∀ p,0≤H p) ∧ ∀ p z, z∈closedRectangle a b h →
      ‖iteratedDeriv j (F.particle p.1 (p.2+1)) z‖≤H p := by
  let A := F.collar hm hab hh
  obtain ⟨W,hW,hW0,hbound⟩ := A.exists_uniform_jet_majorant j
  let α : ℝ := transferExponent m (m+1)-(j:ℝ)
  have hα : 1<α := by
    have h := transfer_exponent_lt_neg_one (by omega : 2≤m+1) le_rfl hj
    rw [←transferExponent_minimum] at h
    dsimp [α]
    linarith
  let H : ℕ×ℕ→ℝ := fun p => W p.1*((p.2+1:ℕ):ℝ)^(-α)
  refine ⟨H,hW.mul_of_nonneg (transfer_pseries_summable hα) hW0
    (fun _ => Real.rpow_nonneg (by positivity) _),fun p =>
    mul_nonneg (hW0 p.1) (Real.rpow_nonneg (by positivity) _),?_⟩
  intro p z hz
  have he : -α=(j:ℝ)-transferExponent m (m+1) := by dsimp [α]; ring
  change ‖iteratedDeriv j (A.coefficient p.1 (p.2+1)) z‖≤H p
  simpa only [H,he] using hbound p.1 p.2 z hz

/-- Both assertions at 3017–3026 in the source, with an actual interior
analytic sum and true strict-budget derivatives supplied simultaneously.
The displayed estimates on this closed rectangle restrict to every shorter collar. -/
theorem manuscript_transfer (hm : 1≤m) (hab : a<b) (hh : 0<h) :
    (∀ j : ℕ,∃ D>(0:ℝ),∀ r L : ℕ, 1≤L → ∀ z∈closedRectangle a b h,
      ‖iteratedDeriv j (F.particle r L) z‖ ≤
        D^(m+r+1)/((m+r+1).factorial:ℝ)*Real.exp (-F.κ*((m+r+1:ℕ):ℝ)^2)*
        (L:ℝ)^((j:ℝ)-transferExponent (m+r) (m+1))*
        Real.exp (-(F.c/2)*(L:ℝ)*(((m+r+1:ℕ):ℝ)*z.im+
          (Winding.windingDistance (F.total-((m+r+1:ℕ):ℝ)*F.q₀))^2/((m+r+1:ℕ):ℝ)))) ∧
    (∀ z∈openRectangle a b h, AnalyticAt ℂ F.totalPowers z) ∧
    (∀ j : ℕ, 2*j<(m+1)^2-3 →
      (∃ H : ℕ×ℕ→ℝ, Summable H ∧ (∀ p,0≤H p) ∧ ∀ p z, z∈closedRectangle a b h →
        ‖iteratedDeriv j (F.particle p.1 (p.2+1)) z‖≤H p) ∧
      ContinuousOn (F.derivativeTrace j) (closedRectangle a b h) ∧
      ∀ z∈openRectangle a b h,iteratedDeriv j F.totalPowers z=F.derivativeTrace j z) ∧
    (Even (m+1) → ∃ K : ℝ,0≤K ∧ ∀ x∈closedRectangle a b h,∀ y∈closedRectangle a b h,
      0<‖y-x‖ → ‖y-x‖≤1 → ‖F.derivativeTrace (maxTailOrder (m+1)) y-
        F.derivativeTrace (maxTailOrder (m+1)) x‖≤K*Real.sqrt ‖y-x‖) ∧
    (Odd (m+1) → ∃ K : ℝ,0≤K ∧ ∀ x∈closedRectangle a b h,∀ y∈closedRectangle a b h,
      0<‖y-x‖ → ‖y-x‖≤1 → ‖F.derivativeTrace (maxTailOrder (m+1)) y-
        F.derivativeTrace (maxTailOrder (m+1)) x‖≤K*‖y-x‖*Real.log (Real.exp 1/‖y-x‖)) ∧
    (∀ j : ℕ,j<maxTailOrder (m+1) → ∃ K : ℝ,0≤K ∧ ∀ x∈closedRectangle a b h,
      ∀ y∈closedRectangle a b h,‖F.derivativeTrace j y-F.derivativeTrace j x‖≤K*‖y-x‖) := by
  let A := F.collar hm hab hh
  refine ⟨F.particle_estimate hm hab hh,?_,?_,?_,?_,?_⟩
  · intro z hz
    exact A.fullSum_analytic hm ((interior_closedRectangle a b h).symm ▸ hz)
  · intro j hj
    obtain ⟨hc,hd⟩ := A.continuous_closed_collar_jet hm hj
    exact ⟨F.normal_jet_majorant hm hab hh hj,hc,fun _ hz => hd _ ((interior_closedRectangle a b h).symm ▸ hz)⟩
  · exact fun he => A.boundaryJet_sqrt_modulus hm he (convex_closedRectangle a b h)
  · exact fun ho => A.boundaryJet_log_modulus hm ho (convex_closedRectangle a b h)
  · exact fun _ hj => A.lower_boundaryJet_lipschitz hm hj (convex_closedRectangle a b h)

end
end LinIsing.UISDC.Transfer.SourceData
