import IsingCommon.UISDCEqualProofBudgetManuscript
import IsingCommon.UISDCEqualProofFinite
import IsingCommon.ISOTailOnRay

/-! UISDC 1570–1578 and 1949–1955. The signed N-indexed absolute series
with its positive-particle cutoff is the thermal parity enumeration. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric Asymptotics ISO EqualRatio
open IsingManuscript.UISDC
open scoped Topology BigOperators
set_option maxHeartbeats 1000000

def physicalPhase (high : Bool) : ISO.Phase := if high then .high else .low

theorem same_parity_number (high : Bool) (m : ℕ) : nAt high m=particleNumber (physicalPhase high) m := by
  cases high <;> rfl

theorem parity_tail_exact (high neg : Bool) {n : ℕ} (hn : 0<n)
    (hp : (n%2=1 ↔ high=true)) {w : ℂ} (hw : w∈slitEnergySet) :
    Collar.tail (some high) (n+2) (fun N => Angular.signedIsotropicCoefficient N neg) w=
      tailEnergy (physicalPhase high) (momentumCharacter neg) n w := by
  let u:=fun N => if Collar.keep (some high) (n+2) N then Angular.signedIsotropicCoefficient N neg w else 0
  have hmap : Function.Injective (nAt high) := by
    intro i j H
    cases high <;> simp [nAt] at H <;> omega
  have hsupport : Function.support u ⊆ Set.range (nAt high) := by
    intro N hN
    have hk : Collar.keep (some high) (n+2) N=true := by
      by_contra h
      exact hN (by simp [u,h])
    simp only [Collar.keep,Bool.and_eq_true,decide_eq_true_eq] at hk
    cases high with
    | true =>
      refine ⟨N/2,?_⟩
      simp only [nAt,ite_true]
      have H:=hk.2.mpr rfl
      omega
    | false =>
      refine ⟨N/2-1,?_⟩
      simp only [nAt,Bool.false_eq_true,ite_false]
      have H : N%2≠1:=fun h => Bool.false_ne_true (hk.2.mp h)
      omega
  change (∑' N,u N)=_
  rw [←hmap.tsum_eq hsupport]
  apply tsum_congr
  intro m
  have hs:=signed_common_coefficient hw (nAt high m) neg
  have hchar : Collar.keep (some high) (n+2) (nAt high m)=decide (n<nAt high m) := by
    cases high <;> simp [nAt,Collar.keep] at hp ⊢ <;> omega
  unfold u
  rw [hchar,hs,←same_parity_number]
  simp

theorem next_cutoff_budget (n : ℕ) (hn : 2≤n) : radialDerivativeOrder n≤highestTailDerivative (n+2) := by
  apply (highestTailDerivative_spec (n:=n+2) (by omega)).mp
  have h : 2*radialDerivativeOrder n≤n^2-1 := by unfold radialDerivativeOrder;omega
  have he : (n+2)^2=n^2+4*n+4 := by ring
  omega

end
end LinIsing.UISDC.Radial.Chart
