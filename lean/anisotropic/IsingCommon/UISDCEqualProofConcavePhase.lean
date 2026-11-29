import IsingCommon.UISDCEqualProofUnrotated
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen

/-! UISDC 1599–1609. On the literal punctured real chart the total
on-shell phase is strictly below its constant-configuration value. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Metric ISO
open scoped Topology BigOperators
set_option maxHeartbeats 600000

theorem strictly_concave_phase {x : ℝ} (hx : 0<x) (hx' : x<2) :
    StrictConcaveOn ℝ (Ioo (-endpointAngle x) (endpointAngle x)) (boundaryPhase x) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Ioo _ _)
  · exact fun r hr => (phase_hasDerivAt hx hx' (abs_lt.mpr hr)).continuousAt.continuousWithinAt
  · intro r hr
    have hr' : r ∈ Ioo (-endpointAngle x) (endpointAngle x):=interior_subset hr
    have H:=abs_lt.mpr hr'
    change deriv (deriv (boundaryPhase x)) r<0
    rw [second_derivative_phase hx hx' H]
    exact phaseCurvature_neg hx hx' H

theorem punctured_constant_phase {n : ℕ} (hn : 0<n) {x q : ℝ} (hx : 0<x) (hx' : x<2)
    (r : Fin n→ℝ) (hr : ∀ i,|r i|<endpointAngle x) (hz : ∑ i,(r i-q)=0)
    (hp : ∃ i,r i≠q) : (∑ i,boundaryPhase x (r i))<(n:ℝ)*boundaryPhase x q := by
  let w:=(n:ℝ)⁻¹
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hw : 0<w:=inv_pos.mpr hn'
  have hs : (∑ _i : Fin n,w)=1:=by simp [w,hn'.ne']
  have hr₀ : (∑ i,r i)=(n:ℝ)*q:=by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hz
    linarith
  have hsum : ∑ i,w*r i=q:=by rw [←Finset.mul_sum,hr₀,←mul_assoc,show w*(n:ℝ)=1 from inv_mul_cancel₀ hn'.ne',one_mul]
  have hne : ∃ i∈(Finset.univ : Finset (Fin n)),∃ j∈(Finset.univ : Finset (Fin n)),r i≠r j := by
    obtain ⟨i,hi⟩:=hp
    by_contra! h
    apply hi
    have H : ∑ j : Fin n,w*r j=∑ _j : Fin n,w*r i:=Finset.sum_congr rfl (fun j _ => congrArg (w*·) (h j (by simp) i (by simp)))
    rw [hsum,←Finset.sum_mul,hs,one_mul] at H
    exact H.symm
  have hj:=(strictly_concave_phase hx hx').lt_map_sum (t:=Finset.univ) (p:=r) (w:=fun _ => w)
    (fun _ _ => hw) hs (fun i _ => abs_lt.mp (hr i)) hne
  simp only [smul_eq_mul,hsum,←Finset.mul_sum] at hj
  rwa [show w*(∑ i,boundaryPhase x (r i))=(∑ i,boundaryPhase x (r i))/(n:ℝ) by dsimp [w];ring,
    div_lt_iff₀ hn',mul_comm (boundaryPhase x q)] at hj

end
end LinIsing.UISDC.Radial.Chart
