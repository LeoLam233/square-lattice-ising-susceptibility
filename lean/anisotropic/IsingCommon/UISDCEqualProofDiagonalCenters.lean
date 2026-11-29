import IsingCommon.UISDCEqualProofDiagonalArithmetic
import IsingCommon.UISDCEqualProofSharpManuscript

/-! UISDC 2013–2065. Attach the exact number-theoretic two-root result
to the constrained angular period. In the negative odd chart both
root variables are simultaneously sent to their ordinary-grid values. -/
namespace LinIsing.UISDC.Radial.Diagonal
noncomputable section
open Complex Set Filter Metric Asymptotics Arithmetic Chart ISO EqualRatio
open IsingManuscript.UISDC
open scoped Topology BigOperators ComplexConjugate
set_option maxHeartbeats 1200000

def firstNumber (high : Bool) (d : ℕ) := if high then d else Nat.lcm d 2

theorem diagonal_unit_grid {d : ℕ} {θ : ℝ} (high : Bool) (hζ : IsPrimitiveRoot (unitAngle θ) d) :
    onGrid .plus (firstNumber high d) θ := by
  change unitAngle θ^firstNumber high d=1
  cases high
  · exact (hζ.pow_eq_one_iff_dvd _).mpr (Nat.dvd_lcm_left d 2)
  · exact hζ.pow_eq_one

theorem diagonal_no_endpoint {d N : ℕ} {θ q : ℝ} (hd : 5≤d) (hd6 : d≠6)
    (hζ : IsPrimitiveRoot (unitAngle θ) d) (hN : 0<N) (hq : onGrid .plus N q) :
    2*Real.cos θ≠1+Real.cos q ∧ 2*Real.cos θ≠ -1+Real.cos q := by
  obtain ⟨h₁,h₂⟩:=integral_excludes_endpoint hd hd6 hN hζ hq
  have ht : exp ((q:ℂ)*I)+(exp ((q:ℂ)*I))⁻¹=2*(Real.cos q:ℂ):=unitAngle_trace q
  rw [unitAngle_trace,ht] at h₁ h₂
  constructor
  · intro h
    apply h₁
    have hh:=congrArg Complex.ofReal h
    simp only [ofReal_mul,ofReal_ofNat,ofReal_add,ofReal_one] at hh
    linear_combination hh
  · intro h
    apply h₂
    have hh:=congrArg Complex.ofReal h
    simp only [ofReal_mul,ofReal_ofNat,ofReal_add,ofReal_neg,ofReal_one] at hh
    linear_combination hh

theorem diagonal_trace_relation {θ q t : ℝ} (he : 2*Real.cos θ=Real.cos q+Real.cos t) :
    2*(unitAngle θ+(unitAngle θ)⁻¹)=(unitAngle q+(unitAngle q)⁻¹)+(unitAngle t+(unitAngle t)⁻¹) := by
  simp only [unitAngle_trace]
  have hh:=congrArg Complex.ofReal he
  simp only [ofReal_mul,ofReal_ofNat,ofReal_add] at hh
  linear_combination 2*hh

theorem diagonal_lower_grid {d N : ℕ} {θ q t : ℝ} (high : Bool) (hd : 5≤d) (hd6 : d≠6)
    (hζ : IsPrimitiveRoot (unitAngle θ) d) (hN : 0<N) (hpar : high=false → Even N)
    (hlo : N<firstNumber high d) (hq : onGrid .plus N q) (ht : onGrid .plus N t) :
    2*Real.cos θ≠Real.cos q+Real.cos t := by
  intro he
  have h : ∃ y z : ℂ,y^N=1 ∧ z^N=1 ∧ 2*(unitAngle θ+(unitAngle θ)⁻¹)=(y+y⁻¹)+(z+z⁻¹) :=
    ⟨_,_,hq,ht,diagonal_trace_relation he⟩
  cases high
  · exact primitive_diagonal_lower_even_grid_empty hd hd6 hN (hpar rfl) hlo hζ h
  · exact primitive_diagonal_lower_grid_empty hd hd6 hN hlo hζ h

theorem diagonal_first_cos {d : ℕ} {θ q t : ℝ} (high : Bool) (hd : 5≤d) (hd6 : d≠6)
    (hζ : IsPrimitiveRoot (unitAngle θ) d) (hq : onGrid .plus (firstNumber high d) q)
    (ht : onGrid .plus (firstNumber high d) t) (he : 2*Real.cos θ=Real.cos q+Real.cos t) :
    Real.cos q=Real.cos θ := by
  have H : unitAngle q=unitAngle θ ∨ unitAngle q=(unitAngle θ)⁻¹ := by
    cases high
    · exact (primitive_diagonal_even_center_iff hd hd6 hζ).mp ⟨hq,_,ht,diagonal_trace_relation he⟩
    · exact (primitive_diagonal_center_iff hd hd6 hζ).mp ⟨hq,_,ht,diagonal_trace_relation he⟩
  have htrace : unitAngle q+(unitAngle q)⁻¹=unitAngle θ+(unitAngle θ)⁻¹ := by
    rcases H with H|H
    · rw [H]
    · rw [H,inv_inv,add_comm]
  rw [unitAngle_trace,unitAngle_trace] at htrace
  exact Complex.ofReal_injective (mul_left_cancel₀ (by norm_num : (2:ℂ)≠0) htrace)

theorem reduced_diagonal_centers {d : ℕ} (high : Bool) {θ : ℝ} (hd : 5≤d) (hd6 : d≠6)
    (hζ : IsPrimitiveRoot (unitAngle θ) d) (hθ : θ∈Ioo 0 Real.pi) (hc : 0<Real.cos θ) (q : ℝ) :
    isCollision .plus (2*Real.cos θ) (firstNumber high d) q ↔ q=θ ∨ q= -θ := by
  have hb:=strict_cos_bounds hθ.1 hθ.2
  have hpos : 0<2*Real.cos θ:=by positivity
  have h2 : 2*Real.cos θ<2:=by linarith [hb.2]
  have hζn:=diagonal_unit_grid high hζ
  constructor
  · intro h
    have hh:=(interior_phase hpos h2 h.1).2.2
    have H:=diagonal_first_cos high hd hd6 hζ h.2.1 h.2.2 (by linarith)
    exact (abs_eq hθ.1.le).mp (Real.injOn_cos
      ⟨abs_nonneg q,(h.1.trans_le (Real.arccos_le_pi _)).le⟩ ⟨hθ.1.le,hθ.2.le⟩ ((Real.cos_abs _).trans H))
  · rintro (rfl|rfl)
    · exact (symmetric_collisions hpos hθ hθ (by ring) hζn hζn).1
    · exact (symmetric_collisions hpos hθ hθ (by ring) hζn hζn).2

theorem diagonal_signed_reflection (n : ℕ) (q : ℝ) :
    onGrid (momentumCharacter (reflectedMomentum n false)) n q ↔ onGrid .plus n (Real.pi-q) := by
  rcases Nat.even_or_odd n with h|h
  · simp only [reflectedMomentum,ite_eq_left h,momentumCharacter,Bool.false_eq_true,ite_false]
    change unitAngle q^n=1 ↔ unitAngle (Real.pi-q)^n=1
    rw [reflected_unit_angle,h.neg_pow,inv_pow,inv_eq_one]
  · simpa only [reflectedMomentum,ite_eq_right (Nat.not_even_iff_odd.mpr h),Bool.not_false,momentumCharacter,ite_true] using odd_shifted_grid h q

theorem diagonal_reflected_centers {d : ℕ} (high : Bool) {θ : ℝ} (hd : 5≤d) (hd6 : d≠6)
    (hζ : IsPrimitiveRoot (unitAngle θ) d) (hθ : θ∈Ioo 0 Real.pi) (hc : Real.cos θ<0) (q : ℝ) :
    let n:=firstNumber high d
    let α:=Real.pi-θ
    isCollision (momentumCharacter (reflectedMomentum n false)) (-(2*Real.cos θ)) n q ↔ q=α ∨ q= -α := by
  intro n α
  have hα : α∈Ioo 0 Real.pi:=⟨sub_pos.mpr hθ.2,sub_lt_self _ hθ.1⟩
  have hb:=strict_cos_bounds hθ.1 hθ.2
  have hpos : 0< -(2*Real.cos θ):=by linarith
  have h2 : -(2*Real.cos θ)<2:=by linarith [hb.1]
  have ha : onGrid (momentumCharacter (reflectedMomentum n false)) n α:=
    (diagonal_signed_reflection n α).mpr (by simpa [α] using diagonal_unit_grid high hζ)
  have he : -(2*Real.cos θ)=Real.cos α+Real.cos α:=by simp only [α,Real.cos_pi_sub];ring
  constructor
  · intro h
    let φ:=boundaryPhase (-(2*Real.cos θ)) q
    have hh:=(interior_phase hpos h2 h.1).2.2
    have hf : Real.cos φ= -(2*Real.cos θ)-Real.cos q:=hh
    have hsum : 2*Real.cos θ=Real.cos (Real.pi-q)+Real.cos (Real.pi-φ):=by rw [Real.cos_pi_sub,Real.cos_pi_sub,hf];ring
    have H:=diagonal_first_cos high hd hd6 hζ ((diagonal_signed_reflection n q).mp h.2.1)
      ((diagonal_signed_reflection n φ).mp h.2.2) hsum
    have H' : Real.cos q=Real.cos α:=by simpa only [α,Real.cos_pi_sub,neg_neg] using congrArg Neg.neg H
    exact (abs_eq hα.1.le).mp (Real.injOn_cos
      ⟨abs_nonneg q,(h.1.trans_le (Real.arccos_le_pi _)).le⟩ ⟨hα.1.le,hα.2.le⟩ ((Real.cos_abs _).trans H'))
  · have h:=symmetric_collisions hpos hα hα he ha ha
    rintro (rfl|rfl)
    exacts [h.1,h.2]

theorem two_complex_constants {x θ α : ℝ} {m : ℕ} {σ : Sign} (hx : 0<x) (h₂ : x<2)
    (hα : 0<α) (he : x=2*Real.cos α)
    (hc : ∀ q,isCollision σ x (m+1) q ↔ q=α ∨ q= -α) :
    (∑ q∈collisionCenters σ x m,energyChartAmplitude (m+1) θ
      (x*(1-Real.cos q*Real.cos (boundaryPhase x q))))=
      2*energyChartAmplitude (m+1) θ (x*(1-(Real.cos α)^2)) := by
  classical
  have hset : collisionCenters σ x m={α,-α}:=by ext q;simp only [collisionCenters_mem,hc,Finset.mem_insert,Finset.mem_singleton]
  have heq (q : ℝ) (hq : q∈collisionCenters σ x m) :
      x*(1-Real.cos q*Real.cos (boundaryPhase x q))=x*(1-(Real.cos α)^2):=by
    have h:=collisionCenters_mem.mp hq
    rw [(interior_phase hx h₂ h.1).2.2]
    rcases (hc q).mp h with rfl|rfl
    all_goals try rw [Real.cos_neg]
    all_goals rw [he]
    all_goals ring
  rw [Finset.sum_congr rfl (fun q hq => congrArg _ (heq q hq)),Finset.sum_const,hset]
  simp [Finset.card_insert_of_notMem,show α≠ -α by linarith,nsmul_eq_mul]

end
end LinIsing.UISDC.Radial.Diagonal
