import IsingCommon.ISOAlgebra
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The actual pole lattice of each angular Cauchy entry after common
complex translation. All bounds are independent of N and of the chosen pair. -/
namespace LinIsing.ISO

noncomputable section
open Set Metric Filter
open scoped Topology

def angularGap (a t : ℂ) : ℂ := 1 - Complex.exp ((a+2*t)*Complex.I)

def angularPole (a : ℂ) (k : ℤ) : ℂ := (k : ℂ)*(Real.pi : ℂ)-a/2

theorem angularGap_zero_iff (a t : ℂ) : angularGap a t = 0 ↔ ∃ k : ℤ, t = angularPole a k := by
  rw [angularGap,sub_eq_zero,eq_comm,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    have h : (a+2*t)*Complex.I = (2*(k : ℂ)*(Real.pi : ℂ))*Complex.I := by rw [hk]; ring
    have h' := mul_right_cancel₀ Complex.I_ne_zero h
    unfold angularPole
    linear_combination (norm := ring_nf) h'/2
  · rintro ⟨k,rfl⟩
    refine ⟨k,?_⟩
    unfold angularPole
    ring

theorem angularGap_factor_at_pole {a t₀ : ℂ} (hp : angularGap a t₀ = 0) (t : ℂ) :
    angularGap a t = 1-Complex.exp (2*Complex.I*(t-t₀)) := by
  have h₀ : Complex.exp ((a+2*t₀)*Complex.I) = 1 := (sub_eq_zero.mp hp).symm
  unfold angularGap
  rw [show (a+2*t)*Complex.I=(a+2*t₀)*Complex.I+2*Complex.I*(t-t₀) by ring,
      Complex.exp_add,h₀,one_mul]

def reciprocalSecant (w : ℂ) : ℂ := - (2*Complex.I)*dslope Complex.exp 0 (2*Complex.I*w)

theorem reciprocalSecant_identity (w : ℂ) : 1-Complex.exp (2*Complex.I*w) = w*reciprocalSecant w := by
  have hh : (2*Complex.I*w)*dslope Complex.exp 0 (2*Complex.I*w) = Complex.exp (2*Complex.I*w)-1 := by
    simpa using sub_smul_dslope Complex.exp 0 (2*Complex.I*w)
  unfold reciprocalSecant
  linear_combination hh

theorem reciprocalSecant_continuous : Continuous reciprocalSecant := by
  have hd : Continuous (dslope Complex.exp 0) := continuous_iff_continuousAt.mpr fun w => by
    by_cases hw : w = 0
    · subst w; exact continuousAt_dslope_same.mpr (Complex.hasDerivAt_exp _).differentiableAt
    · exact (continuousAt_dslope_of_ne hw).mpr Complex.continuous_exp.continuousAt
  exact continuous_const.mul (hd.comp (continuous_const.mul continuous_id))

theorem reciprocalSecant_nonzero {r : ℝ} (hr : r < Real.pi/8) {w : ℂ} (hw : ‖w‖ ≤ 3*r) :
    reciprocalSecant w ≠ 0 := by
  by_cases hz : w=0
  · subst w
    simp [reciprocalSecant,Complex.deriv_exp,Complex.I_ne_zero]
  · intro hf
    have h := reciprocalSecant_identity w
    rw [hf,mul_zero] at h
    have hEq : Complex.exp (2*Complex.I*w) = Complex.exp 0 := by simpa using (sub_eq_zero.mp h).symm
    have hn : ‖2*Complex.I*w‖ < Real.pi := by
      rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one]
      linarith [Real.pi_pos]
    have hi := (Complex.abs_im_le_norm (2*Complex.I*w)).trans_lt hn
    have he := Complex.exp_inj_of_neg_pi_lt_of_le_pi (abs_lt.mp hi).1 (abs_lt.mp hi).2.le
      (y := 0) (by simpa using Real.pi_pos) (by simpa using Real.pi_pos.le) hEq
    exact hz ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero))

theorem near_angular_pole_bound {r : ℝ} (hr : r < Real.pi/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a t₀ t : ℂ}, angularGap a t₀=0 → ‖t₀‖ < 2*r → ‖t‖ < r →
      ‖(angularGap a t)⁻¹‖ ≤ C*‖t-t₀‖⁻¹ := by
  let K := closedBall (0 : ℂ) (3*r)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hfun : ContinuousOn (fun w : ℂ => ‖(reciprocalSecant w)⁻¹‖) K :=
    (reciprocalSecant_continuous.continuousOn.inv₀ (fun w hw => reciprocalSecant_nonzero hr (by simpa [K] using hw))).norm
  obtain ⟨C,hC⟩ := hK.bddAbove_image hfun
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro a t₀ t hp ht₀ ht
  have hw : t-t₀ ∈ K := by
    rw [show K=closedBall 0 (3*r) by rfl,mem_closedBall,dist_zero_right]
    exact (norm_sub_le _ _).trans (by linarith)
  have hh := hC (mem_image_of_mem _ hw)
  rw [angularGap_factor_at_pole hp,reciprocalSecant_identity,mul_inv_rev,norm_mul,norm_inv (t-t₀)]
  exact mul_le_mul_of_nonneg_right (hh.trans (le_max_left _ _)) (inv_nonneg.mpr (norm_nonneg (t-t₀)))

def freeOfAngularPoles (M r : ℝ) : Set ℂ := closedBall 0 M ∩ ⋂ k : ℤ, {a | 2*r ≤ ‖angularPole a k‖}

theorem freeOfAngularPoles_compact (M r : ℝ) : IsCompact (freeOfAngularPoles M r) := by
  apply IsCompact.inter_right (isCompact_closedBall _ _)
  apply isClosed_iInter
  intro k
  apply isClosed_le continuous_const
  unfold angularPole
  fun_prop

theorem away_angular_pole_bound (M : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a t : ℂ}, ‖a‖ ≤ M → (∀ k, 2*r ≤ ‖angularPole a k‖) → ‖t‖ ≤ r →
      ‖(angularGap a t)⁻¹‖ ≤ C := by
  let K := freeOfAngularPoles M r ×ˢ closedBall (0 : ℂ) r
  have hk : IsCompact K := (freeOfAngularPoles_compact M r).prod (isCompact_closedBall _ _)
  have hcont : Continuous (fun w : ℂ × ℂ => angularGap w.1 w.2) := by unfold angularGap; fun_prop
  have hgap (w : ℂ × ℂ) (hw : w ∈ K) : angularGap w.1 w.2 ≠ 0 := by
    rintro hh
    obtain ⟨k,hk'⟩ := (angularGap_zero_iff _ _).mp hh
    have he : 2*r ≤ ‖angularPole w.1 k‖ := mem_iInter.mp hw.1.2 k
    have hs : ‖w.2‖ ≤ r := by simpa using hw.2
    rw [← hk'] at he
    linarith
  have hf : ContinuousOn (fun w : ℂ × ℂ => ‖(angularGap w.1 w.2)⁻¹‖) K :=
    (hcont.continuousOn.inv₀ hgap).norm
  obtain ⟨C,hC⟩ := hk.bddAbove_image hf
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro a t hM ha ht
  have hw : (a,t) ∈ K := ⟨⟨by simpa using hM,mem_iInter.mpr ha⟩,by simpa using ht⟩
  exact (hC (mem_image_of_mem _ hw)).trans (le_max_left _ _)

end
end LinIsing.ISO
