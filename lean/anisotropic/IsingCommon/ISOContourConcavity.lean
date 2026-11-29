import IsingCommon.ISODispersionJet
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The actual leading interior term of (5), uniformly on a compact
energy-angle cylinder, and all physical lattice slopes B/A in [0,1].
ISO 239–257 and 296–299. -/
namespace LinIsing.ISO

noncomputable section
open Set Metric
open scoped Topology BigOperators

theorem phaseCurvature_joint_continuousAt {x r : ℝ} (hx : 0<x) (h2 : x<2) (hr : |r|<endpointAngle x) :
    ContinuousAt (fun a : ℝ × ℝ => phaseCurvature a.1 a.2) (x,r) := by
  have h := interior_phase hx h2 hr
  have hg : Continuous (fun a : ℝ × ℝ => boundaryPhase a.1 a.2) := by unfold boundaryPhase; fun_prop
  have hn : Real.sin (boundaryPhase x r)≠0 := (Real.sin_pos_of_pos_of_lt_pi h.1 h.2.1).ne'
  unfold phaseCurvature
  apply ContinuousAt.div
  · fun_prop
  · exact ((Real.continuous_sin.comp hg).pow 3).continuousAt
  · exact pow_ne_zero 3 hn

theorem interior_phase_linear_bound {K : Set ℝ} {l b : ℝ} (hK : IsCompact K) (hne : K.Nonempty) (hlb : l≤b)
    (hE : ∀ x∈K,0<x ∧ x<2) (hstrip : ∀ x∈K, ∀ r∈Icc l b, |r|<endpointAngle x) :
    ∃ a : ℝ, 0<a ∧ ∀ x∈K, ∀ r∈Icc l b, ∀ c∈Icc l b,
      a*(r-c)^2 ≤ (r-c)*(phaseSlope x c-phaseSlope x r) := by
  let M := K ×ˢ Icc l b
  let f := fun t : ℝ × ℝ => -phaseCurvature t.1 t.2
  have hf : ContinuousOn f M := fun t ht =>
    (phaseCurvature_joint_continuousAt (hE _ ht.1).1 (hE _ ht.1).2 (hstrip _ ht.1 _ ht.2)).neg.continuousWithinAt
  obtain ⟨z,hz,hmin⟩ := (hK.prod isCompact_Icc).exists_isMinOn (hne.prod (Set.nonempty_Icc.mpr hlb)) hf
  have hz' : 0<f z := neg_pos.mpr (phaseCurvature_neg (hE _ hz.1).1 (hE _ hz.1).2 (hstrip _ hz.1 _ hz.2))
  refine ⟨f z,hz',?_⟩
  intro x hx r hr c hc
  have hseg (a b' : ℝ) (ha : a∈Icc l b) (hb : b'∈Icc l b) (hab : a<b') :
      f z*(b'-a) ≤ phaseSlope x a-phaseSlope x b' := by
    have hsub : Icc a b' ⊆ Icc l b := Icc_subset_Icc ha.1 hb.2
    have hd (w : ℝ) (hw : w∈Icc a b') := phaseSlope_hasDerivAt (hE _ hx).1 (hE _ hx).2 (hstrip _ hx _ (hsub hw))
    obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope (phaseSlope x) (phaseCurvature x) hab
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt) (fun y hy => hd y ⟨hy.1.le,hy.2.le⟩)
    have hmul := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he
    have hcmp := hmin (show (x,w)∈M from ⟨hx,hsub ⟨hw.1.le,hw.2.le⟩⟩)
    change f z≤ -phaseCurvature x w at hcmp
    nlinarith [mul_le_mul_of_nonneg_right hcmp (sub_nonneg.mpr hab.le)]
  rcases lt_trichotomy c r with h|h|h
  · have hs := hseg c r hc hr h
    nlinarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h.le)]
  · simp [h]
  · have hs := hseg r c hr hc h
    nlinarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h.le)]

theorem site_centers_full_slope {x : ℝ} (hx : 0<x) (h2 : x<2) {μ : ℝ} (hμ : μ∈Icc 0 1) :
    ∃ c∈Icc (-(Real.arccos (x/2))) 0, |c|<endpointAngle x ∧ phaseSlope x c=μ := by
  let d := Real.arccos (x/2)
  have hd0 : 0<d := Real.arccos_pos.mpr (by linarith)
  have hdπ : d<Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hcos : Real.cos d=x/2 := Real.cos_arccos (by linarith) (by linarith)
  have hdb : d<endpointAngle x := by
    unfold endpointAngle
    apply Real.arccos_lt_arccos
    · linarith
    · linarith
    · linarith
  have hper (w : ℝ) (hw : w∈Icc (-d) 0) : |w|<endpointAngle x := by rw [abs_of_nonpos hw.2]; linarith [hw.1]
  have hsl0 : phaseSlope x 0=0 := by simp [phaseSlope]
  have hsd : phaseSlope x (-d)=1 := by
    have hs := (Real.sin_pos_of_pos_of_lt_pi hd0 hdπ).ne'
    have hp : boundaryPhase x (-d)=d := by unfold boundaryPhase; rw [Real.cos_neg,hcos,show x-x/2=x/2 by ring]
    simp [phaseSlope,hp,hs]
  have hc : ContinuousOn (phaseSlope x) (Icc (-d) 0) := fun w hw =>
    (phaseSlope_hasDerivAt hx h2 (hper w hw)).continuousAt.continuousWithinAt
  obtain ⟨c,hc',he⟩ := intermediate_value_Icc' (show -d≤0 by linarith) hc (by simpa [hsl0,hsd] using hμ)
  exact ⟨c,hc',hper c hc',he⟩

end
end LinIsing.ISO
