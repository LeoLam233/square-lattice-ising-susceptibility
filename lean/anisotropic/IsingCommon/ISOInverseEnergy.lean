import IsingCommon.ISOTemperatureUnits
import IsingCommon.ISOSignedJets
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! Inverse coordinates for E=s+s⁻¹ and the actual images of the two
energy half-planes at nonaxis unit points. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology ComplexConjugate

theorem energy_on_unit {s : ℂ} (hs : ‖s‖=1) : energy s=(2*(s.re:ℂ)) := by
  have hn : Complex.normSq s=1 := by rw [Complex.normSq_eq_norm_sq,hs]; norm_num
  have hi : s⁻¹=conj s := by simp [Complex.inv_def,hn]
  unfold energy
  rw [hi]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  ring

theorem off_axes_energy_data {s : ℂ} (hs : offUnitAxes s) :
    0 < abs (2*s.re) ∧ abs (2*s.re)<2 := by
  have hi := off_axes_im hs
  have hn : Complex.normSq s=1 := by rw [Complex.normSq_eq_norm_sq,hs.1]; norm_num
  have hr : s.re≠0 := by
    intro h
    have hsq : s^2=-1 := by
      apply Complex.ext
      · rw [pow_two,Complex.mul_re]; rw [Complex.normSq_apply] at hn
        simp [h] at hn ⊢; linarith
      · simp [pow_two,Complex.mul_im,h]
    apply hs.2
    calc s^4=(s^2)^2 := by ring
         _=1 := by rw [hsq]; norm_num
  have hlt : |s.re|<1 := (Complex.abs_re_lt_norm.mpr hi).trans_eq hs.1
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact ⟨mul_pos (by norm_num) (abs_pos.mpr hr),by linarith⟩

theorem energy_derivative_nonzero {s : ℂ} (hs : offUnitAxes s) : AnalyticAt ℂ energy s ∧ deriv energy s≠0 := by
  have hn := off_axes_ne_zero hs
  have hd := (hasDerivAt_id s).add ((hasDerivAt_id s).inv hn)
  have hD : HasDerivAt energy (1-1/s^2) s := by simpa only [energy,Pi.add_apply,Pi.inv_apply,id_eq,neg_div,sub_eq_add_neg] using! hd
  refine ⟨analyticAt_id.add (analyticAt_id.inv hn),?_⟩
  rw [hD.deriv]
  intro h
  have h' : s^2=1 := by field_simp [hn] at h; linear_combination h
  apply hs.2
  calc s^4=(s^2)^2 := by ring
       _=1 := by rw [h']; norm_num

theorem energy_im_sign {s : ℂ} (hi : s.im≠0) :
    ((energy s).im*s.im<0 ↔ ‖s‖<1) ∧ (0<(energy s).im*s.im ↔ 1<‖s‖) := by
  have hs : s≠0 := fun h => hi (by simp [h])
  have hn : 0<‖s‖ := norm_pos_iff.mpr hs
  have hc : 0<s.im^2/‖s‖^2 := div_pos (sq_pos_of_ne_zero hi) (sq_pos_of_pos hn)
  have he : (energy s).im*s.im=(s.im^2/‖s‖^2)*(‖s‖^2-1) := by
    simp only [energy,Complex.add_im,Complex.inv_im,Complex.normSq_eq_norm_sq]
    field_simp [hn.ne']; ring
  have hneg : ‖s‖^2-1<0 ↔ ‖s‖<1 := by rw [sub_neg,sq_lt_one_iff₀ hn.le]
  have hpos : 0<‖s‖^2-1 ↔ 1<‖s‖ := by rw [sub_pos,one_lt_sq_iff₀ hn.le]
  simp only [he,mul_neg_iff,mul_pos_iff,hc,hc.not_gt,true_and,false_and,or_false,hneg,hpos,and_self]

def physicalHalf (p : Phase) (s : ℂ) : Bool :=
  match p with
  | .high => decide (s.im<0)
  | .low => decide (0<s.im)

theorem inverse_energy_chart {s : ℂ} (hs : offUnitAxes s) :
    ∃ φ : ℂ → ℂ,AnalyticAt ℂ φ (energy s) ∧ φ (energy s)=s ∧
      (∀ᶠ E in 𝓝 (energy s),energy (φ E)=E) ∧
      ∀ p : Phase,∀ᶠ E in 𝓝[energyHalf (physicalHalf p s)] (energy s),φ E∈complexDomain p := by
  obtain ⟨ha,hn⟩ := energy_derivative_nonzero hs
  let h := ha.hasStrictDerivAt
  let φ := h.localInverse _ _ _ hn
  have hφ : AnalyticAt ℂ φ (energy s) := ha.analyticAt_localInverse hn
  have hL := h.eventually_left_inverse hn
  have hR := h.eventually_right_inverse hn
  have h0 : φ (energy s)=s := hL.self_of_nhds
  refine ⟨φ,hφ,h0,hR,?_⟩
  intro p
  have hi := off_axes_im hs
  have hi' : ContinuousAt (fun E => (φ E).im) (energy s) := continuous_im.continuousAt.comp hφ.continuousAt
  have h₁ : ∀ᶠ E in 𝓝 (energy s),0<s.im*(φ E).im :=
    (continuousAt_const.mul hi').eventually (lt_mem_nhds (by change 0<s.im*(φ (energy s)).im; rw [h0]; exact mul_self_pos.mpr hi))
  filter_upwards [mem_nhdsWithin_of_mem_nhds h₁,mem_nhdsWithin_of_mem_nhds hR,
    self_mem_nhdsWithin (s:=energyHalf (physicalHalf p s))] with E hsame hright hE
  have hz : (φ E).im≠0 := by intro hh; simp [hh] at hsame
  have he := energy_im_sign hz
  rw [hright] at he
  rcases lt_or_gt_of_ne hi with hneg|hpos
  · have h' : (φ E).im<0 := neg_of_mul_pos_right hsame hneg.le
    cases p with
    | high =>
      have h'' : 0<E.im := by simpa [energyHalf,physicalHalf,hneg] using hE
      exact he.1.mp (mul_neg_of_pos_of_neg h'' h')
    | low =>
      have h'' : E.im<0 := by simpa [energyHalf,physicalHalf,hneg.not_gt] using hE
      exact he.2.mp (mul_pos_of_neg_of_neg h'' h')
  · have h' : 0<(φ E).im := pos_of_mul_pos_right hsame hpos.le
    cases p with
    | high =>
      have h'' : E.im<0 := by simpa [energyHalf,physicalHalf,hpos.not_gt] using hE
      exact he.1.mp (mul_neg_of_neg_of_pos h'' h')
    | low =>
      have h'' : 0<E.im := by simpa [energyHalf,physicalHalf,hpos] using hE
      exact he.2.mp (mul_pos h'' h')

end
end LinIsing.ISO
