import IsingCommon.UISDCSpectrumCollinearEdges
import IsingCommon.UISDCSpectrumCollinearSquare

/-! UISDC 835–841. The polar identity gives an actual pair in the square,
including the case of a corner. -/
noncomputable section
namespace LinIsing.UISDC.SliceSpectrum
open Set Lines RegularFace

private theorem real_bounded_of_square {z : ℂ} {H L : ℝ} (he : z ^ 2 = (H : ℂ))
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hHL : H ≤ L^2) :
    ∃ y : ℝ, z = (y : ℂ) ∧ |y| ≤ L := by
  have hsq : z ^ 2 = (Real.sqrt H : ℂ)^2 := by rw [← Complex.ofReal_pow,Real.sq_sqrt hH,he]
  have hle := (Real.sqrt_le_iff).mpr ⟨hL,hHL⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with eq | eq
  · exact ⟨Real.sqrt H,eq,by simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hle⟩
  · exact ⟨-Real.sqrt H,by simpa using eq, by simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hle⟩

private theorem segment_pair {r y : ℝ} (h : |y| ≤ 1 + |r|) :
    ∃ a ∈ Icc (-1 : ℝ) 1, ∃ b ∈ Icc (-1 : ℝ) 1, y = a+r*b := by
  let a := y / (1 + |r|)
  have hr : 0 < 1 + |r| := by positivity
  have ha : |a| ≤ 1 := by
    rw [show |a| = |y| / (1 + |r|) by rw [show a = y/(1 + |r|) from rfl,abs_div,abs_of_pos hr]]
    exact (div_le_iff₀ hr).mpr (by simpa using h)
  have he : a * (1 + |r|) = y := div_mul_cancel₀ _ hr.ne'
  by_cases hp : 0 ≤ r
  · refine ⟨a,abs_le.mp ha,a,abs_le.mp ha,?_⟩
    rw [abs_of_nonneg hp] at he
    linear_combination -he
  · refine ⟨a,abs_le.mp ha,-a,abs_le.mp (by simpa using ha),?_⟩
    rw [abs_of_neg (lt_of_not_ge hp)] at he
    linear_combination -he

/-- In the original quantities the real square lies between zero and
(1 + |r|)^2, which supplies both a real direction and its length bound. -/
theorem collinear_unit_norm_spectral {K : Coupling} (hs : S K ≠ 0)
    (hcol : (Frontier.ratioB K).im = 0) (hp : ‖p K‖ = 1) :
    (A K / S K)^2 = ((1+(Frontier.ratioB K).re^2+
      2 * |(Frontier.ratioB K).re| * Real.cos (2*(S K).arg) : ℝ) : ℂ) ∧ K ∈ spectrum := by
  let r := (Frontier.ratioB K).re
  let c := Real.cos (2*(S K).arg)
  have hcast : (r:ℂ) = Frontier.ratioB K := Complex.ext rfl (by simpa using hcol.symm)
  have ht : T K = (r:ℂ)*S K := by rw [hcast,Frontier.ratioB,div_mul_cancel₀ _ hs]
  have hA : A K ^ 2 = (1+S K ^ 2)*(1+T K ^ 2) := by
    simp only [A,S,T,mul_pow,Complex.cosh_sq]
    ring
  have hpolar := SpectralCollinear.polar_square hs ht hA hp
  refine ⟨hpolar,?_⟩
  have hlo : -1 ≤ c := Real.neg_one_le_cos _
  have hhi : c ≤ 1 := Real.cos_le_one _
  have w : 0 ≤ 2 * |r| := by positivity
  have hnonneg : 0 ≤ 1+r^2+2 * |r| * c := by
    nlinarith only [mul_le_mul_of_nonneg_left hlo w,sq_nonneg (1 - |r|),sq_abs r]
  have hub : 1+r^2+2 * |r| * c ≤ (1 + |r|)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hhi w,sq_abs r]
  obtain ⟨y,hy,hybound⟩ := real_bounded_of_square hpolar hnonneg (by positivity : 0 ≤ 1 + |r|) hub
  obtain ⟨a,ha,b,hb,he⟩ := segment_pair hybound
  refine ⟨a,ha,b,hb,?_⟩
  have hh := (div_eq_iff hs).mp hy
  rw [he] at hh
  push_cast at hh
  rw [hh,ht]
  ring

theorem collinear_fixed_ratio_criterion {r : ℝ} (hr : 0 < r) {t : ℂ} (hx : t.re ≠ 0)
    (hcol : (Frontier.ratioB (slice r t)).im = 0) :
    t ∈ locus r ↔ ‖p (slice r t)‖ = 1 := by
  constructor
  · intro ht
    exact (collinear_spectral_line hr hx hcol ht).2.2.2.2.1
  · intro hp
    have hs : S (slice r t) ≠ 0 := nonzero_amplitude (by simpa using hx)
    exact (collinear_unit_norm_spectral hs hcol hp).2

end LinIsing.UISDC.SliceSpectrum
