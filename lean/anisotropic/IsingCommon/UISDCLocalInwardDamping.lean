import IsingCommon.UISDCLocalPhysicalSheet
import IsingCommon.UISDCLocalNegativeRay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The manuscript's real inward damping, directly from the imaginary part of the actual dispersion equation. The whole closed angular interval, including the forbidden endpoint, shares the same constant on a compact parameter set. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology

theorem imag_cosh_split (g : ℂ) : (cosh g).im=Real.sinh g.re*Real.sin g.im := by
  have h := Complex.cosh_add (x:=(g.re:ℂ)) (y:=(g.im:ℂ)*I)
  rw [Complex.re_add_im,Complex.cosh_mul_I,Complex.sinh_mul_I,←ofReal_cosh,←ofReal_sinh,←ofReal_cos,←ofReal_sin] at h
  rw [h]
  simp [Complex.mul_im,Complex.mul_re]
  exact congrArg₂ (·*·) (Complex.sinh_ofReal_re _) (Complex.sin_ofReal_re _)

theorem sinh_below_unit {u : ℝ} (hu : 0≤u) (h₁ : u≤1) : Real.sinh u≤Real.cosh 1*u := by
  rcases hu.eq_or_lt with h|h
  · simp [←h]
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope Real.sinh h Real.continuous_sinh.continuousOn Real.differentiable_sinh.differentiableOn
  rw [Real.deriv_sinh,Real.sinh_zero,sub_zero,sub_zero] at he
  rw [←(eq_div_iff h.ne').mp he]
  exact mul_le_mul_of_nonneg_right (Real.cosh_le_cosh.mpr (by rw [abs_of_pos hx.1,abs_one];exact hx.2.le.trans h₁)) hu

theorem raw_inward_damping (φ : ℝ) (B : ℂ→ℂ) {b : ℝ} (hb : 0<b) {ε q : ℝ}
    (hε : 0<ε) (h₁ : ε≤1) (hq : |q|≤Real.pi) (hB : (B (-(ε:ℂ))).im ≤ -b) :
    min (b*min 1 (2/Real.pi^2)/Real.cosh 1) (1/(1+Real.pi^2)) * (ε+q^2) ≤
      (edgeDispersion φ B (-(ε:ℂ)) (q:ℂ)).re := by
  let t := -(ε:ℂ)
  let W := edgeSpectral φ B t (q:ℂ)
  let g := edgeDispersion φ B t (q:ℂ)
  let k := min 1 (2/Real.pi^2)
  let S := ε+q^2
  have hk : 0<k := lt_min zero_lt_one (by positivity)
  have hS : 0≤S := add_nonneg hε.le (sq_nonneg _)
  have hangle : k*q^2 ≤ 1-Real.cos q := by
    have h := mul_le_mul_of_nonneg_right (min_le_right 1 (2/Real.pi^2)) (sq_nonneg q)
    linarith only [h,Real.cos_le_one_sub_mul_cos_sq hq]
  have hlin : k*S≤ε+(1-Real.cos q) := by
    have h := mul_le_mul_of_nonneg_right (min_le_left 1 (2/Real.pi^2)) hε.le
    dsimp only [S,k] at *
    linarith only [h,hangle,mul_add (min 1 (2/Real.pi^2)) ε (q^2),one_mul ε]
  have hbe : 0< -(B t).im := lt_of_lt_of_le hb (by linarith only [hB] : b≤ -(B t).im)
  have him : W.im= -(B t).im*(ε+(1-Real.cos q)) := by
    dsimp only [W,edgeSpectral]
    rw [←ofReal_cos]
    simp only [Complex.add_im,ofReal_im,zero_add,Complex.mul_im,t,neg_im,neg_re,ofReal_re,
      Complex.sub_im,one_im,sub_zero,neg_zero,add_zero,mul_zero,Complex.sub_re,one_re,Complex.add_re]
    ring
  have hw : b*k*S≤W.im := by
    rw [him,mul_assoc]
    exact mul_le_mul (by linarith only [hB] : b≤ -(B t).im) hlin (mul_nonneg hk.le hS) hbe.le
  have hg : 0<g.re := by
    apply (all_inward_angular_roots φ B (t:=t) _ _ q).2
    · change 0 < (B t*(-(ε:ℂ))).im
      simp only [Complex.mul_im,neg_im,neg_re,ofReal_im,ofReal_re,neg_zero,mul_zero,zero_add]
      exact mul_pos_of_neg_of_neg (neg_pos.mp hbe) (neg_lt_zero.mpr hε)
    · exact neg_pos.mp hbe
  have hW : W.im≤Real.sinh g.re := by
    have hC : (cosh g).im=W.im := congrArg Complex.im (cosh_arcoshLift W)
    rw [←hC,imag_cosh_split]
    exact (mul_le_mul_of_nonneg_left (Real.sin_le_one _) (Real.sinh_nonneg_iff.mpr hg.le)).trans_eq (mul_one _)
  by_cases hsmall : g.re≤1
  · have h := (hw.trans hW).trans (sinh_below_unit hg.le hsmall)
    calc _≤(b*k/Real.cosh 1)*S := mul_le_mul_of_nonneg_right (min_le_left _ _) hS
         _=b*k*S/Real.cosh 1 := by ring
         _≤_ := (div_le_iff₀ (Real.cosh_pos _)).mpr (by linarith only [h,mul_comm (Real.cosh 1) g.re])
  · have hs : S≤1+Real.pi^2 := by
      have hh := pow_le_pow_left₀ (abs_nonneg q) hq 2
      rw [sq_abs] at hh
      exact add_le_add h₁ hh
    calc _≤(1/(1+Real.pi^2))*S := mul_le_mul_of_nonneg_right (min_le_right _ _) hS
         _≤(1/(1+Real.pi^2))*(1+Real.pi^2) := mul_le_mul_of_nonneg_left hs (by positivity)
         _=1 := div_mul_cancel₀ _ (by positivity)
         _≤_ := le_of_not_ge hsmall

theorem compact_chart_imaginary_margin {s : ℕ} {F : Family s} (hF : Admissible F)
    {K : Set (Fin s→ℂ)} (hK : IsCompact K) (hsub : K⊆parameterSet F) :
    ∃ b>0,∃ r>0,∀ η∈K,∀ t∈ball (0:ℂ) r,(F.chart t η).im ≤ -b := by
  obtain ⟨_,_,_,_,_,hr,_,hh,_,β,hβ,hm⟩ := hF
  let U := ball (0:ℂ) F.radius ×ˢ parameterSet F
  let f := fun x : ℂ × (Fin s→ℂ) => (F.chart x.1 x.2).im
  have hU : IsOpen U := isOpen_ball.prod (parameterSet_isOpen _)
  have hc : ContinuousOn f U := Complex.continuous_im.comp_continuousOn hh.continuousOn
  have ho := hc.isOpen_inter_preimage hU (isOpen_Iio (a:=-(β/2)))
  have hs : ({0}:Set ℂ)×ˢ K ⊆ U∩f ⁻¹' Iio (-(β/2)) := by
    rintro ⟨t,η⟩ ⟨ht,hη⟩
    obtain rfl : t=0 := ht
    exact ⟨⟨mem_ball_self hr,hsub hη⟩,show (F.chart 0 η).im < -(β/2) by linarith only [hm η (hsub hη),hβ]⟩
  obtain ⟨V,Z,hV,_,h₀,hZ,h⟩ := generalized_tube_lemma isCompact_singleton hK ho hs
  obtain ⟨r,hr',hR⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h₀ (mem_singleton _)))
  exact ⟨β/2,half_pos hβ,r,hr',fun η hη t ht => (show f (t,η)< -(β/2) from (h ⟨hR ht,hZ hη⟩).2).le⟩

theorem physical_inward_damping {s : ℕ} {F : Family s} (hF : Admissible F)
    {K : Set (Fin s→ℂ)} (hK : IsCompact K) (hsub : K⊆parameterSet F) :
    ∃ r>0,∃ c>0,∀ η∈K,∀ ε : ℝ,0<ε → ε<r → ∀ q : ℝ,|q|≤Real.pi →
      c*(ε+q^2)≤(edgeDispersion (phase F) (fun t => F.chart t η) (-(ε:ℂ)) (q:ℂ)).re := by
  obtain ⟨b,hb,r,hr,h⟩ := compact_chart_imaginary_margin hF hK hsub
  let k := min 1 (2/Real.pi^2)
  have hk : 0<k := lt_min zero_lt_one (by positivity)
  refine ⟨min r 1,lt_min hr zero_lt_one,min (b*k/Real.cosh 1) (1/(1+Real.pi^2)),lt_min (div_pos (mul_pos hb hk) (Real.cosh_pos 1)) (by positivity),?_⟩
  intro η hη ε hε hε' q hq
  apply raw_inward_damping _ _ hb hε (hε'.le.trans (min_le_right _ _)) hq
  exact h η hη _ (by rw [mem_ball,dist_zero_right,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε];exact hε'.trans_le (min_le_left _ _))

end
end LinIsing.UISDC.Negative
