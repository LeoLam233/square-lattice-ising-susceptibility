import IsingCommon.UISDCSpectrumPrincipalRoot

namespace LinIsing.UISDC.SpectralLens

/-- Ratio of the two transfer factors, with the two possible physical axis
scales left explicit so the same formula applies after the transfer-axis swap. -/
noncomputable def axisRatio (c d : ℝ) (z : ℂ) : ℂ :=
  Complex.sinh ((d : ℂ) * z) / Complex.sinh ((c : ℂ) * z)

theorem axes_lift {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {z : ℂ} (hz : z ≠ 0)
    (h₁ : |c * z.im| ≤ Real.pi / 2) (h₂ : |d * z.im| ≤ Real.pi / 2) :
    0 < (axisRatio c d z).re ∧
      AnalyticAt ℂ (fun w => principalHalf (axisRatio c d w)) z ∧
      0 < (principalHalf (axisRatio c d z)).re ∧
      principalHalf (axisRatio c d z) ^ 2 = axisRatio c d z := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hreal : (d / c) * (c * z.im) = d * z.im := by
    field_simp [hc.ne']
  have hcomplex : ((d / c : ℝ) : ℂ) * ((c : ℂ) * z) = (d : ℂ) * z := by
    push_cast
    field_simp [hc']
  have hpos := sinh_product_real_pos (r := d / c) (div_pos hd hc) (z := (c : ℂ) * z)
    (mul_ne_zero hc' hz) (by simpa [Complex.im_ofReal_mul] using h₁)
    (by simpa [Complex.im_ofReal_mul, hreal] using h₂)
  rw [hcomplex] at hpos
  obtain ⟨hs, _, hr⟩ := div_real_pos hpos
  have ha (e : ℝ) : AnalyticAt ℂ (fun w : ℂ => Complex.sinh ((e : ℂ) * w)) z :=
    Complex.analyticAt_sinh.comp (analyticAt_const.mul analyticAt_id)
  have hratio : AnalyticAt ℂ (axisRatio c d) z := (ha d).div (ha c) hs
  exact ⟨hr, principalHalf_analytic hratio hr, principalHalf_pos hr, principalHalf_sq _⟩

theorem positive_physical_seed {c d x : ℝ} (hc : 0 < c) (hd : 0 < d) (hx : 0 < x) :
    principalHalf (axisRatio c d (x : ℂ)) =
      (Real.sqrt (Real.sinh (d * x) / Real.sinh (c * x)) : ℂ) := by
  have hr : axisRatio c d (x : ℂ) = ((Real.sinh (d * x) / Real.sinh (c * x) : ℝ) : ℂ) := by
    simp [axisRatio]
  rw [hr]
  exact principalHalf_ofReal (div_pos (Real.sinh_pos_iff.mpr (mul_pos hd hx))
    (Real.sinh_pos_iff.mpr (mul_pos hc hx)))

end LinIsing.UISDC.SpectralLens
