import IsingCommon.UISDCReciprocalLowTaylor
import IsingCommon.UISDCFarLowSeries

/-! UISDC, lines 1159–1181. The normalized two-particle Haar integral
gives the limit 1/4. The sum of orders at least four and the physical
quarter-power prefactor are carried through in the reciprocal chart. -/

namespace LinIsing.UISDC.EqualRatio
noncomputable section

open Set Filter MeasureTheory Targets
open scoped Topology

def twoParticleHaarMean (ζ : ℂ) : ℂ :=
  ∫ q : ℝ in -Real.pi..Real.pi, (Real.sin q : ℂ)^2 * twoParticleFactor ζ q

theorem two_particle_haar_mean_bound {ζ : ℂ} (hζ : 8 < ‖ζ‖) :
    ‖twoParticleHaarMean ζ - (Real.pi : ℂ)‖ ≤
      ((2:ℝ)^21 / ‖ζ‖^2 + 4/‖ζ‖) * (2*Real.pi) := by
  have houter : 1 < ‖ζ‖ := by linarith
  have hs : Continuous (fun q : ℝ => (Real.sin q : ℂ)^2) :=
    (Complex.continuous_ofReal.comp Real.continuous_sin).pow 2
  have hI : (∫ q : ℝ in -Real.pi..Real.pi, (Real.sin q : ℂ)^2 * (twoParticleFactor ζ q - 1)) =
      twoParticleHaarMean ζ - (Real.pi : ℂ) := by
    simp_rw [mul_sub, mul_one]
    rw [intervalIntegral.integral_sub
      (f := fun q : ℝ => (Real.sin q : ℂ)^2 * twoParticleFactor ζ q)
      (g := fun q : ℝ => (Real.sin q : ℂ)^2)
      ((hs.mul (twoParticleFactor_continuous houter)).intervalIntegrable _ _)
      (hs.intervalIntegrable _ _), sin_sq_full_circle_complex, twoParticleHaarMean]
  have hp (q : ℝ) : ‖(Real.sin q : ℂ)^2 * (twoParticleFactor ζ q - 1)‖ ≤
      (2:ℝ)^21 / ‖ζ‖^2 + 4/‖ζ‖ := by
    have hsin : ‖(Real.sin q : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one q
    have hcos : ‖(Real.cos q : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one q
    have hterm : ‖4*(Real.cos q : ℂ)/ζ‖ ≤ 4/‖ζ‖ := by
      rw [norm_div, norm_mul, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right (by linarith) (norm_nonneg ζ)
    have hfactor := (norm_le_norm_sub_add (twoParticleFactor ζ q - 1) (4*(Real.cos q : ℂ)/ζ)).trans
      (add_le_add (twoParticleFactor_second_error hζ q) hterm)
    rw [norm_mul, norm_pow]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hsin) hfactor
      (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -Real.pi) (b := Real.pi) (fun q _ => hp q)
  rw [hI, show Real.pi - -Real.pi = 2*Real.pi by ring,
    abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)] at h
  exact h

private theorem eventually_large_inverse :
    ∀ᶠ w : ℂ in 𝓝[≠] 0, w ≠ 0 ∧ 64 < ‖w⁻¹‖ := by
  have hsmall : ∀ᶠ u : ℂ in 𝓝 0, ‖u‖ < 1/64 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by norm_num)
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin (s := {0}ᶜ)]
    with w hw hz
  refine ⟨hz, ?_⟩
  rw [norm_inv, ← one_div]
  apply (lt_div_iff₀ (norm_pos_iff.mpr (show w ≠ 0 from hz))).mpr
  linarith

theorem reciprocal_two_particle_leading :
    Tendsto (fun w : ℂ => isoCoefficient 2 w⁻¹ / w^4) (𝓝[≠] 0) (𝓝 (1/4)) := by
  have H : Tendsto (fun w : ℂ => twoParticleHaarMean w⁻¹ - (Real.pi : ℂ))
      (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (g := fun w : ℂ => ((2:ℝ)^21*‖w‖^2 + 4*‖w‖) * (2*Real.pi))
      (Eventually.of_forall (fun _ => norm_nonneg _))
    · filter_upwards [eventually_large_inverse] with w hw
      simpa only [norm_inv, inv_pow, div_inv_eq_mul] using
        two_particle_haar_mean_bound (ζ := w⁻¹) (by linarith [hw.2])
    · have hc : ContinuousAt (fun w : ℂ => ((2:ℝ)^21*‖w‖^2+4*‖w‖)*(2*Real.pi)) 0 := by
        fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have HI : Tendsto (fun w : ℂ => twoParticleHaarMean w⁻¹) (𝓝[≠] 0) (𝓝 (Real.pi : ℂ)) := by
    simpa using H.add_const (Real.pi : ℂ)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hlim : Tendsto (fun w : ℂ => twoParticleHaarMean w⁻¹ / (4*(Real.pi : ℂ)))
      (𝓝[≠] 0) (𝓝 (1/4)) := by
    have h := HI.div_const (4*(Real.pi : ℂ))
    simpa only [show (Real.pi : ℂ)/(4*(Real.pi : ℂ)) = 1/4 by field_simp] using h
  apply hlim.congr'
  filter_upwards [eventually_large_inverse] with w hw
  rw [far_two_integral (ζ := w⁻¹) (by linarith [hw.2]), inv_inv, twoParticleHaarMean]
  field_simp [hw.1]

theorem reciprocal_low_leading :
    Tendsto (fun w : ℂ => reciprocalLow w / w^4) (𝓝[≠] 0) (𝓝 (1/4)) := by
  let T := fun w : ℂ => (∑' k : ℕ, isoCoefficient (2*k+4) w⁻¹) / w^4
  have hT : Tendsto T (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (g := fun w : ℂ => (2*(32:ℝ)^16)*‖w‖^12)
      (Eventually.of_forall (fun _ => norm_nonneg _))
    · filter_upwards [eventually_large_inverse] with w hw
      have hbound := isotropic_far_tail_bound hw.2 (m := 4) (by omega)
      rw [norm_inv, div_inv_eq_mul] at hbound
      norm_num only [Nat.reducePow] at hbound
      dsimp only [T]
      rw [norm_div, norm_pow]
      calc
        _ ≤ (2*(32*‖w‖)^16)/‖w‖^4 :=
          div_le_div_of_nonneg_right hbound (by positivity)
        _ = _ := by field_simp [norm_ne_zero_iff.mpr hw.1]
    · have hc : ContinuousAt (fun w : ℂ => (2*(32:ℝ)^16)*‖w‖^12) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hP : DifferentiableAt ℂ (fun w : ℂ => (1-w^4)^(1/4:ℂ)) 0 := by
    apply DifferentiableAt.cpow
    · fun_prop
    · fun_prop
    · simp
  have h := (hP.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
    (reciprocal_two_particle_leading.add hT)
  apply (show Tendsto (fun w : ℂ => (1-w^4)^(1/4:ℂ) * (isoCoefficient 2 w⁻¹/w^4 + T w))
      (𝓝[≠] 0) (𝓝 (1/4)) by simpa using h).congr'
  filter_upwards [eventually_large_inverse] with w hw
  rw [reciprocalLow, ite_eq_right hw.1, isotropic_low_tail_identity hw.2, inv_inv]
  dsimp only [T]
  ring

end
end LinIsing.UISDC.EqualRatio
