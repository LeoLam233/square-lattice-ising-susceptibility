import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic

/-! The ordinary positive-real beta integral in the radial variable u=Q.
The substitution u ↦ u/(w+u) is onto (0,1), with its actual Jacobian. -/
namespace LinIsing.UISDC.Beta
noncomputable section
open Set MeasureTheory
open scoped Topology

def radialKernel (α : ℝ) (p : ℕ) (w : ℂ) (u : ℝ) : ℂ :=
  ((u^(α-1) : ℝ) : ℂ) / (w+(u:ℂ))^p

def betaConstant (α : ℝ) (p : ℕ) : ℝ :=
  Real.Gamma α * Real.Gamma ((p:ℝ)-α) / Real.Gamma p

private theorem substitution_factor {u w : ℝ} (hu : 0<u) (hw : 0<w) (α : ℝ) (p : ℕ) :
    (w/(w+u)^2) * ((u/(w+u))^(α-1)*(1-u/(w+u))^((p:ℝ)-α-1)) =
      w^((p:ℝ)-α) * (u^(α-1)/(w+u)^p) := by
  have h : 0<w+u := add_pos hw hu
  have hv : 1-u/(w+u)=w/(w+u) := by field_simp; ring
  rw [hv, Real.div_rpow hu.le h.le, Real.div_rpow hw.le h.le]
  set q := w+u
  have hnp : q^(p:ℝ) = q^2 * q^(α-1)*q^((p:ℝ)-α-1) := by
    rw [←Real.rpow_two, ←Real.rpow_add h, ←Real.rpow_add h]
    congr 1
    ring
  rw [Real.rpow_natCast] at hnp
  have hwp : w^((p:ℝ)-α) = w*w^((p:ℝ)-α-1) := by
    nth_rw 2 [←Real.rpow_one w]
    rw [←Real.rpow_add hw]
    congr 1
    ring
  rw [hnp,hwp]
  have hpow₁ := (Real.rpow_pos_of_pos h (α-1)).ne'
  have hpow₂ := (Real.rpow_pos_of_pos h ((p:ℝ)-α-1)).ne'
  field_simp

/-- For every real shape, the actual ordinary beta integral gives the
normalization of the radial distribution on the entire positive axis. -/
theorem radial_integral_positive {α w : ℝ} (hα : 0<α) (hw : 0<w) (p : ℕ)
    (hp : α < (p:ℝ)) :
    (∫ u in Ioi (0:ℝ), radialKernel α p w u) =
      (betaConstant α p : ℂ) * (w:ℂ)^((α:ℂ)-(p:ℂ)) := by
  let φ := fun u : ℝ => u/(w+u)
  let F := fun x : ℝ => (x:ℂ)^((α:ℂ)-1)*(1-(x:ℂ))^(((p:ℝ)-α:ℝ)-1 : ℂ)
  have hd : ∀ u ∈ Ioi (0:ℝ), HasDerivWithinAt φ (w/(w+u)^2) (Ioi 0) u := by
    intro u hu
    have hn := (add_pos hw hu).ne'
    have hφ := (hasDerivAt_id u).div ((hasDerivAt_id u).const_add w) hn
    convert hφ.hasDerivWithinAt using 1
    · rfl
    · simp
  have hj : InjOn φ (Ioi (0:ℝ)) := by
    intro x hx y hy he
    change x/(w+x)=y/(w+y) at he
    have heq := (div_eq_div_iff ((add_pos hw hx).ne') ((add_pos hw hy).ne')).mp he
    nlinarith
  have him : φ '' Ioi (0:ℝ) = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨div_pos hu (add_pos hw hu), (div_lt_one (add_pos hw hu)).mpr (by linarith)⟩
    · intro hx
      have h1 := sub_pos.mpr hx.2
      refine ⟨w*x/(1-x), div_pos (mul_pos hw hx.1) h1, ?_⟩
      dsimp [φ]
      field_simp
      ring
  have hbg : Complex.betaIntegral α ((p:ℝ)-α) = (betaConstant α p : ℂ) := by
    have hΓ := Complex.Gamma_mul_Gamma_eq_betaIntegral
      (s := (α:ℂ)) (t := (((p:ℝ)-α:ℝ):ℂ)) hα (sub_pos.mpr hp)
    have hsum : (α:ℂ) + (((p:ℝ)-α:ℝ):ℂ) = ((p:ℝ):ℂ) := by push_cast; ring
    rw [hsum, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hΓ
    have hπ : (Real.Gamma p:ℂ)≠0 := by exact_mod_cast (Real.Gamma_pos_of_pos (hα.trans hp)).ne'
    unfold betaConstant
    push_cast
    apply (eq_div_iff hπ).mpr
    rw [mul_comm]
    simpa only [Complex.ofReal_sub, Complex.ofReal_natCast] using hΓ.symm
  have hreal (u : ℝ) (hu : u ∈ Ioi (0:ℝ)) : |w/(w+u)^2| • F (φ u) =
      ((w^((p:ℝ)-α):ℝ):ℂ)*radialKernel α p w u := by
    have huz := (add_pos hw hu)
    have hleft : 0 < φ u := div_pos hu huz
    have hright : 0 < 1-φ u := sub_pos.mpr ((div_lt_one huz).mpr (by linarith))
    have he : (1:ℂ)-(φ u:ℂ) = ((1-φ u:ℝ):ℂ) := by push_cast; rfl
    have h1 : (α:ℂ)-1 = ((α-1:ℝ):ℂ) := by push_cast; rfl
    have h2 : (((p:ℝ)-α:ℝ):ℂ)-1 = (((p:ℝ)-α-1:ℝ):ℂ) := by push_cast; rfl
    rw [abs_of_pos (div_pos hw (sq_pos_of_pos huz)), Complex.real_smul]
    dsimp only [F]
    rw [he,h1,h2, ←Complex.ofReal_cpow hleft.le, ←Complex.ofReal_cpow hright.le]
    unfold radialKernel
    exact_mod_cast substitution_factor hu hw α p
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hj F
  rw [him, setIntegral_congr_fun measurableSet_Ioi hreal, integral_const_mul] at hsub
  change (∫ x in Ioo (0:ℝ) 1, F x) = _ at hsub
  have hbet : (∫ x in Ioo (0:ℝ) 1, F x) = Complex.betaIntegral α ((p:ℝ)-α) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1), integral_Ioc_eq_integral_Ioo]
    simp only [F, Complex.ofReal_sub, Complex.ofReal_natCast]
  rw [hbet, hbg] at hsub
  have hpow : (w:ℂ)^((α:ℂ)-(p:ℂ)) = (((w^((p:ℝ)-α))⁻¹:ℝ):ℂ) := by
    have he : (α:ℂ)-(p:ℂ) = ((-((p:ℝ)-α):ℝ):ℂ) := by push_cast; ring
    rw [he, ←Complex.ofReal_cpow hw.le, Real.rpow_neg hw.le]
  have hnon : ((w^((p:ℝ)-α):ℝ):ℂ)≠0 := by exact_mod_cast (Real.rpow_pos_of_pos hw _).ne'
  rw [hpow, Complex.ofReal_inv, hsub]
  field_simp

end
end LinIsing.UISDC.Beta
