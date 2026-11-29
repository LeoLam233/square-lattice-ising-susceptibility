import IsingCommon.UISDCLocalWeightedBetaMeasures

/-! The full normalized angular perturbation and the physical complex beta
majorant, with Bochner integrability on the real constrained plane. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators

def angularError {d : ℕ} (a : ℝ) (θ : AngularSphere d) := Real.exp (a*(1+Fourth.W θ))-1

theorem angular_error_full {d : ℕ} (hd : 0<d) {a : ℝ} (ha : 0<a) :
    Integrable (angularError (d:=d) a) (angularLaw d) ∧ 0<(∫ θ : AngularSphere d,angularError a θ ∂angularLaw d) := by
  let : IsProbabilityMeasure (angularLaw d) := angularLaw_isProbability hd
  have hw : Continuous (fun θ : AngularSphere d => Fourth.W θ) := by unfold Fourth.W Fourth.P4;fun_prop
  have hi : Integrable (angularError (d:=d) a) (angularLaw d) := Continuous.integrable_of_hasCompactSupport (by unfold angularError;fun_prop) (HasCompactSupport.of_compactSpace _)
  refine ⟨hi,?_⟩
  have hbase : 0<Real.exp a-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have hle (θ : AngularSphere d) : Real.exp a-1≤angularError a θ := sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg ha.le (Fourth.W_nonneg θ)])) 1
  have hh := integral_mono (μ:=angularLaw d) (integrable_const _) hi hle
  simpa using hbase.trans_le (by simpa using hh : Real.exp a-1≤∫ θ : AngularSphere d,angularError a θ ∂angularLaw d)

theorem beta_angular_error_integrable {d : ℕ} (hd : 0<d) (j : ℕ) (hj : alpha (d+1)<(j:ℝ)+1) {a u : ℝ} (ha : 0<a) (hu : 0<u) :
    Integrable (fun v : constrainedPlane d => betaRealKernel d j a v*Fourth.angularLift (angularError u) v) (independentMeasure d) := by
  have hmass := positive_angular_mass hd j hj ha (angularError u)
  have hp := (positive_beta_real_mass hd j hj ha).2
  have hu' := (angular_error_full hd hu).2
  by_contra h
  exact (mul_pos hp hu').ne' (hmass.symm.trans (integral_undef h))

theorem beta_complex_le_doubled {d : ℕ} (j : ℕ) {h : ℂ} (ha : 0<h.re) (v : constrainedPlane d) :
    ‖physicalBetaKernel d j h v‖≤betaRealKernel d j (h.re/2) v := by
  let n := d+1
  let N : ℝ := n
  let Q := ‖v‖^2
  let D : ℂ := (tau n:ℂ)+h/(2*(n:ℂ))*((Q:ℝ):ℂ)
  let A := tau n+(h.re/2)/(2*N)*Q
  have hN : 0<N := by dsimp [N,n];positivity
  have hQ : 0≤Q := sq_nonneg _
  have ht : 0<tau n := IsingBulk.Anisotropic.NegativeDominance.tau_pos n (Nat.succ_pos _)
  have hA : 0<A := by unfold A;positivity
  have hD : D.re=tau n+h.re/(2*N)*Q := by
    change ((tau n:ℂ)+h/(2*(n:ℂ))*((Q:ℝ):ℂ)).re=_
    rw [show (2:ℂ)*(n:ℂ)=((2*N:ℝ):ℂ) by dsimp only [N];push_cast;rfl,
      Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.div_ofReal_re]
  have hle : A≤‖D‖ := by
    apply le_trans _ D.re_le_norm
    rw [hD]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith : h.re/2≤h.re) (by positivity : 0≤2*N)) hQ)
  change ‖(planeVandermonde v:ℂ)/D^(j+1)‖≤planeVandermonde v/A^(j+1)
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (planeVandermonde_nonneg _)]
  exact div_le_div_of_nonneg_left (planeVandermonde_nonneg _) (pow_pos hA _) (pow_le_pow_left₀ hA.le hle _)

theorem physical_beta_kernel_integrable {d : ℕ} (hd : 0<d) (j : ℕ) (hj : alpha (d+1)<(j:ℝ)+1) {h : ℂ} (ha : 0<h.re) :
    Integrable (physicalBetaKernel d j h) (independentMeasure d) :=
  (physical_beta_value hd j hj ha).1

end
end LinIsing.UISDC.Negative
