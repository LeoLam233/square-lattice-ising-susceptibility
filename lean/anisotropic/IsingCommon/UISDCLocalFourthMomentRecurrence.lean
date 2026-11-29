import IsingCommon.UISDCLocalFourthRadialFlux

/-! Actual angular expectations and both manuscript moment inequalities,
obtained by the divergence theorem on the unit ball of the true hyperplane. -/
namespace LinIsing.UISDC.Fourth
noncomputable section
open MeasureTheory Set Metric Filter IsingBulk.AnisoF002.NegativeHT.Angular
open IsingBulk.AnisoF002.RegularTail
open scoped BigOperators ENNReal

def surfaceMoment (d q : ℕ) : ℝ :=
  ∫ θ : AngularSphere d,P4 θ.val^q*planeVandermonde θ.val ∂angularSurface d

def angularMoment (d q : ℕ) : ℝ := ∫ θ : AngularSphere d,W θ^q ∂angularLaw d

theorem moment_nonneg (d q : ℕ) : 0≤angularMoment d q :=
  integral_nonneg (fun θ => pow_nonneg (W_nonneg θ) _)

theorem moment_zero {d : ℕ} (hd : 0<d) : angularMoment d 0=1 := by
  let : IsProbabilityMeasure (angularLaw d) := angularLaw_isProbability hd
  simp [angularMoment]

theorem surfaceMoment_continuous (d q : ℕ) :
    Continuous (fun θ : AngularSphere d => P4 θ.val^q*planeVandermonde θ.val) :=
  (((smooth_P4 d (k:=1)).continuous.comp continuous_subtype_val).pow q).mul (continuous_angularWeight d)

theorem angularMoment_surface (d q : ℕ) :
    angularMoment d q=((angularWeighted d univ)⁻¹).toReal*((d+1:ℕ):ℝ)^q*surfaceMoment d q := by
  rw [angularMoment,angularLaw,integral_smul_measure,angularWeighted,
    integral_withDensity_eq_integral_toReal_smul ((continuous_angularWeight d).measurable.ennreal_ofReal)
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (angularWeight_nonneg _),smul_eq_mul,W,mul_pow]
  have he (θ : AngularSphere d) :
      angularWeight θ*(((d+1:ℕ):ℝ)^q*P4 θ.val^q)=((d+1:ℕ):ℝ)^q*(P4 θ.val^q*planeVandermonde θ.val) := by
    unfold angularWeight
    ring
  simp_rw [he]
  rw [integral_const_mul]
  rw [mul_assoc]
  rfl

theorem div_degree_identity (d q : ℕ) :
    (d:ℝ)+divDegree d q=((d+1:ℕ):ℝ)^2+4*q+1 := by
  unfold divDegree
  push_cast
  have h := vandermonde_degree (d+1)
  push_cast at h
  linarith

theorem continuous_divergence {d : ℕ} {F : constrainedPlane d → constrainedPlane d} (hF : ContDiff ℝ 1 F) :
    Continuous (divergence F) := by
  let b := stdOrthonormalBasis ℝ (constrainedPlane d)
  simp_rw [show divergence F=fun x => ∑ i,inner ℝ (b i) (fderiv ℝ F x (b i)) from funext (divergence_in_basis b F)]
  apply continuous_finsetSum
  intro i _
  exact (innerSL ℝ (b i)).continuous.comp ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)

theorem surface_moment_inequality {d : ℕ} (hd : 0<d) (q : ℕ) :
    ((d:ℝ)+divDegree d q)*surfaceMoment d (q+1)≤
      (2*((d+1:ℕ):ℝ)-3/((d+1:ℕ):ℝ)+4*q)*surfaceMoment d q := by
  have h := (ball_divergence_radial hd q).symm.trans (moment_unit_ball_flux hd q)
  simp_rw [moment_flux] at h
  change _ / ((d:ℝ)+divDegree d q)=surfaceMoment d (q+1) at h
  have hp : 0<(d:ℝ)+divDegree d q := by positivity
  have he := (div_eq_iff hp.ne').mp h
  rw [mul_comm,←he]
  let C := 2*((d+1:ℕ):ℝ)-3/((d+1:ℕ):ℝ)+4*q
  change _≤C*surfaceMoment d q
  rw [surfaceMoment,←integral_const_mul]
  apply integral_mono
  · exact ((continuous_divergence (smooth_momentField d q (k:=1))).comp continuous_subtype_val).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  · exact ((continuous_const.mul (surfaceMoment_continuous d q))).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  · intro θ
    simpa only [C,mul_assoc] using sphere_divergence_bound q θ

theorem exact_moment_recurrence {d : ℕ} (hd : 0<d) (q : ℕ) :
    angularMoment d (q+1)≤(((d+1:ℕ):ℝ)*(2*((d+1:ℕ):ℝ)-3/((d+1:ℕ):ℝ)+4*q)/
      (((d+1:ℕ):ℝ)^2+4*q+1))*angularMoment d q := by
  let B := (d:ℝ)+divDegree d q
  let C := 2*((d+1:ℕ):ℝ)-3/((d+1:ℕ):ℝ)+4*q
  have hB : 0<B := by dsimp [B];positivity
  have h : surfaceMoment d (q+1)≤C/B*surfaceMoment d q := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hB]
    simpa only [C,B,mul_comm] using surface_moment_inequality hd q
  rw [angularMoment_surface,angularMoment_surface,←div_degree_identity]
  apply (mul_le_mul_of_nonneg_left h (by positivity :
    0≤((angularWeighted d univ)⁻¹).toReal*((d+1:ℕ):ℝ)^(q+1))).trans_eq
  dsimp [B,C]
  rw [pow_succ]
  ring

theorem simple_moment_recurrence {d : ℕ} (hd : 0<d) (q : ℕ) :
    angularMoment d (q+1)≤(2+4*q/((d+1:ℕ):ℝ))*angularMoment d q := by
  apply (exact_moment_recurrence hd q).trans
  apply mul_le_mul_of_nonneg_right _ (moment_nonneg _ _)
  let n : ℝ := ((d+1:ℕ):ℝ)
  change n*(2*n-3/n+4*q)/(n^2+4*q+1)≤2+4*q/n
  have hn : 0<n := by dsimp [n];positivity
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2+4*q/n)*n^2 := by field_simp; nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) q]) (by positivity)

end
end LinIsing.UISDC.Fourth
