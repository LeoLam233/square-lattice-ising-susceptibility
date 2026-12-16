import IsingCommon.UISDCLocalFourthMomentRecurrence
import IsingCommon.UISDCLocalFourthBinomial

/-! The exact binomial multiplier at half-integer or integer n/2, the
two ranges of dimensions, and the uniform exponential angular moment. -/
namespace LinIsing.UISDC.Fourth
noncomputable section
open MeasureTheory Set Filter IsingBulk.AnisoF002.NegativeHT.Angular
open scoped BigOperators

@[fun_prop] theorem W_continuous (d : ℕ) : Continuous (W (d:=d)) :=
  continuous_const.mul ((smooth_P4 d (k:=1)).continuous.comp continuous_subtype_val)

def expAverage (d : ℕ) (δ : ℝ) : ℝ := ∫ θ : AngularSphere d, Real.exp (δ*W θ) ∂angularLaw d

theorem moment_rising {d : ℕ} (hd : 0<d) (q : ℕ) :
    angularMoment d q≤(4/((d+1:ℕ):ℝ))^q*rising (((d+1:ℕ):ℝ)/2) q := by
  let n : ℝ := ((d+1:ℕ):ℝ)
  have hn : 0<n := by dsimp [n];positivity
  change _≤(4/n)^q*rising (n/2) q
  induction q with
  | zero => simp [moment_zero hd,rising]
  | succ q ih =>
    apply (simple_moment_recurrence hd q).trans
    apply (mul_le_mul_of_nonneg_left ih (by positivity : 0≤2+4*(q:ℝ)/n)).trans_eq
    rw [pow_succ,rising]
    field_simp
    ring

theorem exp_average_series {d : ℕ} (hd : 0<d) {δ : ℝ} (hδ : 0≤δ) :
    HasSum (fun q : ℕ => (δ^q/(q.factorial:ℝ))*angularMoment d q) (expAverage d δ) := by
  let : IsProbabilityMeasure (angularLaw d) := angularLaw_isProbability hd
  let n : ℝ := ((d+1:ℕ):ℝ)
  let f := fun q : ℕ => fun θ : AngularSphere d => (δ^q/(q.factorial:ℝ))*W θ^q
  let b := fun q : ℕ => (δ*n)^q/(q.factorial:ℝ)
  have hf (q : ℕ) : Continuous (f q) := continuous_const.mul ((W_continuous d).pow q)
  have hb (q : ℕ) (θ : AngularSphere d) : ‖f q θ‖≤b q := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (W_nonneg θ) (W_le_particles θ) q)
      (show 0≤δ^q/(q.factorial:ℝ) by positivity)
    have hz : 0≤f q θ := by dsimp [f]; exact mul_nonneg (by positivity) (pow_nonneg (W_nonneg θ) q)
    rw [Real.norm_of_nonneg hz]
    dsimp [b,n]
    rw [mul_pow]
    exact h.trans_eq (by ring)
  have hsum (θ : AngularSphere d) : HasSum (fun q => f q θ) (Real.exp (δ*W θ)) := by
    rw [Real.exp_eq_exp_ℝ]
    convert NormedSpace.expSeries_div_hasSum_exp (δ*W θ) using 1
    funext q
    dsimp [f]
    rw [mul_pow]
    ring
  have h := hasSum_integral_of_dominated_convergence (μ:=angularLaw d) (F:=f) (f:=fun θ => Real.exp (δ*W θ))
    (fun q _ => b q) (fun q => (hf q).aestronglyMeasurable) (fun q => Eventually.of_forall (hb q))
    (Eventually.of_forall (fun _ => Real.summable_pow_div_factorial (δ*n))) (integrable_const _)
    (Eventually.of_forall hsum)
  simpa only [f,angularMoment,expAverage,integral_const_mul] using h

theorem exact_exponential_bound {d : ℕ} (hd : 0<d) {δ : ℝ} (hδ : 0≤δ) (hlarge : 4*δ<((d+1:ℕ):ℝ)) :
    expAverage d δ ≤ (1-4*δ/((d+1:ℕ):ℝ))^(-((d+1:ℕ):ℝ)/2) := by
  let n : ℝ := ((d+1:ℕ):ℝ)
  have hn : 0<n := by dsimp [n];positivity
  have h := binomial_series (n/2) (t:=4*δ/n) (by positivity) ((div_lt_one hn).mpr hlarge)
  have hs := exp_average_series hd hδ
  rw [←hs.tsum_eq,show -((d+1:ℕ):ℝ)/2= -(n/2) by dsimp [n];ring,←h.tsum_eq]
  apply hs.summable.tsum_le_tsum _ h.summable
  intro q
  have hm := mul_le_mul_of_nonneg_left (moment_rising hd q) (show 0≤δ^q/(q.factorial:ℝ) by positivity)
  apply hm.trans_eq
  change δ^q/(q.factorial:ℝ)*((4/n)^q*rising (n/2) q)=rising (n/2) q*(4*δ/n)^q/(q.factorial:ℝ)
  rw [show 4*δ/n=δ*(4/n) by ring,mul_pow]
  ring

theorem large_binomial_bound {δ n : ℝ} (hδ : 0≤δ) (hn : 0<n) (hlarge : 8*δ≤n) :
    (1-4*δ/n)^(-n/2)≤Real.exp (4*δ) := by
  let u := 4*δ/n
  have hu : 0≤u := by dsimp [u];positivity
  have hu' : u≤1/2 := by dsimp [u];apply (div_le_iff₀ hn).2;linarith
  have h1 : 0<1-u := by linarith
  have he : 1-(1-u)⁻¹= -u/(1-u) := by field_simp;ring
  have hineq : -2*u≤1-(1-u)⁻¹ := by
    rw [he,le_div_iff₀ h1]
    nlinarith [mul_nonneg hu (by linarith : 0≤1-2*u)]
  have hl := hineq.trans (Real.one_sub_inv_le_log_of_pos h1)
  rw [Real.rpow_def_of_pos h1]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonpos_right hl (show -n/2≤0 by linarith)
  apply h.trans_eq
  dsimp [u]
  field_simp

theorem uniform_exp_bound {d : ℕ} (hd : 0<d) {δ : ℝ} (hδ : 0<δ) :
    expAverage d δ ≤ max (Real.exp (4*δ)) (Real.exp (8*δ^2)) := by
  let n : ℝ := ((d+1:ℕ):ℝ)
  by_cases hl : 8*δ≤n
  · have hl' : 4*δ<n := by linarith
    exact ((exact_exponential_bound hd hδ.le hl').trans (large_binomial_bound hδ.le (by positivity) hl)).trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    let : IsProbabilityMeasure (angularLaw d) := angularLaw_isProbability hd
    have hpt (θ : AngularSphere d) : Real.exp (δ*W θ)≤Real.exp (8*δ^2) := by
      apply Real.exp_le_exp.mpr
      have hw : W θ≤n := W_le_particles θ
      nlinarith [mul_nonneg hδ.le (by linarith : 0≤8*δ-W θ)]
    have h := integral_mono_of_nonneg (μ:=angularLaw d) (Eventually.of_forall (fun θ => (Real.exp_pos (δ*W θ)).le))
      (integrable_const (Real.exp (8*δ^2))) (Eventually.of_forall hpt)
    simpa [expAverage] using h

theorem manuscript_exponential_moment {δ : ℝ} (hδ : 0<δ) :
    ∃ C>0,∀ d : ℕ,2≤d →
      (∫ θ : AngularSphere d,(1+W θ)*Real.exp (δ*W θ) ∂angularLaw d)≤C := by
  let a := δ+1
  have ha : 0<a := by dsimp [a];linarith
  refine ⟨max (Real.exp (4*a)) (Real.exp (8*a^2)),lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _),?_⟩
  intro d hd
  have hp : 0<d := by omega
  let : IsProbabilityMeasure (angularLaw d) := angularLaw_isProbability hp
  apply le_trans _ (uniform_exp_bound hp ha)
  have hb (θ : AngularSphere d) : (1+W θ)*Real.exp (δ*W θ)≤Real.exp (a*W θ) := by
    rw [show a*W θ=W θ+δ*W θ by dsimp [a];ring,Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    simpa only [add_comm] using Real.add_one_le_exp (W θ)
  apply integral_mono_of_nonneg _ _ (Eventually.of_forall hb)
  · exact Eventually.of_forall (fun θ => mul_nonneg (by linarith [W_nonneg θ]) (Real.exp_pos _).le)
  · exact (Real.continuous_exp.comp (continuous_const.mul (W_continuous d))).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

end
end LinIsing.UISDC.Fourth
