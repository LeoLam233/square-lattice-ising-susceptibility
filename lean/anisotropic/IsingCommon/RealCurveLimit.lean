import IsingCommon.RealMeshLimit

/-! The physical radial variable and the logarithms of the multiplicative
normalizations, uniformly away from their real singularities. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open External Mesh Filter Set
open scoped BigOperators Real Topology
variable {q : Phase} {x y : ℝ}

def gPrime (x y θ : ℝ) := (Real.sqrt (realW x y θ ^ 2-1))⁻¹ * (realB x y * Real.sin θ)
def rPrime (x y θ : ℝ) := trueR x y θ * (-gPrime x y θ)
def logLeg (x y t θ : ℝ) := Real.log (1-t*trueR x y θ)
def logLegD (x y t θ : ℝ) := -(t*rPrime x y θ)/(1-t*trueR x y θ)
def logPair (x y θ φ : ℝ) := logLeg x y (trueR x y θ) φ
def logPairD (x y θ φ : ℝ) := -(rPrime x y θ*trueR x y φ)/(1-trueR x y θ*trueR x y φ)
def logPairM (x y θ φ : ℝ) := -(rPrime x y θ*rPrime x y φ)/(1-trueR x y θ*trueR x y φ)^2
def radialSet (x y : ℝ) := Icc 0 (trueR x y 0)

theorem radial_mem (h : realPhase q x y) (θ : ℝ) : trueR x y θ ∈ radialSet x y := by
  refine ⟨(trueR_pos _ _ _).le,?_⟩
  rw [trueR,trueR,Real.exp_le_exp,neg_le_neg_iff,gamma,gamma,
    Real.arcosh_le_arcosh (zero_lt_one.trans (realW_gt_one q h 0))
      (zero_lt_one.trans (realW_gt_one q h θ)),W_eq,W_eq,Real.cos_zero]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Real.cos_le_one _) (mul_pos
    (B_pos h.1) (D_pos h.2.1)).le) _

theorem radial_pole (h : realPhase q x y) {t : ℝ} (ht : t ∈ radialSet x y) (θ : ℝ) :
    0 < 1-t*trueR x y θ :=
  pole_small (ht.2.trans_lt (trueR_lt h _)) (trueR_lt h _) (trueR_pos _ _ _)

theorem W_cont (x y : ℝ) : Continuous (realW x y) := by unfold realW;fun_prop

theorem gamma_deriv (h : realPhase q x y) (θ : ℝ) :
    HasDerivAt (gamma x y) (gPrime x y θ) θ := by
  have e : HasDerivAt (realW x y) (realB x y * Real.sin θ) θ := by
    have k := ((Real.hasDerivAt_cos θ).const_mul (B x*D y)).const_sub (A x*C y)
    rw [show realW x y = (fun t => A x*C y-B x*D y*Real.cos t) from funext (W_eq x y),
      beta_eq]
    simpa only [mul_neg,neg_neg] using k
  exact (Real.hasDerivAt_arcosh (realW_gt_one q h θ)).comp θ e

theorem gamma_cont (h : realPhase q x y) : Continuous (gamma x y) :=
  continuous_iff_continuousAt.mpr fun x => (gamma_deriv h x).continuousAt

theorem R_deriv (h : realPhase q x y) (θ : ℝ) :
    HasDerivAt (trueR x y) (rPrime x y θ) θ := (gamma_deriv h θ).neg.exp

theorem R_cont (h : realPhase q x y) : Continuous (trueR x y) :=
  continuous_iff_continuousAt.mpr fun x => (R_deriv h x).continuousAt

theorem gPrime_cont (h : realPhase q x y) : Continuous (gPrime x y) := by
  unfold gPrime
  apply Continuous.mul
  · apply Continuous.inv₀
    · exact ((W_cont x y |>.pow 2).sub continuous_const).sqrt
    · intro θ
      exact (Real.sqrt_pos.mpr (by nlinarith [realW_gt_one q h θ] :
        0 < realW x y θ ^ 2 - 1)).ne'
  · fun_prop

theorem rPrime_cont (h : realPhase q x y) : Continuous (rPrime x y) :=
  (R_cont h).mul (gPrime_cont h).neg

theorem log_leg_deriv (h : realPhase q x y) {t : ℝ} (ht : t ∈ radialSet x y) (θ : ℝ) :
    HasDerivAt (logLeg x y t) (logLegD x y t θ) θ :=
  (((R_deriv h θ).const_mul t).const_sub 1).log (radial_pole h ht θ).ne'

theorem log_pair_deriv (h : realPhase q x y) (θ φ : ℝ) :
    HasDerivAt (fun t => logPair x y t φ) (logPairD x y θ φ) θ :=
  (((R_deriv h θ).mul_const (trueR x y φ)).const_sub 1).log
    (radial_pole h (radial_mem h θ) φ).ne'

theorem mixed_deriv (h : realPhase q x y) (θ φ : ℝ) :
    HasDerivAt (logPairD x y θ) (logPairM x y θ φ) φ := by
  have u := (R_deriv h φ)
  have a := (u.const_mul (rPrime x y θ)).neg.div
    ((u.const_mul (trueR x y θ)).const_sub 1) (radial_pole h (radial_mem h θ) φ).ne'
  convert a using 1 <;> first | rfl | (simp only [logPairM,Pi.neg_apply]; ring)

theorem leg_cont (h : realPhase q x y) :
    ContinuousOn (fun p : ℝ × ℝ => logLegD x y p.1 p.2) (radialSet x y ×ˢ Mesh.box) := by
  apply ContinuousOn.div
  · exact (continuous_fst.mul ((rPrime_cont h).comp continuous_snd)).neg.continuousOn
  · exact (continuous_const.sub (continuous_fst.mul ((R_cont h).comp continuous_snd))).continuousOn
  · exact fun _ t => (radial_pole h t.1 _).ne'

theorem mixed_cont (h : realPhase q x y) :
    Continuous (fun p : ℝ × ℝ => logPairM x y p.1 p.2) := by
  have a := R_cont h
  have b := rPrime_cont h
  apply Continuous.div
  · exact ((b.comp continuous_fst).mul (b.comp continuous_snd)).neg
  · exact (continuous_const.sub ((a.comp continuous_fst).mul (a.comp continuous_snd))).pow 2
  · exact fun _ => pow_ne_zero 2 (radial_pole h (radial_mem h _) _).ne'

theorem gamma_ends (x y : ℝ) : gamma x y (-π)=gamma x y π := by
  simp only [gamma,W_eq,Real.cos_neg]
theorem R_ends (x y : ℝ) : trueR x y (-π)=trueR x y π := by rw [trueR,trueR,gamma_ends]

theorem gamma_delta (h : realPhase q x y) : Tendsto (fun n => delta n (gamma x y)) atTop (𝓝 0) :=
  delta_zero (gamma_deriv h) (gamma_ends _ _) (gPrime_cont h)
theorem leg_delta (h : realPhase q x y) :
    TendstoUniformlyOn (fun n t => delta n (logLeg x y t)) (fun _ => 0) atTop (radialSet x y) :=
  delta_uniform isCompact_Icc (fun _ a => log_leg_deriv h a)
    (fun _ _ => by rw [logLeg,logLeg,R_ends]) (leg_cont h)
theorem pair_delta (h : realPhase q x y) :
    Tendsto (fun n => delta n (fun θ => delta n (logPair x y θ))) atTop (𝓝 0) :=
  double_zero (log_pair_deriv h) (mixed_deriv h) (by funext θ;rw [logPair,logPair,R_ends]) (mixed_cont h)

end
end LinIsing.UISDC.RealSpin.Curve
