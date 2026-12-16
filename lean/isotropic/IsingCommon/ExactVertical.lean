import IsingCommon.ExactMass

/-! The real angular core has an exact convergent local Puiseux/log model.
We first take z on the positive real axis in the coordinate η=i z.
The coefficients are those of the unrotated physical integral. -/
namespace LinIsing.ISO.Sharp
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.Appendix.CommonHalfPlaneBeta
open IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000

def center (n : ℕ) (x q : ℝ) :=
  (centerWeight n (boundaryPhase x q):ℂ) * (I^(n^2))⁻¹

theorem vertical_center (hx : 0<x) (hx' : x<2) (hc : isCollision σ x (m+1) q) :
    verticalA (n:=m+1) σ x q (0,0) = center (m+1) x q := by
  have hcenter := radial_center_amplitude 1 hx hx' hc
  simpa [center,verticalA,verticalPoint,densityA,chartPoint,radialDisplacement] using hcenter

theorem vertical_remainder (hx : 0<x) (hx' : x<2) (hc : isCollision σ x (m+1) q) :
    (fun p : ℂ × zeroSumDisplacements (m+1) =>
      verticalD σ x q p - (D (m+1) x q:ℂ)*p.1 - (-I*(H x q:ℂ))*planeCollisionQuadratic m p.2)
      =O[𝓝 0] collisionRemainderWeight := by
  have a := verticalDenominator hx hx' hc
  dsimp only at a
  have b : (-I*((m+1:ℕ):ℂ)/(Real.sin (boundaryPhase x q):ℂ))*I=(D (m+1) x q:ℂ) := by
    rw [D,ofReal_div,ofReal_natCast]
    rw [show (-I*((m+1:ℕ):ℂ)/(Real.sin (boundaryPhase x q):ℂ))*I =
      -(I^2)*((m+1:ℕ):ℂ)/(Real.sin (boundaryPhase x q):ℂ) by ring,I_sq]
    ring
  have c : I*(phaseCurvature x q:ℂ)/2 = -I*(H x q:ℂ) := by unfold H;push_cast;ring
  rw [b,c] at a
  apply a.trans
  apply IsBigO.of_bound 1
  filter_upwards with y
  change ‖‖y.1‖^2+‖y.2‖^3‖ ≤ 1*‖‖y.1‖^2+‖y.1‖*‖y.2‖+‖y.2‖^3‖
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
  linarith [mul_nonneg (norm_nonneg y.1) (norm_nonneg y.2)]

theorem vertical_decomposition (hm : 0<m) (hx : 0<x) (hx' : x<2) (hc : isCollision σ x (m+1) q) :
    ∀ᶠ R in 𝓝[>] (0:ℝ),
      ∃ P B : ℂ → ℂ, AnalyticAt ℂ P 0 ∧ AnalyticAt ℂ B 0 ∧
        B 0 = collisionAmplitudeCenter m (center (m+1) x q) (D (m+1) x q) ∧
        ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), localChartIntegral m σ x q 1 R (I*(t:ℂ)) =
          P (t:ℂ) + B (t:ℂ) / (-I*(scale (m+1) x q:ℂ)) *
            collisionSingularity m ((t:ℂ) / (-I*(scale (m+1) x q:ℂ))) := by
  let n := m+1
  obtain ⟨hd,hh⟩ := DH (Nat.succ_pos m) hx hx' hc
  have hz : verticalPoint (n:=n) 0=0 := by simp [verticalPoint]
  have hA : AnalyticAt ℂ (verticalA (n:=n) σ x q) 0 :=
    (chartB_analytic σ 1 hx hx' hc.1).comp_of_eq (vertical_chart_analytic n) hz
  have hD : AnalyticAt ℂ (verticalD (n:=n) σ x q) 0 :=
    (chartD_analytic σ 1 hx hx' hc.1).comp_of_eq (vertical_chart_analytic n) hz
  obtain ⟨R₀,hR₀,hp⟩ := local_period (tau:=1) hm hA hD (ofReal_ne_zero.mpr hd.ne')
    (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr hh.ne'))
    (vertical_remainder hx hx' hc) (radial_imaginary_common hd hh.ne')
  filter_upwards [Ioo_mem_nhdsGT hR₀] with R hR
  obtain ⟨hχ,hχb,hχ1,hχs⟩ := radial_cutoff_properties m hR.1
  obtain ⟨res⟩ := hp (radialChartCutoff m R) hχ ⟨1,hχb⟩ hχ1
    (fun v hv => hχs v (fun hmem => hv (closedBall_subset_closedBall hR.2.le hmem)))
  let F := res.decomposition
  refine ⟨F.regular,F.amplitude,F.regular_analytic,F.amplitude_analytic,?_,?_⟩
  · rw [F.amplitude_zero,vertical_center hx hx' hc]
  filter_upwards [Ioo_mem_nhdsGT F.radius_pos] with t ht
  have a : 0 < (F.direction*(t:ℂ)).re := by
    have b := F.ray_positive
    rw [mul_one] at b
    simpa [Complex.mul_re] using mul_pos b ht.1
  have b : ‖(t:ℂ)‖ < F.radius := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1];exact ht.2
  have h := (F.integral_eq t b a).2
  rw [UISDC.LocalPeriod.literal_period_value,← literal_vertical_chart _ _ _ _ _ hR.1,
    show -I * (H x q:ℂ) / (D n x q:ℂ) = -I*(scale n x q:ℂ) by rw [scale,ofReal_div,mul_div_assoc]] at h
  exact h

end
end LinIsing.ISO.Sharp
