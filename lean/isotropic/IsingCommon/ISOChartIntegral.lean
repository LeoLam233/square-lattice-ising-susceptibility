import IsingCommon.ISORayPole
import IsingCommon.ISOPolar

/-! Integrals of the actual rotated highest energy pole on the annulus in
the original independent angular coordinates and Lebesgue normalization. -/
namespace LinIsing.ISO

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators

def independentAngles {m : ℕ} (y : Fin m → ℝ) : Fin (m+1) → ℝ :=
  fun i => (realTangentMap y : AnglesEuclidean (m+1)) i

theorem independentAngles_continuous (m : ℕ) : Continuous (independentAngles (m := m)) := by
  apply continuous_pi
  intro i
  exact (PiLp.continuous_apply (p := 2) (β := fun _ : Fin (m+1) => ℝ) i).comp
    (continuous_subtype_val.comp (realTangentEquiv m).continuous)

theorem independentAngles_sum {m : ℕ} (y : Fin m → ℝ) : ∑ i, independentAngles y i = 0 :=
  (realTangentMap y).property

theorem independentAngles_norm_le {m : ℕ} (y : Fin m → ℝ) : ‖independentAngles y‖ ≤ ‖realTangentMap y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  exact fun i => PiLp.norm_apply_le (realTangentMap y : AnglesEuclidean (m+1)) i

theorem independentAngles_quadratic {m : ℕ} (y : Fin m → ℝ) : tangentQ (independentAngles y) = ‖realTangentMap y‖^2 :=
  (EuclideanSpace.real_norm_sq_eq (realTangentMap y : AnglesEuclidean (m+1))).symm

theorem physical_vandermonde_on_plane {m : ℕ} (y : Fin m → ℝ) :
    vandermondeSquared (complexTangent (independentAngles y)) = (planeVandermonde (realTangentMap y) : ℂ) := by
  simp [vandermondeSquared,complexTangent,independentAngles,pairProduct,planeVandermonde]

theorem planeVandermonde_nonneg {n : ℕ} (v : tangentPlane n) : 0 ≤ planeVandermonde v :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem independentVandermonde_continuous (m : ℕ) : Continuous (fun y : Fin m → ℝ => planeVandermonde (realTangentMap y)) := by
  have hc (i : Fin (m+1)) : Continuous (fun y : Fin m → ℝ => independentAngles y i) :=
    (continuous_apply i).comp (independentAngles_continuous m)
  unfold planeVandermonde
  exact continuous_finsetProd _ fun j _ => continuous_finsetProd _ fun _ _ => ((hc _).sub (hc j)).pow 2

def independentAnnulus (m : ℕ) (a b : ℝ) : Set (Fin m → ℝ) :=
  (fun y => ‖realTangentMap y‖) ⁻¹' Ioc a b

theorem independentAnnulus_measurable (m : ℕ) (a b : ℝ) : MeasurableSet (independentAnnulus m a b) :=
  ((realTangentEquiv m).continuous.norm.measurable) measurableSet_Ioc

theorem independentCriticalAnnulus_as_setIntegral {m : ℕ} (δ t : ℝ) : independentCriticalAnnulus m δ t =
    ∫ y in independentAnnulus m (Real.sqrt t) δ, planeVandermonde (realTangentMap y) *
      ‖realTangentMap y‖^(-(2*((criticalOrder (m+1) : ℤ)+1))) := by
  rw [← integral_indicator (independentAnnulus_measurable _ _ _)]
  unfold independentCriticalAnnulus
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ independentAnnulus m (Real.sqrt t) δ
  · have hr : ‖realTangentMap y‖ ∈ Ioc (Real.sqrt t) δ := hy
    simp only [criticalProfile,indicator_of_mem hy,indicator_of_mem hr]
  · have hr : ‖realTangentMap y‖ ∉ Ioc (Real.sqrt t) δ := hy
    simp only [criticalProfile,indicator_of_notMem hy,indicator_of_notMem hr,mul_zero]

def localPoleScalar {m : ℕ} (σ : Sign) (x q : ℝ) (L : ℂ) (k : ℕ) (t : ℝ) (y : Fin m → ℝ) : ℝ :=
  (phaseRotation (derivativePhase (m+1) k L) *
    topPoleTerm (chartB σ x q L) (chartD σ x q L) k (rayChart L (t,independentAngles y))).re

def physicalTopAnnulus (m : ℕ) (σ : Sign) (x q : ℝ) (L : ℂ) (k : ℕ) (δ t : ℝ) : ℝ :=
  ∫ y in independentAnnulus m (Real.sqrt t) δ, planeVandermonde (realTangentMap y)*localPoleScalar σ x q L k t y

theorem annulus_profile_le {c t r : ℝ} (hc : 0 < c) (ht : 0 < t) (hr : Real.sqrt t < r) (k : ℕ) :
    c/(2:ℝ)^(k+1)*r^(-(2*((k : ℤ)+1))) ≤ c/(t+r^2)^(k+1) := by
  have hrp : 0 < r := (Real.sqrt_pos.mpr ht).trans hr
  have ht' : t ≤ r^2 := (Real.sqrt_le_iff).mp hr.le |>.2
  have hpow : t+r^2 ≤ 2*r^2 := by linarith
  calc
    _ = c/(2*r^2)^(k+1) := by
      rw [zpow_neg,show (2*((k : ℤ)+1)) = ((2*(k+1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        pow_mul,mul_pow,div_mul_eq_div_mul_one_div]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left hc.le (pow_pos (add_pos_of_pos_of_nonneg ht (sq_nonneg r)) _)
      (pow_le_pow_left₀ (add_nonneg ht.le (sq_nonneg r)) hpow _)

theorem topPoleTerm_continuousAt {n : ℕ} {B D : ChartParam n → ℂ} {y : ChartParam n}
    (hB : AnalyticAt ℂ B y) (hD : AnalyticAt ℂ D y) (hgap : D y ≠ 0) (k : ℕ) :
    ContinuousAt (topPoleTerm B D k) y :=
  ((continuousAt_const.mul hB.continuousAt).mul ((energyPartial_analytic hD).continuousAt.pow k)).div
    (hD.continuousAt.pow (k+1)) (pow_ne_zero _ hgap)

theorem physical_top_annulus_diverges {m : ℕ} (hm : 0 < m) {σ : Sign} {x q : ℝ} {L : ℂ}
    (hL : L ≠ 0) (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x (m+1) q) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      Tendsto (physicalTopAnnulus m σ x q L (criticalOrder (m+1)) δ) (𝓝[>] 0) atTop := by
  let n := m+1
  let k := criticalOrder n
  let d := (n : ℝ)/Real.sin (boundaryPhase x q)
  let h := -phaseCurvature x q/2
  let B := chartB (n := n) σ x q L
  let D := chartD (n := n) σ x q L
  let ω := derivativePhase n k L
  have hn : 0 < n := Nat.succ_pos _
  obtain ⟨c,hc',hbound⟩ := rotated_top_pole_lower hL hn h₀ h₂ hc k
  have hne : ∀ᶠ w in rayFilter n, D (rayChart L w) ≠ 0 := by
    have hh := (ray_denominator_ratio hL hn h₀ h₂ hc).eventually_ne (by norm_num : (1 : ℂ) ≠ 0)
    filter_upwards [hh] with w hw he
    exact hw (by change D (rayChart L w)/_ = 0; rw [he,zero_div])
  have hU : Tendsto (rayChart (n := n) L) (rayFilter n) (𝓝 0) := (rayChart_tendsto L).mono_left nhdsWithin_le_nhds
  have hBa := hU.eventually (chartB_analytic (n := n) σ L h₀ h₂ hc.1).eventually_analyticAt
  have hDa := hU.eventually (chartD_analytic (n := n) σ L h₀ h₂ hc.1).eventually_analyticAt
  obtain ⟨ρ,hρ,hsmall⟩ := Metric.mem_nhdsWithin_iff.mp (hbound.and (hne.and (hBa.and hDa)))
  let c' := c/(2:ℝ)^(k+1)
  have hc'' : 0 < c' := div_pos hc' (pow_pos (by norm_num) _)
  refine ⟨ρ/2,by positivity,?_⟩
  intro δ hδ hδle
  have hδρ : δ < ρ := by linarith
  have hcomp := (independent_critical_period_diverges hm hδ).const_mul_atTop hc''
  apply tendsto_atTop_mono' _ _ hcomp
  have htδ : ∀ᶠ t : ℝ in 𝓝[>] 0, t < δ := (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [htδ,self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t htδ ht
  have ht' : 0 < t := ht
  let R := fun y : Fin m → ℝ => ‖realTangentMap y‖
  let V := fun y : Fin m → ℝ => planeVandermonde (realTangentMap y)
  let W := fun y : Fin m → ℝ => (t,independentAngles y)
  let S := independentAnnulus m (Real.sqrt t) δ
  let K := R ⁻¹' Icc (Real.sqrt t) δ
  have hR : Continuous R := (realTangentEquiv m).continuous.norm
  have hW : Continuous W := continuous_const.prodMk (independentAngles_continuous m)
  have hY : Continuous (fun y => rayChart L (W y)) := by
    have hh : Continuous (rayChart (n := n) L) := by unfold rayChart complexTangent; fun_prop
    exact hh.comp hW
  have hcompact : IsCompact K := by
    have hb : IsCompact ((realTangentEquiv m) ⁻¹' Metric.closedBall 0 δ) :=
      (realTangentEquiv m).toHomeomorph.isClosedEmbedding.isCompact_preimage (isCompact_closedBall _ _)
    apply hb.of_isClosed_subset (isClosed_Icc.preimage hR)
    intro y hy
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact hy.2
  have hsub : S ⊆ K := fun _ hy => ⟨hy.1.le,hy.2⟩
  have hchart (y : Fin m → ℝ) (hy : y ∈ K) : W y ∈ Metric.ball 0 ρ ∩ rayDomain n := by
    refine ⟨?_,ht',independentAngles_sum y⟩
    rw [Metric.mem_ball,dist_zero_right]
    change max ‖t‖ ‖independentAngles y‖ < ρ
    rw [max_lt_iff,Real.norm_eq_abs,abs_of_pos ht']
    exact ⟨htδ.trans hδρ, ((independentAngles_norm_le y).trans hy.2).trans_lt hδρ⟩
  have hsmeas := independentAnnulus_measurable m (Real.sqrt t) δ
  have hV : Continuous V := independentVandermonde_continuous m
  have hleft : IntegrableOn (fun y => c'*(V y*(R y)^(-(2*((k:ℤ)+1))))) S volume := by
    apply IntegrableOn.mono_set _ hsub
    apply ContinuousOn.integrableOn_compact hcompact
    intro y hy
    have hypos : 0 < R y := (Real.sqrt_pos.mpr ht').trans_le hy.1
    exact (continuousAt_const.mul (hV.continuousAt.mul (hR.continuousAt.zpow₀ _ (Or.inl hypos.ne')))).continuousWithinAt
  have hright : IntegrableOn (fun y => V y*localPoleScalar σ x q L k t y) S volume := by
    apply IntegrableOn.mono_set _ hsub
    apply ContinuousOn.integrableOn_compact hcompact
    intro y hy
    obtain ⟨_,hne',hb',hd'⟩ := hsmall (hchart y hy)
    have hterm := (topPoleTerm_continuousAt hb' hd' hne' k).comp (f := fun y => rayChart L (W y)) hY.continuousAt
    exact (hV.continuousAt.mul (Complex.continuous_re.continuousAt.comp (continuousAt_const.mul hterm))).continuousWithinAt
  rw [independentCriticalAnnulus_as_setIntegral,← integral_const_mul]
  apply setIntegral_mono_on hleft hright hsmeas
  intro y hy
  have hs' := (hsmall (hchart y (hsub hy))).1
  change c/(t+tangentQ (independentAngles y))^(k+1) ≤ localPoleScalar σ x q L k t y at hs'
  rw [independentAngles_quadratic] at hs'
  have hmod := (annulus_profile_le hc' ht' hy.1 k).trans hs'
  change c' * (V y * R y ^ (-(2*((k:ℤ)+1)))) ≤ V y * localPoleScalar σ x q L k t y
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hmod (planeVandermonde_nonneg _)

end
end LinIsing.ISO
