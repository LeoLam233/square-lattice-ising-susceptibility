import IsingCommon.UISDCLocalRoughTube
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Divide the actual small-angle dispersion by its moving zero. The
derivative margin controls the entire divided function on a common disk.
Split the remaining Cauchy pole from its holomorphic divided difference. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem divided_derivative_margin {f : ℂ→ℂ} {a T : ℂ} {r M : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hb : ∀ z∈closedBall 0 r,‖deriv f z-a‖≤M)
    (hT : T∈ball 0 r) :
    AnalyticOnNhd ℂ (dslope f T) (ball 0 r) ∧ ∀ z∈closedBall 0 r,‖dslope f T z-a‖≤M := by
  have h := (differentiableOn_dslope (isOpen_ball.mem_nhds hT)).mpr (hf.differentiableOn.mono ball_subset_closedBall)
  refine ⟨h.analyticOnNhd isOpen_ball,?_⟩
  intro z hz
  rcases eq_or_ne z T with rfl|h
  · rw [dslope_same];exact hb _ hz
  · have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hi := derivative_increment_bound hf hb (ball_subset_closedBall hT) hz
    have he : (z-T)*(dslope f T z-a)=f z-f T-a*(z-T) := by
      rw [mul_sub,show (z-T)*dslope f T z=f z-f T from sub_smul_dslope f T z,mul_comm _ a]
    rw [←he,norm_mul] at hi
    exact (mul_le_mul_iff_right₀ hp).mp (by simpa only [mul_comm M] using hi)

theorem physical_rough_factor {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ r>0,∃ σ>0,∃ K>0,∃ c>0,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,
      let S := ∑ i,q i^2
      let G := fun t : ℂ => edgeGamma (phase F) (fun z => F.chart z η) t (fun i => (q i:ℂ))
      0<S → S<σ → ∃ T∈ball (0:ℂ) (K*S/(n:ℝ)),T∈ball (0:ℂ) r ∧
        (∀ z∈closedBall 0 r,G z=(n:ℂ)*((phase F:ℂ)*I) → z=T) ∧
        ∃ A : ℂ→ℂ,AnalyticOnNhd ℂ A (ball 0 r) ∧ (∀ z∈closedBall 0 r,c≤‖A z‖) ∧
        (∀ z,G z-(n:ℂ)*((phase F:ℂ)*I)=(n:ℂ)*(z-T)*A z) ∧ deriv G T=(n:ℂ)*A T := by
  let a := fderiv ℂ (roughScalar F η) (0,0) (1,0)
  obtain ⟨r,hr,σ,hσ,K,hK,hh⟩ := physical_rough_rouche_circle hF hη
  have ha : a≠0 := (rough_field_tube hF hη).1
  have ha' := norm_pos_iff.mpr ha
  refine ⟨r,hr,σ,hσ,K,hK,‖a‖/2,half_pos ha',?_⟩
  intro n hn q
  let f := smallAngleField F η q
  let G := fun z : ℂ => edgeGamma (phase F) (fun t => F.chart t η) z (fun i => (q i:ℂ))
  have he : G=fun z => (n:ℂ)*f z+(n:ℂ)*((phase F:ℂ)*I) := small_angle_gamma F η q hn
  have hN : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  dsimp only
  intro hS hcut
  obtain ⟨hR,hf,hb,_,T,hT,hzero,_,hu⟩ := hh n hn q hS hcut
  change f T=0 at hzero
  have hT' := ball_subset_ball hR.le hT
  obtain ⟨hA,hAb⟩ := divided_derivative_margin hf hb hT'
  refine ⟨T,hT,hT',?_,dslope f T,hA,?_,?_,?_⟩
  · intro z hz h
    apply hu z hz
    change G z=_ at h
    rw [he] at h
    have hv : (n:ℂ)*f z=0 := by linear_combination h
    exact (mul_eq_zero.mp hv).resolve_left hN
  · intro z hz
    have hh := hAb z hz
    have ht := norm_sub_norm_le a (dslope f T z)
    rw [norm_sub_rev a] at ht
    linarith only [ht,hh]
  · intro z
    change G z-_=_
    rw [he,add_sub_cancel_right,mul_assoc,show (z-T)*dslope f T z=f z-f T from sub_smul_dslope f T z,hzero,sub_zero]
  · change deriv G T=_
    rw [he,dslope_same]
    have hd := (hf T (ball_subset_closedBall hT')).differentiableAt.hasDerivAt.const_mul (n:ℂ)
    exact (hd.add_const ((n:ℂ)*((phase F:ℂ)*I))).deriv

theorem split_moving_pole {G H A : ℂ→ℂ} {n : ℕ} (hn : 0<n) {T B : ℂ} {r : ℝ}
    (hT : T∈ball 0 r) (hH : AnalyticOnNhd ℂ H (ball 0 r)) (hA : AnalyticOnNhd ℂ A (ball 0 r))
    (hA' : ∀ z∈ball 0 r,A z≠0) (hG : ∀ z,G z-B=(n:ℂ)*(z-T)*A z) (hD : deriv G T=(n:ℂ)*A T) :
    let J := fun z => H z/A z
    let rem := fun z => (2/(n:ℂ))*dslope J T z
    AnalyticOnNhd ℂ J (ball 0 r) ∧ AnalyticOnNhd ℂ rem (ball 0 r) ∧
    ∀ z∈ball 0 r,z≠T → 2*H z/(G z-B)=((2*H T/deriv G T)/(z-T))+rem z := by
  let J := fun z => H z/A z
  have hJ : AnalyticOnNhd ℂ J (ball 0 r) := fun z hz => (hH z hz).div (hA z hz) (hA' z hz)
  have hR := (differentiableOn_dslope (isOpen_ball.mem_nhds hT)).mpr hJ.differentiableOn
  refine ⟨hJ,fun z hz => analyticAt_const.mul (hR.analyticOnNhd isOpen_ball z hz),?_⟩
  intro z hz hnz
  have hN : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have he : dslope J T z=(J z-J T)/(z-T) := by rw [dslope_of_ne J hnz,slope_def_field]
  change 2*H z/(G z-B)=_+2/(n:ℂ)*dslope J T z
  rw [hG z,hD,he]
  dsimp only [J]
  field_simp [hN,sub_ne_zero.mpr hnz,hA' z hz,hA' T hT]
  ring

end
end LinIsing.UISDC.Negative
