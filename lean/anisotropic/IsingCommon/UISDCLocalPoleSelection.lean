import IsingCommon.UISDCLocalResonantSplit
import IsingCommon.UISDCLocalDensityContinuity

/-! Select the actual moving root as a function of unconstrained real angular
coordinates. The uniform inverse estimate for the averaged physical field gives
continuity in the angles, including at collisions. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def smallConfigurations (n : ℕ) (σ : ℝ) : Set (Fin n→ℝ) :=
  {q | (∑ i,q i^2)∈Ioo (0:ℝ) σ}

theorem smallConfigurations_open (n : ℕ) (σ : ℝ) : IsOpen (smallConfigurations n σ) :=
  isOpen_Ioo.preimage (continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).pow 2))

def selectedPole {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (r : ℝ) (q : Fin n→ℝ) : ℂ := by
  classical
  exact if h : ∃ t∈closedBall (0:ℂ) r,smallAngleField F η q t=0 then h.choose else 0

theorem selectedPole_eq_of_unique {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (q : Fin n→ℝ)
    {r : ℝ} {T : ℂ} (ht : T∈closedBall (0:ℂ) r) (hT : smallAngleField F η q T=0)
    (hU : ∀ z∈closedBall (0:ℂ) r,smallAngleField F η q z=0 → z=T) : selectedPole F η r q=T := by
  classical
  let h : ∃ t∈closedBall (0:ℂ) r,smallAngleField F η q t=0 := ⟨T,ht,hT⟩
  simp only [selectedPole,h,↓reduceDIte]
  exact hU _ h.choose_spec.1 h.choose_spec.2

theorem zero_section_continuous {X : Type*} [TopologicalSpace X] {U : Set X} {r : ℝ} {a : ℂ}
    {f : X→ℂ→ℂ} {T : X→ℂ} (ha : a≠0)
    (hT : ∀ x∈U,T x∈closedBall (0:ℂ) r ∧ f x (T x)=0)
    (hf : ∀ x∈U,AnalyticOnNhd ℂ (f x) (closedBall (0:ℂ) r) ∧
      ∀ z∈closedBall (0:ℂ) r,‖deriv (f x) z-a‖≤‖a‖/2)
    (hparam : ∀ x∈U,ContinuousWithinAt (fun y=>f y (T x)) U x) : ContinuousOn T U := by
  intro x hx
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hp : 0<‖a‖ := norm_pos_iff.mpr ha
  have hlim : Tendsto (fun y=>2/‖a‖*‖f y (T x)‖) (𝓝[U] x) (𝓝 (2/‖a‖*‖f x (T x)‖)) := ((hparam x hx).norm).const_mul (2/‖a‖)
  rw [(hT x hx).2,norm_zero,mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ hlim
  filter_upwards [self_mem_nhdsWithin (s:=U)] with y hy
  have H := derivative_increment_bound (hf y hy).1 (hf y hy).2 (hT x hx).1 (hT y hy).1
  rw [(hT y hy).2,zero_sub] at H
  have hsum := norm_sub_le (-(f y (T x))) (-(f y (T x))-a*(T y-T x))
  rw [sub_sub_cancel,norm_neg,norm_mul] at hsum
  have hh : ‖T y-T x‖*‖a‖≤2*‖f y (T x)‖ := by linarith only [hsum,H,mul_comm ‖T y-T x‖ ‖a‖]
  exact ((le_div_iff₀ hp).mpr hh).trans_eq (by ring)

theorem small_field_angular_continuity {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ r>0,∃ σ>0,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,(∑ i,q i^2)<σ → ∀ t∈closedBall (0:ℂ) r,
      ContinuousAt (fun u=>smallAngleField F η u t) q := by
  let g := roughScalar F η
  obtain ⟨r,hr,hg⟩ := Metric.mem_nhds_iff.mp (rough_scalar_origin hF hη).1.eventually_analyticAt
  refine ⟨r/2,half_pos hr,r,hr,?_⟩
  intro n hn q hs t ht
  have ht' : ‖t‖≤r/2 := by simpa only [mem_closedBall,dist_zero_right] using ht
  have hcoord (i : Fin n) : Continuous (fun u : Fin n→ℝ => (angleLoss (u i):ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub (Real.continuous_cos.comp (continuous_apply i)))
  have hpt (i : Fin n) : (t,(angleLoss (q i):ℂ))∈ball ((0:ℂ),(0:ℂ)) r := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (angle_loss_bounds _).1]
    have hq := (loss_moment_bounds hn q).2.2.2.2.2 i
    exact ⟨ht'.trans_lt (half_lt_self hr),hq.trans_lt (by linarith only [hs,hr])⟩
  have he (u : Fin n→ℝ) (i : Fin n) : (meanLoss u:ℂ)+centeredLoss u i=(angleLoss (u i):ℂ) := by unfold centeredLoss;push_cast;ring
  unfold smallAngleField centeredPhaseAverage
  simp_rw [he]
  apply ContinuousAt.div_const
  apply tendsto_finsetSum
  intro i _
  exact (((hg (hpt i)).continuousAt.comp (f:=fun u : Fin n→ℝ => (t,(angleLoss (u i):ℂ))) (continuousAt_const.prodMk (hcoord i).continuousAt)).sub continuousAt_const)

end
end LinIsing.UISDC.Negative
