import IsingCommon.UISDCLocalPoleSelection

/-! One continuous moving pole on the whole small displacement set,
with the physical coth decomposition and the sharp Rouché bounds for
this same function. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def chartGamma {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (q : Fin n→ℝ) (z : ℂ) :=
  edgeGamma (phase F) (fun t => F.chart t η) z (fun i => (q i:ℂ))

def chartWeight {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (q : Fin n→ℝ) (z : ℂ) :=
  edgeWeight (phase F) (fun t => F.chart t η) (chosenLog F.logSheet (F.chart z η)) z (fun i => (q i:ℂ))

theorem chartGamma_target_iff {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (hn : 0<n) (q : Fin n→ℝ) (z : ℂ) :
    chartGamma F η q z=(n:ℂ)*((phase F:ℂ)*I) ↔ smallAngleField F η q z=0 := by
  change (fun t=>edgeGamma (phase F) (fun w=>F.chart w η) t (fun i=>(q i:ℂ))) z=_ ↔ _
  rw [small_angle_gamma F η q hn,add_eq_right,mul_eq_zero]
  simp only [show (n:ℂ)≠0 by exact_mod_cast hn.ne',false_or]

theorem small_configuration_angles {n : ℕ} {q : Fin n→ℝ} {σ : ℝ}
    (hσ : σ≤1) (hq : q∈smallConfigurations n σ) (i : Fin n) : |q i|≤Real.pi := by
  have h := Finset.single_le_sum (f:=fun i=>q i^2) (fun i _=>sq_nonneg (q i)) (Finset.mem_univ i)
  have h₁ : q i^2≤1 := h.trans (hq.2.le.trans hσ)
  have h₂ : |q i|≤1 := by nlinarith only [sq_abs (q i),h₁,abs_nonneg (q i),sq_nonneg (|q i|-1)]
  exact h₂.trans ((by norm_num : (1:ℝ)≤3).trans Real.pi_gt_three.le)

def kernelSplitAt (G H : ℂ→ℂ) (T : ℂ) (R M : ℝ) : Prop :=
  ∃ V : ℂ→ℂ,AnalyticOnNhd ℂ V (closedBall 0 R) ∧ (∀ z∈closedBall 0 R,‖V z‖≤M) ∧
    ∀ z∈closedBall 0 R,z≠T → cothWeight G H z=(2*H T/deriv G T)/(z-T)+V z

theorem physical_selected_kernel {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ σ₀>0,∃ a>0,∃ r>0,∃ K>0,∃ A>0,∃ κ>0,∃ C>0,∀ σ∈Ioc (0:ℝ) σ₀,∀ k : ℕ,
      let n := resonantParticle F.denominator k
      let T := selectedPole (n:=n) F η r
      ContinuousOn T (smallConfigurations n σ) ∧ ∀ q∈smallConfigurations n σ,
        let G := chartGamma F η q
        let H := chartWeight F η q
        let S := ∑ i,q i^2
        T q∈ball (0:ℂ) r ∧ G (T q)=(n:ℂ)*((phase F:ℂ)*I) ∧ T q≠0 ∧ deriv G (T q)≠0 ∧
          (1-K*σ)*S/(2*(n:ℝ))≤‖T q‖ ∧ ‖T q‖≤K*S/(n:ℝ) ∧
          (∀ z∈closedBall (0:ℂ) r,G z=(n:ℂ)*((phase F:ℂ)*I) → z=T q) ∧
          kernelSplitAt G H (T q) (a/(n:ℝ)) (C*(A^n*Real.exp (-κ*(n:ℝ)^2))) := by
  obtain ⟨σ₁,hσ₁,a,ha,r₁,hr₁,K,hK,A,hA,κ,hκ,C,hC,hsplit⟩ := physical_resonant_kernel_split hF hη
  let g := roughScalar F η
  let b := fderiv ℂ g (0,0) (1,0)
  obtain ⟨hb,r₂,hr₂,σ₂,hσ₂,_,_,hD⟩ := rough_field_tube hF hη
  obtain ⟨r₃,hr₃,σ₃,hσ₃,hct⟩ := small_field_angular_continuity hF hη
  let r := min r₁ (min r₂ r₃)
  let σ₀ := min (min σ₁ σ₂) (min σ₃ (min 1 (r/K)))
  have hr : 0<r := lt_min hr₁ (lt_min hr₂ hr₃)
  have hσ₀ : 0<σ₀ := lt_min (lt_min hσ₁ hσ₂) (lt_min hσ₃ (lt_min zero_lt_one (div_pos hr hK)))
  refine ⟨σ₀,hσ₀,a,ha,r,hr,K,hK,A,hA,κ,hκ,C,hC,?_⟩
  intro σ hσ k
  let n := resonantParticle F.denominator k
  let T := selectedPole (n:=n) F η r
  let U := smallConfigurations n σ
  have hden := hF.1
  have hn : 0<n := by dsimp [n,resonantParticle];exact Nat.mul_pos (by omega) (by omega)
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  have hσa : σ≤σ₁ := hσ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσb : σ≤σ₂ := hσ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσc : σ≤σ₃ := hσ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσd : σ≤min 1 (r/K) := hσ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hres := hsplit σ ⟨hσ.1,hσa⟩ k
  have hpoint (q : Fin n→ℝ) (hq : q∈U) :
      T q∈ball (0:ℂ) r ∧ chartGamma F η q (T q)=(n:ℂ)*((phase F:ℂ)*I) ∧ T q≠0 ∧ deriv (chartGamma F η q) (T q)≠0 ∧
      (1-K*σ)*(∑ i,q i^2)/(2*(n:ℝ))≤‖T q‖ ∧ ‖T q‖≤K*(∑ i,q i^2)/(n:ℝ) ∧
      (∀ z∈closedBall (0:ℂ) r,chartGamma F η q z=(n:ℂ)*((phase F:ℂ)*I) → z=T q) ∧
      kernelSplitAt (chartGamma F η q) (chartWeight F η q) (T q) (a/(n:ℝ)) (C*(A^n*Real.exp (-κ*(n:ℝ)^2))) := by
    let S := ∑ i,q i^2
    obtain ⟨t,_,ht,hne,hd,hl,hu,huniq,hrest⟩ := hres q (small_configuration_angles (hσd.trans (min_le_left _ _)) hq) hq.1 hq.2
    have ht' : t∈ball (0:ℂ) r := by
      rw [mem_ball,dist_zero_right]
      have hs : S*K<r := (lt_div_iff₀ hK).mp (hq.2.trans_le (hσd.trans (min_le_right _ _)))
      exact hu.trans_lt ((div_le_self (mul_nonneg hK.le hq.1.le) hN).trans_lt (by linarith only [hs,mul_comm S K]))
    have hroot := (chartGamma_target_iff F η hn q t).mp ht
    have hQ (z : ℂ) (hz : z∈closedBall 0 r) (he : chartGamma F η q z=(n:ℂ)*((phase F:ℂ)*I)) : z=t :=
      huniq z (closedBall_subset_closedBall (min_le_left _ _) hz) he
    have hs : T q=t := selectedPole_eq_of_unique F η q (ball_subset_closedBall ht') hroot (fun z hz he=>hQ z hz ((chartGamma_target_iff F η hn q z).mpr he))
    rw [hs]
    exact ⟨ht',ht,hne,hd,hl,hu,hQ,hrest⟩
  refine ⟨?_,hpoint⟩
  apply zero_section_continuous (r:=r) (a:=b) (f:=smallAngleField F η) hb
  · intro q hq
    obtain ⟨ht,hG,_⟩ := hpoint q hq
    exact ⟨ball_subset_closedBall ht,(chartGamma_target_iff F η hn _ _).mp hG⟩
  · intro q hq
    obtain ⟨hf,hb,_⟩ := hD n hn q (hq.2.trans_le hσb)
    have H : closedBall (0:ℂ) r⊆closedBall 0 r₂ := closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _))
    exact ⟨hf.mono H,fun z hz=>hb z (H hz)⟩
  · intro q hq
    have hx := (hpoint q hq).1
    exact (hct n hn q (hq.2.trans_le hσc) _ (closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _)) (ball_subset_closedBall hx))).continuousWithinAt

end
end LinIsing.UISDC.Negative
