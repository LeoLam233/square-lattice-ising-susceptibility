import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! The zero-existence conclusion of Rouché on a small circle. It applies also
at multiple zeros. A perturbing function with no zero would make exp(-f/g)
holomorphic in the disk, of modulus 1 at the original zero and strictly
smaller than 1 on the whole circle. -/
noncomputable section
namespace LinIsing.UISDC.SliceSpectrum
open Set Filter Metric Complex
open scoped Topology

theorem rouche_zero_in_ball {f g : ℂ→ℂ} {c : ℂ} {r : ℝ} (hr : 0<r)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hfc : f c=0)
    (hb : ∀ z∈sphere c r, ‖g z-f z‖ < ‖f z‖) : ∃ z∈ball c r,g z=0 := by
  by_contra! hn
  have gn : ∀ z∈closedBall c r,g z≠0 := by
    intro z hz
    rcases lt_or_eq_of_le (mem_closedBall.mp hz) with h|h
    · exact hn z h
    · intro he
      have hbad := hb z (mem_sphere.mpr h)
      simp [he] at hbad
  let F := fun z : ℂ=>Complex.exp (-(f z/g z))
  have hD : ∀ z∈closedBall c r,DifferentiableAt ℂ F z :=
    fun z hz=>((hf z).div (hg z) (gn z hz)).neg.cexp
  have hc : ContinuousOn (fun z=>‖F z‖) (sphere c r) :=
    fun z hz=>(hD z (sphere_subset_closedBall hz)).continuousAt.norm.continuousWithinAt
  have hlt (z : ℂ) (hz : z∈sphere c r) : ‖F z‖ < 1 := by
    have hnz := gn z (sphere_subset_closedBall hz)
    have hdiv : ‖1-f z/g z‖ < ‖f z/g z‖ := by
      rw [←div_self hnz,←sub_div,norm_div,norm_div]
      exact div_lt_div_of_pos_right (hb z hz) (norm_pos_iff.mpr hnz)
    have hs := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hdiv
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.one_re,
      Complex.sub_im,Complex.one_im,zero_sub] at hs
    change ‖Complex.exp (-(f z/g z))‖ < 1
    rw [Complex.norm_exp,Real.exp_lt_one_iff,Complex.neg_re]
    linarith
  obtain ⟨v,hv,hm⟩ := (isCompact_sphere c r).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hr.le) hc
  have hC : DiffContOnCl ℂ F (ball c r) := by
    refine ⟨fun z hz=>(hD z (ball_subset_closedBall hz)).differentiableWithinAt,?_⟩
    rw [closure_ball c hr.ne']
    exact fun z hz=>(hD z hz).continuousAt.continuousWithinAt
  have hfront : ∀ w∈frontier (ball c r),‖F w‖≤‖F v‖ := by
    rw [frontier_ball c hr.ne']
    exact fun w hw=>hm hw
  have hbnd := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hC hfront
    (subset_closure (mem_ball_self hr))
  have one : ‖F c‖=1 := by simp [F,hfc]
  exact (not_lt_of_ge (one ▸ hbnd)) (hlt v hv)

/-- Every neighbourhood of a zero of a non-identically-zero entire function
contains zeros of all sufficiently near members of a jointly continuous
family. The comparison inequality is uniform on one zero-free small circle. -/
theorem rouche_persistence {P : Type*} [TopologicalSpace P] {F : P→ℂ→ℂ}
    (hF : Continuous (fun (pz : P × ℂ)=>F pz.1 pz.2))
    (hhol : ∀ p,Differentiable ℂ (F p)) {p₀ : P} {c : ℂ} (hf : F p₀ c=0)
    (hne : ∃ u,F p₀ u≠0) {N : Set ℂ} (hN : N∈𝓝 c) :
    ∀ᶠ p in 𝓝 p₀,∃ z∈N,F p z=0 := by
  have his : ∀ᶠ z in 𝓝[≠] c,F p₀ z≠0 := by
    rcases ((hhol p₀).analyticAt c).eventually_eq_zero_or_eventually_ne_zero with h|h
    · have ha : AnalyticOnNhd ℂ (F p₀) univ := fun w _ => (hhol p₀).analyticAt w
      obtain ⟨u,hu⟩ := hne
      exact False.elim (hu (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ c) h (mem_univ u)))
    · exact h
  rw [nhdsWithin,Filter.eventually_inf_principal] at his
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hN his)
  let r := R/2
  have hr : 0<r := half_pos hR
  have small {z : ℂ} (hz : z∈closedBall c r) : z∈ball c R :=
    (mem_closedBall.mp hz).trans_lt (half_lt_self hR)
  have hzero_off (z : ℂ) (hz : z∈sphere c r) : F p₀ z≠0 := by
    apply (hsub (small (sphere_subset_closedBall hz))).2
    intro h
    subst z
    have e := mem_sphere.mp hz
    exact hr.ne (by simpa using e)
  have hnear : ∀ᶠ p in 𝓝 p₀,∀ z∈sphere c r,‖F p z-F p₀ z‖<‖F p₀ z‖ := by
    apply (isCompact_sphere c r).eventually_forall_of_forall_eventually
    intro z hz
    have hc : Continuous (fun (pw : P × ℂ)=>F p₀ pw.2) := (hhol p₀).continuous.comp continuous_snd
    exact ((hF.sub hc).norm.continuousAt.eventually_lt hc.norm.continuousAt
      (by simpa using norm_pos_iff.mpr (hzero_off z hz)))
  filter_upwards [hnear] with p hclose
  obtain ⟨z,hz,he⟩ := rouche_zero_in_ball hr (hhol p₀) (hhol p) hf hclose
  exact ⟨z,(hsub (small (ball_subset_closedBall hz))).1,he⟩

end LinIsing.UISDC.SliceSpectrum
