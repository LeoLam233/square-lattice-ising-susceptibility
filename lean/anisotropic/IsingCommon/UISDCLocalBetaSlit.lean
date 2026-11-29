import IsingCommon.UISDCLocalBetaReal
import Mathlib.Analysis.Complex.Convex
import IsingCommon.UISDCLocalPeriodScalar
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Holomorphic continuation of the *entire* scalar beta period in its
mass/curvature ratio. Positive-real values come from the ordinary beta integral. -/
namespace LinIsing.UISDC.Beta
noncomputable section
open MeasureTheory Filter Metric Set
open scoped Topology

/-- The uniform bound in manuscript line 2989, on any compact subset of
the slit plane and for the whole positive half-line of integration. -/
theorem slit_compact_denominator (K : Set ℂ) (hc : IsCompact K) (hs : K ⊆ Complex.slitPlane) :
    ∃ c > (0:ℝ), ∀ w∈K, ∀ u : ℝ, 0 ≤ u → c*(1+u) ≤ ‖w+(u:ℂ)‖ := by
  classical
  rcases K.eq_empty_or_nonempty with he | hK
  · subst K; exact ⟨1,one_pos,by simp⟩
  let f := fun v : ℂ×ℝ => ‖(v.2:ℂ)*v.1+(1-(v.2:ℂ))‖
  have hcont : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨v,hv,hm⟩ := (hc.prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))).exists_isMinOn
    (hK.prod (nonempty_Icc.mpr zero_le_one)) hcont.continuousOn
  have hn : 0 < f v := by
    apply norm_pos_iff.mpr
    by_cases hzero : v.2=0
    · simp [hzero]
    rcases Complex.mem_slitPlane_iff.mp (hs hv.1) with hre | him
    · intro he
      have hh := congrArg Complex.re he
      simp at hh
      have hpos := mul_pos (lt_of_le_of_ne hv.2.1 (Ne.symm hzero)) hre
      linarith [hv.2.2]
    · intro he
      have hh := congrArg Complex.im he
      simp at hh
      exact hh.elim hzero him
  refine ⟨f v,hn,?_⟩
  intro w hw u hu
  have hp : 0<1+u := by linarith
  let s : ℝ := (1+u)⁻¹
  have hle : s≤1 := (inv_le_one₀ hp).mpr (by linarith)
  have hmin : f v ≤ f (w,s) := hm ⟨hw, (inv_pos.mpr hp).le, hle⟩
  have hscale : (s:ℂ)*w+(1-(s:ℂ)) = (w+(u:ℂ))/(1+(u:ℂ)) := by
    have hn' : (1+(u:ℂ)) ≠ 0 := by exact_mod_cast hp.ne'
    dsimp [s]
    push_cast
    field_simp
    ring
  change f v ≤ ‖(s:ℂ)*w+(1-(s:ℂ))‖ at hmin
  rw [hscale,norm_div, ←Complex.ofReal_one, ←Complex.ofReal_add, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hp] at hmin
  exact (le_div_iff₀ hp).mp hmin

private theorem local_slit_bound {z : ℂ} (hz : z∈Complex.slitPlane) :
    ∃ r c : ℝ, 0<r ∧ 0<c ∧ ∀ w∈Metric.ball z r, ∀ u : ℝ, 0≤u → c*(1+u)≤‖w+(u:ℂ)‖ := by
  obtain ⟨r,hr,hin⟩ := Metric.isOpen_iff.mp Complex.isOpen_slitPlane z hz
  have hK : Metric.closedBall z (r/2) ⊆ Complex.slitPlane :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hin
  obtain ⟨c,hc,hm⟩ := slit_compact_denominator _ (isCompact_closedBall z _) hK
  exact ⟨r/2,c,half_pos hr,hc, fun w hw => hm w (Metric.ball_subset_closedBall hw)⟩

def slitIntegral (α : ℝ) (p : ℕ) (w : ℂ) : ℂ :=
  ∫ u in Ioi (0:ℝ), radialKernel α p w u

private theorem norm_real_denominator {u : ℝ} (hu : 0≤u) : ‖(1:ℂ)+(u:ℂ)‖ = 1+u := by
  rw [←Complex.ofReal_one, ←Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]

private theorem kernel_bound (α : ℝ) (p : ℕ) {w : ℂ} {u c : ℝ} (hu : 0≤u)
    (hc : 0<c) (hden : c*(1+u)≤‖w+(u:ℂ)‖) :
    ‖radialKernel α p w u‖ ≤ (c^p)⁻¹ * ‖radialKernel α p 1 u‖ := by
  have hr : 0<1+u := by linarith
  simp only [radialKernel,norm_div,norm_pow,norm_real_denominator hu]
  calc
    _ ≤ ‖((u^(α-1):ℝ):ℂ)‖/(c*(1+u))^p := by gcongr
    _ = _ := by rw [mul_pow]; ring

private theorem kernel_succ_bound (α : ℝ) (p : ℕ) {u : ℝ} (hu : 0≤u) :
    ‖radialKernel α (p+1) 1 u‖ ≤ ‖radialKernel α p 1 u‖ := by
  simp only [radialKernel,norm_div,norm_pow,norm_real_denominator hu]
  apply div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos (by linarith) _)
  exact pow_le_pow_right₀ (by linarith) (Nat.le_succ p)

private theorem kernel_measurable (α : ℝ) (p : ℕ) (w : ℂ) : Measurable (radialKernel α p w) := by
  unfold radialKernel
  fun_prop

private theorem kernel_one_integrable {α : ℝ} (hα : 0<α) (p : ℕ) (hp : α<(p:ℝ)) :
    IntegrableOn (radialKernel α p 1) (Ioi (0:ℝ)) := by
  apply Integrable.of_integral_ne_zero
  have h := radial_integral_positive hα (w:=1) zero_lt_one p hp
  simp only [Complex.ofReal_one,Complex.one_cpow,mul_one] at h
  rw [h]
  exact_mod_cast (div_pos (mul_pos (Real.Gamma_pos_of_pos hα)
    (Real.Gamma_pos_of_pos (sub_pos.mpr hp))) (Real.Gamma_pos_of_pos (hα.trans hp))).ne'

/-- Uniform domination gives the complex derivative of the actual radial
integral at every slit parameter and every real admissible shape. -/
theorem slitIntegral_differentiableAt {α : ℝ} (hα : 0<α) (p : ℕ) (hp : α<(p:ℝ))
    {z : ℂ} (hz : z∈Complex.slitPlane) : DifferentiableAt ℂ (slitIntegral α p) z := by
  obtain ⟨r,c,hr,hc,hb⟩ := local_slit_bound hz
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let D := fun (w : ℂ) u => -(p:ℂ)*radialKernel α (p+1) w u
  have hin := kernel_one_integrable hα p hp
  have hpos : ∀ᵐ u : ℝ ∂μ, 0<u := ae_restrict_mem measurableSet_Ioi
  have hFi : Integrable (radialKernel α p z) μ := by
    apply (hin.norm.const_mul ((c^p)⁻¹)).mono' (kernel_measurable α p z).aestronglyMeasurable
    filter_upwards [hpos] with u hu
    exact kernel_bound α p hu.le hc (hb z (mem_ball_self hr) u hu.le)
  have hDb : ∀ᵐ u : ℝ ∂μ, ∀ w ∈ ball z r,
      ‖D w u‖ ≤ ((p:ℝ)*(c^(p+1))⁻¹)*‖radialKernel α p 1 u‖ := by
    filter_upwards [hpos] with u hu w hw
    simp only [D,norm_mul,norm_neg,Complex.norm_natCast]
    rw [mul_assoc]
    gcongr
    exact (kernel_bound α (p+1) hu.le hc (hb w hw u hu.le)).trans
      (mul_le_mul_of_nonneg_left (kernel_succ_bound α p hu.le) (by positivity))
  have hderiv : ∀ᵐ u : ℝ ∂μ, ∀ w∈ball z r,
      HasDerivAt (fun v => radialKernel α p v u) (D w u) w := by
    filter_upwards [hpos] with u hu w hw
    have hn : w+(u:ℂ)≠0 := norm_pos_iff.mp ((mul_pos hc (by linarith : 0<1+u)).trans_le (hb w hw u hu.le))
    have hpow := ((hasDerivAt_id w).add_const (u:ℂ)).pow p
    have hq := (hasDerivAt_const w (((u^(α-1):ℝ):ℂ))).div hpow (pow_ne_zero p hn)
    convert hq using 1
    · rfl
    dsimp [D,radialKernel]
    cases p with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one,pow_succ,zero_mul,zero_sub,mul_one, Nat.cast_add,Nat.cast_one]; field_simp
  have hDm : AEStronglyMeasurable (D z) μ :=
    (measurable_const.mul (kernel_measurable α (p+1) z)).aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z hr)
    (Eventually.of_forall (fun w : ℂ => (kernel_measurable α p w).aestronglyMeasurable (μ:=μ)))
    hFi hDm hDb (hin.norm.const_mul ((p:ℝ)*(c^(p+1))⁻¹)) hderiv
  exact h.2.differentiableAt

theorem slitIntegral_analytic {α : ℝ} (hα : 0<α) (p : ℕ) (hp : α<(p:ℝ)) :
    AnalyticOnNhd ℂ (slitIntegral α p) Complex.slitPlane := by
  intro z hz
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
  exact slitIntegral_differentiableAt hα p hp hw

/-- The real beta values continue uniquely to the slit plane; the branch
here is the single principal logarithm of the mass/curvature ratio. -/
theorem slitIntegral_formula {α : ℝ} (hα : 0<α) (p : ℕ) (hp : α<(p:ℝ))
    {w : ℂ} (hw : w∈Complex.slitPlane) :
    slitIntegral α p w = (betaConstant α p : ℂ)*w^((α:ℂ)-(p:ℂ)) := by
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => (betaConstant α p:ℂ)*z^((α:ℂ)-(p:ℂ))) Complex.slitPlane :=
    fun z hz => analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hz)
  exact IsingBulk.Anisotropic.analytic_eqOn_of_real_interval (slitIntegral_analytic hα p hp) hg
    (Complex.starConvex_one_slitPlane.isPathConnected (by simp)).isConnected.isPreconnected
    (show (0:ℝ)<1 by norm_num) (fun x hx => Complex.ofReal_mem_slitPlane.mpr hx.1)
    (fun x hx => radial_integral_positive hα hx.1 p hp) hw

end
end LinIsing.UISDC.Beta
