import IsingCommon.UISDCLocalLiftedTorus
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.Floor

/-! Transfer powers on the manuscript collar. Analyticity of the actual
angular integral follows from a single bounded parameter disk and angular
measurability. The Cauchy bound consumes the full winding Gaussian sum. -/

namespace BoundaryJets.Tails
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 600000

theorem aestronglyMeasurable_parameter_deriv
    {X : Type*} [MeasurableSpace X] {mu : Measure X}
    {F : ℂ → X → ℂ} {z : ℂ} {s : Set ℂ}
    (hs : s∈𝓝 z) (hm : ∀ u∈s,AEStronglyMeasurable (F u) mu)
    (hd : ∀ᵐ x∂mu,DifferentiableAt ℂ (fun u => F u x) z) :
    AEStronglyMeasurable (fun x => deriv (fun u => F u x) z) mu := by
  classical
  let q : ℂ → X → ℂ := fun u x => if u∈s then (F u x-F z x)/(u-z) else 0
  have hq (u : ℂ) : AEStronglyMeasurable (q u) mu := by
    by_cases hu : u∈s
    · simpa only [q,ite_eq_left hu,div_eq_mul_inv,Pi.sub_apply] using
        ((hm u hu).sub (hm z (mem_of_mem_nhds hs))).mul_const (u-z)⁻¹
    · simp only [q,ite_eq_right hu]
      exact aestronglyMeasurable_const
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z) hq
  filter_upwards [hd] with x hx
  apply hx.hasDerivAt.tendsto_slope.congr'
  filter_upwards [nhdsWithin_le_nhds hs] with u hu
  simp only [q,ite_eq_left hu,slope_def_field]

theorem parameter_disk_deriv_bound {f : ℂ → ℂ} {z u : ℂ} {r M : ℝ}
    (hr : 0<r) (ha : AnalyticOnNhd ℂ f (closedBall z r))
    (hb : ∀ v∈closedBall z r,‖f v‖≤M) (hu : u∈closedBall z (r/2)) :
    ‖deriv f u‖≤M/(r/2) := by
  have hsub : closedBall u (r/2)⊆closedBall z r := by
    apply closedBall_subset_closedBall'
    have hh := mem_closedBall.mp hu
    linarith
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (f := f) (c := u) 1 (half_pos hr) (C := M)
  simp only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] at h
  apply h
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (half_pos hr).ne']
    exact fun v hv => (ha v (hsub hv)).differentiableAt.differentiableWithinAt
  · exact fun v hv => hb v (hsub (sphere_subset_closedBall hv))

theorem analyticAt_integral_of_common_bounded_disk
    {X : Type*} [MeasurableSpace X] {mu : Measure X} [IsFiniteMeasure mu]
    {F : ℂ → X → ℂ} {z : ℂ} {r M : ℝ} (hr : 0<r)
    (hm : ∀ u∈closedBall z r,AEStronglyMeasurable (F u) mu)
    (ha : ∀ᵐ x∂mu,AnalyticOnNhd ℂ (fun u => F u x) (closedBall z r))
    (hb : ∀ᵐ x∂mu,∀ u∈closedBall z r,‖F u x‖≤M) :
    AnalyticAt ℂ (fun u => ∫ x,F u x∂mu) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [ball_mem_nhds z (half_pos hr)] with v hv
  have hv0 : v∈closedBall z r := closedBall_subset_closedBall (half_le_self hr.le)
    (ball_subset_closedBall hv)
  have hnb : closedBall z r∈𝓝 v :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hv) (fun u hu =>
      closedBall_subset_closedBall (half_le_self hr.le) (ball_subset_closedBall hu))
  have hfint : Integrable (F v) mu := (integrable_const M).mono'
    (hm v hv0) (hb.mono (fun x hx => hx v hv0))
  have hdm : AEStronglyMeasurable (fun x => deriv (fun u => F u x) v) mu :=
    aestronglyMeasurable_parameter_deriv hnb hm
      (ha.mono (fun x hx => (hx v hv0).differentiableAt))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun u x => deriv (fun w => F w x) u)
    (bound := fun _ : X => M/(r/2)) (isOpen_ball.mem_nhds hv)
    (Filter.eventually_of_mem hnb (fun u hu => hm u hu)) hfint hdm
    (show ∀ᵐ x∂mu,∀ u∈ball z (r/2),
      ‖deriv (fun w => F w x) u‖≤M/(r/2) from by
      filter_upwards [ha,hb] with x hx hbx
      exact fun u hu => parameter_disk_deriv_bound hr hx hbx (ball_subset_closedBall hu))
    (integrable_const _)
    (show ∀ᵐ x∂mu,∀ u∈ball z (r/2),
      HasDerivAt (fun w => F w x) (deriv (fun w => F w x) u) u from by
      filter_upwards [ha] with x hx
      intro u hu
      exact (hx u (closedBall_subset_closedBall (half_le_self hr.le)
        (ball_subset_closedBall hu))).differentiableAt.hasDerivAt)
  exact h.2.differentiableAt

theorem analyticOn_integral_of_common_bounded_disk
    {X : Type*} [MeasurableSpace X] {mu : Measure X} [IsFiniteMeasure mu]
    {F : ℂ → X → ℂ} {z : ℂ} {r M : ℝ}
    (hm : ∀ u∈closedBall z r,AEStronglyMeasurable (F u) mu)
    (ha : ∀ᵐ x∂mu,AnalyticOnNhd ℂ (fun u => F u x) (closedBall z r))
    (hb : ∀ᵐ x∂mu,∀ u∈closedBall z r,‖F u x‖≤M) :
    AnalyticOnNhd ℂ (fun u => ∫ x,F u x∂mu) (ball z r) := by
  intro v hv
  let s := (r-dist v z)/2
  have hs : 0<s := half_pos (sub_pos.mpr (mem_ball.mp hv))
  have hsub : closedBall v s⊆closedBall z r := by
    apply closedBall_subset_closedBall'
    have hv' := mem_ball.mp hv
    dsimp [s]
    linarith
  exact analyticAt_integral_of_common_bounded_disk hs
    (fun u hu => hm u (hsub hu)) (ha.mono (fun _ h => h.mono hsub))
    (hb.mono (fun _ h u hu => h u (hsub hu)))

end
end BoundaryJets.Tails

namespace BoundaryJets.Tails
noncomputable section
open Set Metric
open scoped BigOperators
set_option maxHeartbeats 600000

theorem transfer_log_real_lower {G : ℂ → ℂ} {z u : ℂ} {rho M : ℝ}
    (hG : AnalyticOnNhd ℂ G (closedBall z rho))
    (hb : ∀ w∈closedBall z rho, ‖deriv G w‖≤M)
    (hz : z∈closedBall z rho) (hu : u∈closedBall z rho) :
    (G z).re-M*‖u-z‖≤(G u).re := by
  have hm := (convex_closedBall z rho).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (hG w hw).differentiableAt) hb hz hu
  have hre : |(G u).re-(G z).re|≤‖G u-G z‖ := by
    simpa only [Complex.sub_re] using Complex.abs_re_le_norm (G u-G z)
  have hlo := (abs_le.mp (hre.trans hm)).1
  linarith

theorem transfer_sum_deriv_bound {N : ℕ} {gamma : Fin N → ℂ → ℂ}
    {z u : ℂ} {rho M : ℝ}
    (hgamma : ∀ i, AnalyticOnNhd ℂ (gamma i) (closedBall z rho))
    (hbound : ∀ i w, w∈closedBall z rho → ‖deriv (gamma i) w‖≤M)
    (hu : u∈closedBall z rho) :
    ‖deriv (fun w => ∑ i,gamma i w) u‖≤(N : ℝ)*M := by
  rw [deriv_fun_sum (fun i _ => (hgamma i u hu).differentiableAt)]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun i _ => hbound i u hu)).trans_eq (by simp))

end
end BoundaryJets.Tails

namespace BoundaryJets.Tails
noncomputable section
open Set MeasureTheory
open IsingBulk.AnisoF002.RegularTail
open BoundaryJets.Appendix
open scoped BigOperators

theorem fundamentalCube_measurable (d : ℕ) : MeasurableSet (fundamentalCube d) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

theorem fundamentalCube_finite (d : ℕ) : IsFiniteMeasure (volume.restrict (fundamentalCube d)) := by
  have hs : fundamentalCube d ⊆ Icc (fun _ : Fin d => -Real.pi) (fun _ => Real.pi) :=
    fun x hx => ⟨fun i => (hx i (mem_univ i)).1.le, fun i => (hx i (mem_univ i)).2⟩
  exact isFiniteMeasure_restrict.mpr ((measure_mono hs).trans_lt isCompact_Icc.measure_lt_top).ne

theorem retainedSines_nonneg {ell : ℕ} (q : Fin ell → ℝ) : 0≤retainedSines q :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem torusDensity_nonneg (d ell : ℕ) (hell : ell≤d+1) (t theta : ℝ) (x : Fin d→ℝ) :
    0≤torusDensity d ell hell t theta x := mul_nonneg (Real.exp_nonneg _) (retainedSines_nonneg _)

def transferSineWeight (d ell : ℕ) (hell : ell≤d+1) (theta : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  retainedSines (fun i : Fin ell =>
    transferConstrainedAngles d theta x (Fin.castLE hell i))

theorem transferShortAngle_measurable : Measurable transferShortAngle := by
  unfold transferShortAngle
  simp_rw [toIocMod,toIocDiv_eq_neg_floor,zsmul_eq_mul]
  fun_prop

theorem transferConstrainedAngles_measurable (d : ℕ) (theta : ℝ) :
    Measurable (transferConstrainedAngles d theta) := by
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [transferConstrainedAngles,Fin.snoc_last]
    exact transferShortAngle_measurable.comp
      (measurable_const.sub (Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)))
  · simpa only [transferConstrainedAngles,Fin.snoc_castSucc] using measurable_pi_apply j

theorem transferSineWeight_measurable (d ell : ℕ) (hell : ell≤d+1) (theta : ℝ) :
    Measurable (transferSineWeight d ell hell theta) := by
  unfold transferSineWeight retainedSines
  apply Finset.measurable_prod
  intro ij _
  exact (((measurable_pi_apply (Fin.castLE hell ij.1)).comp
    (transferConstrainedAngles_measurable d theta)).sub
      ((measurable_pi_apply (Fin.castLE hell ij.2)).comp
        (transferConstrainedAngles_measurable d theta))).div_const 2 |>.sin |>.pow_const 2

theorem transferSineWeight_nonneg (d ell : ℕ) (hell : ell≤d+1)
    (theta : ℝ) (x : Fin d → ℝ) : 0≤transferSineWeight d ell hell theta x :=
  retainedSines_nonneg _

theorem transferSineWeight_le_one (d ell : ℕ) (hell : ell≤d+1)
    (theta : ℝ) (x : Fin d → ℝ) : transferSineWeight d ell hell theta x≤1 := by
  apply Finset.prod_le_one₀
  · intro ij _
    exact sq_nonneg _
  · intro ij _
    exact Real.sin_sq_le_one _

theorem torusDensity_measurable (d ell : ℕ) (hell : ell≤d+1)
    (t theta : ℝ) : Measurable (torusDensity d ell hell t theta) := by
  unfold torusDensity
  have hs := Finset.measurable_sum Finset.univ (fun i _ =>
    ((measurable_pi_apply i).comp (transferConstrainedAngles_measurable d theta)).pow_const 2)
  exact ((measurable_const.mul hs).exp).mul (transferSineWeight_measurable d ell hell theta)

theorem torusDensity_integrable (d ell : ℕ) (hell : ell≤d+1)
    {t : ℝ} (ht : 0≤t) (theta : ℝ) :
    IntegrableOn (torusDensity d ell hell t theta) (fundamentalCube d) := by
  have : IsFiniteMeasure (volume.restrict (fundamentalCube d)) :=
    fundamentalCube_finite d
  apply (integrable_const (1 : ℝ)).mono'
    (torusDensity_measurable d ell hell t theta).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (torusDensity_nonneg d ell hell t theta x)]
  have he : Real.exp (-t*(∑ i,transferConstrainedAngles d theta x i^2))≤1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  exact (mul_le_mul_of_nonneg_right he (transferSineWeight_nonneg d ell hell theta x)).trans
    (by simpa only [one_mul] using transferSineWeight_le_one d ell hell theta x)

end
end BoundaryJets.Tails

namespace BoundaryJets.Tails
noncomputable section
open Set Metric MeasureTheory
open IsingBulk.AnisoF002.RegularTail
open scoped BigOperators
set_option maxHeartbeats 800000

def transferMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  volume.restrict (fundamentalCube d)

instance transferMeasure_isFinite (d : ℕ) : IsFiniteMeasure (transferMeasure d) :=
  fundamentalCube_finite d

structure TransferDiskInput (d : ℕ) (theta : ℝ) (z : ℂ) where
  rho : ℝ
  c : ℝ
  y : ℝ
  E : ℝ
  M : ℝ
  rho_pos : 0<rho
  c_pos : 0<c
  y_nonneg : 0≤y
  E_nonneg : 0≤E
  M_nonneg : 0≤M
  A : ℂ → (Fin d → ℝ) → ℂ
  G : ℂ → (Fin d → ℝ) → ℂ
  A_analytic : ∀ x∈fundamentalCube d,AnalyticOnNhd ℂ (fun u => A u x) (closedBall z rho)
  G_analytic : ∀ x∈fundamentalCube d,AnalyticOnNhd ℂ (fun u => G u x) (closedBall z rho)
  A_measurable : ∀ u∈closedBall z rho,AEStronglyMeasurable (A u) (transferMeasure d)
  G_measurable : ∀ u∈closedBall z rho,AEStronglyMeasurable (G u) (transferMeasure d)
  amplitude : ∀ x∈fundamentalCube d,∀ u∈closedBall z rho,‖A u x‖≤E
  log_deriv : ∀ x∈fundamentalCube d,∀ u∈closedBall z rho,‖deriv (fun w => G w x) u‖≤M
  attenuation : ∀ x∈fundamentalCube d,
    c*((d+1 : ℕ)*y+∑ i,transferConstrainedAngles d theta x i^2)≤(G z x).re

namespace TransferDiskInput
variable {d : ℕ} {theta : ℝ} {z : ℂ} (a : TransferDiskInput d theta z)

def density (ell : ℕ) (hell : ell≤d+1) (L : ℕ) (u : ℂ) (x : Fin d → ℝ) : ℂ :=
  a.A u x*Complex.exp (-(L : ℂ)*a.G u x)*(transferSineWeight d ell hell theta x : ℂ)

def coefficient (ell : ℕ) (hell : ell≤d+1) (L : ℕ) (u : ℂ) : ℂ :=
  ((d+1).factorial : ℂ)⁻¹ * ((2*Real.pi : ℝ) : ℂ)⁻¹^d *
    ∫ x,a.density ell hell L u x ∂transferMeasure d

theorem density_analytic (ell : ℕ) (hell : ell≤d+1) (L : ℕ)
    {x : Fin d → ℝ} (hx : x∈fundamentalCube d) :
    AnalyticOnNhd ℂ (fun u => a.density ell hell L u x) (closedBall z a.rho) := by
  intro u hu
  exact ((a.A_analytic x hx u hu).mul
    ((analyticAt_const.mul (a.G_analytic x hx u hu)).cexp)).mul analyticAt_const

theorem density_measurable (ell : ℕ) (hell : ell≤d+1) (L : ℕ)
    {u : ℂ} (hu : u∈closedBall z a.rho) :
    AEStronglyMeasurable (a.density ell hell L u) (transferMeasure d) := by
  have hw : AEStronglyMeasurable (fun x => (transferSineWeight d ell hell theta x : ℂ))
      (transferMeasure d) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (transferSineWeight_measurable d ell hell theta).aestronglyMeasurable
  exact ((a.A_measurable u hu).mul (Complex.continuous_exp.comp_aestronglyMeasurable
    ((a.G_measurable u hu).const_mul (-(L : ℂ))))).mul hw

theorem density_norm_bound (ell : ℕ) (hell : ell≤d+1) (L : ℕ)
    {u : ℂ} (hu : u∈closedBall z a.rho) {x : Fin d → ℝ} (hx : x∈fundamentalCube d)
    {R : ℝ} (hR : (L : ℝ)*‖u-z‖≤R) :
    ‖a.density ell hell L u x‖≤
      (a.E*Real.exp (a.M*R)*Real.exp (-a.c*(L : ℝ)*(d+1 : ℕ)*a.y))*
        torusDensity d ell hell (a.c*L) theta x := by
  have hre := transfer_log_real_lower (a.G_analytic x hx) (a.log_deriv x hx)
    (mem_closedBall_self a.rho_pos.le) hu
  have hatt := a.attenuation x hx
  have hLm : 0≤(L : ℝ) := Nat.cast_nonneg L
  have he : -(L : ℝ)*(a.G u x).re≤a.M*R-
      a.c*(L : ℝ)*((d+1 : ℕ)*a.y+∑ i,transferConstrainedAngles d theta x i^2) := by
    have h1 := mul_le_mul_of_nonneg_left hre hLm
    have h2 := mul_le_mul_of_nonneg_left hatt hLm
    have h3 := mul_le_mul_of_nonneg_left hR a.M_nonneg
    nlinarith
  calc
    ‖a.density ell hell L u x‖ =
        ‖a.A u x‖*Real.exp (-(L : ℝ)*(a.G u x).re)*transferSineWeight d ell hell theta x := by
      simp only [density,norm_mul,Complex.norm_exp,Complex.norm_real,
        Real.norm_of_nonneg (transferSineWeight_nonneg d ell hell theta x)]
      simp
    _ ≤ a.E*Real.exp (a.M*R-a.c*(L : ℝ)*
        ((d+1 : ℕ)*a.y+∑ i,transferConstrainedAngles d theta x i^2))*
        transferSineWeight d ell hell theta x :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (a.amplitude x hx u hu) (Real.exp_le_exp.mpr he)
          (Real.exp_nonneg _) a.E_nonneg) (transferSineWeight_nonneg d ell hell theta x)
    _ = _ := by
      rw [show a.M*R-a.c*(L : ℝ)*
        ((d+1 : ℕ)*a.y+∑ i,transferConstrainedAngles d theta x i^2) =
        (a.M*R-a.c*(L : ℝ)*(d+1 : ℕ)*a.y)+
        (-(a.c*(L : ℝ))*(∑ i,transferConstrainedAngles d theta x i^2)) by ring,
        Real.exp_add,sub_eq_add_neg,Real.exp_add]
      unfold torusDensity transferSineWeight
      ring

theorem density_uniform_bound (ell : ℕ) (hell : ell≤d+1) (L : ℕ)
    {u : ℂ} (hu : u∈closedBall z a.rho) {x : Fin d → ℝ} (hx : x∈fundamentalCube d) :
    ‖a.density ell hell L u x‖≤a.E*Real.exp (a.M*((L : ℝ)*a.rho)) := by
  have hnorm : ‖u-z‖≤a.rho := mem_closedBall_iff_norm.mp hu
  have h := a.density_norm_bound ell hell L hu hx
    (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg L))
  have hG : torusDensity d ell hell (a.c*L) theta x≤1 := by
    have he : Real.exp (-(a.c*(L : ℝ))*(∑ i,transferConstrainedAngles d theta x i^2))≤1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg a.c_pos.le (Nat.cast_nonneg L)))
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    exact (mul_le_mul_of_nonneg_right he (transferSineWeight_nonneg d ell hell theta x)).trans
      (by simpa only [one_mul] using transferSineWeight_le_one d ell hell theta x)
  have hy : Real.exp (-a.c*(L : ℝ)*(d+1 : ℕ)*a.y)≤1 := by
    apply Real.exp_le_one_iff.mpr
    have hh := mul_nonneg a.c_pos.le
      (mul_nonneg (Nat.cast_nonneg L) (mul_nonneg (by positivity : (0 : ℝ)≤(d+1 : ℕ)) a.y_nonneg))
    nlinarith
  have hB : 0≤a.E*Real.exp (a.M*((L : ℝ)*a.rho)) :=
    mul_nonneg a.E_nonneg (Real.exp_nonneg _)
  refine h.trans ?_
  simpa only [mul_one] using mul_le_mul
    (mul_le_mul_of_nonneg_left hy hB) hG
    (torusDensity_nonneg d ell hell (a.c*L) theta x)
    (mul_nonneg hB (by norm_num : (0 : ℝ)≤1))

theorem coefficient_analytic (ell : ℕ) (hell : ell≤d+1) (L : ℕ) :
    AnalyticOnNhd ℂ (a.coefficient ell hell L) (ball z a.rho) := by
  have hf := analyticOn_integral_of_common_bounded_disk
    (F := a.density ell hell L) (mu := transferMeasure d)
    (fun u hu => a.density_measurable ell hell L hu)
    ((ae_restrict_mem (fundamentalCube_measurable d)).mono (fun x hx => a.density_analytic ell hell L hx))
    ((ae_restrict_mem (fundamentalCube_measurable d)).mono
      (fun x hx u hu => a.density_uniform_bound ell hell L hu hx))
  exact fun u hu => analyticAt_const.mul (hf u hu)

end TransferDiskInput
end
end BoundaryJets.Tails

namespace BoundaryJets.Tails
noncomputable section
open Set Metric MeasureTheory
open BoundaryJets.Appendix
open scoped BigOperators
set_option maxHeartbeats 900000

namespace TransferDiskInput
variable {d : ℕ} {theta : ℝ} {z : ℂ} (a : TransferDiskInput d theta z)

def explicitBound (ell : ℕ) (L : ℕ) : ℝ :=
  ((d+1).factorial : ℝ)⁻¹ * (2*Real.pi)⁻¹^d *
    (a.E*Real.exp (a.M*a.rho)*Real.exp (-a.c*(L : ℝ)*(d+1 : ℕ)*a.y)) *
    (shapeConstant d ell (a.c*L) *
      ((1+Real.sqrt (Real.pi/((a.c*L/((d+1:ℕ):ℝ))*Real.pi^2/2))) *
      Real.exp (-(a.c*L/((d+1:ℕ):ℝ))*(LinIsing.UISDC.Winding.windingDistance theta)^2/2)))

theorem coefficient_norm_local (hd : 0<d) (ell : ℕ) (hell : ell≤d+1) {L : ℕ} (hL : 1≤L)
    (htheta : |theta|≤Real.pi) {u : ℂ}
    (hu : u∈closedBall z (a.rho/((L : ℝ)+1))) :
    ‖a.coefficient ell hell L u‖≤a.explicitBound ell L := by
  have hLp : 0<(L : ℝ) := by exact_mod_cast (show 0<L by omega)
  have ht : 0<a.c*L := mul_pos a.c_pos hLp
  have hu0 : u∈closedBall z a.rho := closedBall_subset_closedBall
    (div_le_self a.rho_pos.le (by linarith)) hu
  have hcost : (L : ℝ)*‖u-z‖≤a.rho := by
    have hd := mem_closedBall_iff_norm.mp hu
    have hm := mul_le_mul_of_nonneg_left hd hLp.le
    have hq : (L : ℝ)*(a.rho/((L : ℝ)+1))≤a.rho := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0<(L : ℝ)+1)).mpr
      nlinarith [a.rho_pos]
    exact hm.trans hq
  let B := a.E*Real.exp (a.M*a.rho)*Real.exp (-a.c*(L : ℝ)*(d+1 : ℕ)*a.y)
  have hB : 0≤B := mul_nonneg (mul_nonneg a.E_nonneg (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have hg := torusDensity_integrable d ell hell ht.le theta
  have hb : ‖∫ x,a.density ell hell L u x∂transferMeasure d‖≤
      B*(∫ x in fundamentalCube d,torusDensity d ell hell (a.c*L) theta x) := by
    have h := norm_integral_le_of_norm_le (hg.const_mul B)
      ((ae_restrict_mem (fundamentalCube_measurable d)).mono
        (fun x hx => a.density_norm_bound ell hell L hu0 hx hcost))
    simpa only [integral_const_mul,transferMeasure] using h
  have htotal := hb.trans (mul_le_mul_of_nonneg_left
    (torus_gaussian_all_lifts hd ell hell ht htheta) hB)
  have hscale : ‖((d+1).factorial : ℂ)⁻¹ * ((2*Real.pi : ℝ) : ℂ)⁻¹^d‖ =
      ((d+1).factorial : ℝ)⁻¹*(2*Real.pi)⁻¹^d := by
    rw [norm_mul,norm_inv,norm_natCast,norm_pow,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg Real.two_pi_pos.le]
  rw [coefficient,norm_mul,hscale]
  convert mul_le_mul_of_nonneg_left htotal (by positivity :
    0≤((d+1).factorial : ℝ)⁻¹*(2*Real.pi)⁻¹^d) using 1; dsimp [explicitBound,B]; ring

/-- Cauchy's estimate for the true normalized integral U_(L,N), with
the original nearest-lift Gaussian and the common radius before L,j. -/
theorem coefficient_jet_explicit (hd : 0<d) (ell : ℕ) (hell : ell≤d+1) {L : ℕ} (hL : 1≤L)
    (htheta : |theta|≤Real.pi) (j : ℕ) :
    ‖iteratedDeriv j (a.coefficient ell hell L) z‖≤
      (j.factorial : ℝ)*a.explicitBound ell L/(a.rho/((L : ℝ)+1))^j := by
  have hLp : 0<(L : ℝ) := by exact_mod_cast (show 0<L by omega)
  have hr : 0<a.rho/((L : ℝ)+1) := div_pos a.rho_pos (by positivity)
  have hsub : closedBall z (a.rho/((L : ℝ)+1))⊆ball z a.rho := by
    apply closedBall_subset_ball
    exact (div_lt_self a.rho_pos (by linarith))
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact fun u hu => (a.coefficient_analytic ell hell L u (hsub hu)).differentiableAt.differentiableWithinAt
  · exact fun u hu => a.coefficient_norm_local hd ell hell hL htheta (sphere_subset_closedBall hu)

end TransferDiskInput
end
end BoundaryJets.Tails
