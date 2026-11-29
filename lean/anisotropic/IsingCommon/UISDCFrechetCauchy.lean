import IsingCommon.UISDCDirectionalCauchy
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A Banach-space Cauchy estimate on the actual complex Fréchet derivative.
No joint Taylor-series representation of the given holomorphic chart is
assumed. One complex scalar circle in each tested direction suffices. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Metric Complex MeasureTheory
open scoped Topology
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem norm_fderiv_cauchy {f : X→ℂ} {x : X} {r M : ℝ} (hr : 0<r)
    (hf : ∀ y∈closedBall x r,DifferentiableAt ℂ f y) (hb : ∀ y∈closedBall x r,‖f y‖≤M) :
    ‖fderiv ℂ f x‖≤M/r := by
  have hM := (norm_nonneg (f x)).trans (hb x (mem_closedBall_self hr.le))
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hM hr.le)
  intro v hv
  let γ := fun z : ℂ=>x+z•v
  have hd (z : ℂ) : HasDerivAt γ v z := by simpa [γ] using (((hasDerivAt_id z).smul_const v).const_add x)
  have hγ (z : ℂ) (hz : z∈closedBall 0 r) : γ z∈closedBall x r := by
    rw [mem_closedBall_iff_norm,sub_zero] at hz
    simpa [γ,mem_closedBall,dist_eq_norm,norm_smul,hv] using hz
  have hA : DiffContOnCl ℂ (f ∘ γ) (ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact fun z hz=>((hf _ (hγ z hz)).comp _ (hd z).differentiableAt).differentiableWithinAt
  have e := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f:=f ∘ γ) hr hA
    (fun z hz=>hb _ (hγ z (sphere_subset_closedBall hz)))
  have e' := ((hf x (mem_closedBall_self hr.le)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hd 0) (by simp [γ])).deriv
  simpa only [e'] using e

theorem line_derivative_circle {f : X→ℂ} {y v : X} {r : ℝ} (hr : 0<r)
    (hf : ∀ z∈closedBall (0:ℂ) r,DifferentiableAt ℂ f (y+z•v)) :
    ∫ s in Icc 0 (2*Real.pi),deriv (circleMap (0:ℂ) r) s*(1/(circleMap 0 r s)^2)*f (y+circleMap 0 r s•v)=
      (2*(Real.pi:ℂ)*I)*(fderiv ℂ f y v) := by
  let γ := fun z : ℂ=>y+z•v
  have hd (z : ℂ) : HasDerivAt γ v z := by simpa [γ] using (((hasDerivAt_id z).smul_const v).const_add y)
  have he := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul (f:=f ∘ γ) hr 1
    (fun z hz=>(hf z hz).comp z (hd z).differentiableAt |>.differentiableWithinAt)
  rw [circleIntegral_def_Icc] at he
  have hy : DifferentiableAt ℂ f y := by simpa using hf 0 (mem_closedBall_self hr.le)
  have e' := (hy.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hd 0) (by simp [γ])).deriv
  simpa only [γ,Function.comp_apply,sub_zero,show (1:ℕ)+1=2 by rfl,smul_eq_mul,mul_assoc,
    iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one,e'] using he

end
end LinIsing.UISDC.Noncollinear
