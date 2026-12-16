import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Tactic

/-! Integrating a resolvent on a compact contour preserves joint
analyticity in both independent complex variables. The proof uses the
geometric operator series in the Banach algebra of continuous functions. -/
namespace LinIsing.UISDC.ResolventAverage
noncomputable section
open Set Filter MeasureTheory Metric Complex
open scoped Topology Ring

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

theorem int_cont (μ : Measure X) [IsFiniteMeasure μ] (f : C(X,ℂ)) : Integrable f μ :=
  (integrableOn_univ.mp (f.continuous.continuousOn.integrableOn_compact isCompact_univ))

def integrateCLM (μ : Measure X) [IsFiniteMeasure μ] : C(X,ℂ)→L[ℂ]ℂ :=
  LinearMap.mkContinuous {
    toFun := fun f => ∫ x,f x ∂μ
    map_add' := fun f g => integral_add (int_cont μ f) (int_cont μ g)
    map_smul' := fun t f => integral_smul t (fun x => f x) }
    (μ.real univ) fun f => (norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x)).trans_eq (mul_comm _ _)

private def denominator (g : C(X,ℂ)) (s : ℂ) : C(X,ℂ) := 1-s • g

omit [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem invert_apply (g : C(X,ℂ)) (u : ℂ) (h : ∀ x,1-u*g x≠0) (x : X) :
    Ring.inverse (denominator g u) x = (1-u*g x)⁻¹ := by
  have hu : IsUnit (denominator g u) := (denominator g u).isUnit_iff_forall_ne_zero.mpr h
  have hh := congrArg (fun f : C(X,ℂ) => f x) (Ring.inverse_mul_cancel _ hu)
  change Ring.inverse (denominator g u) x*(1-u*g x)=1 at hh
  exact (eq_inv_of_mul_eq_one_left hh)

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
private theorem geometric_analytic (g : C(X,ℂ)) :
    AnalyticAt ℂ (fun s : ℂ => Ring.inverse (denominator g s)) 0 := by
  have hg : AnalyticAt ℂ (fun s : ℂ => s • g) 0 := analyticAt_id.smul analyticAt_const
  exact (analyticAt_inverse_one_sub ℂ C(X,ℂ)).fun_comp_of_eq hg (zero_smul _ _)

/-- The amplitude and the two circle multipliers are bounded continuous
functions on the actual compact integration space. -/
theorem double_resolvent_analytic (μ : Measure X) [IsFiniteMeasure μ] (F g₁ g₂ : C(X,ℂ)) :
    AnalyticAt ℂ (fun y : ℂ × ℂ => ∫ x, F x*(1-y.1*g₁ x)⁻¹*(1-y.2*g₂ x)⁻¹ ∂μ) 0 := by
  let keys := fun (g : C(X,ℂ)) (s : ℂ) => Ring.inverse (denominator g s)
  have h₁ : AnalyticAt ℂ (keys g₁ ∘ Prod.fst) (0:ℂ × ℂ) := (geometric_analytic g₁).comp_of_eq (f:=Prod.fst) analyticAt_fst rfl
  have h₂ : AnalyticAt ℂ (keys g₂ ∘ Prod.snd) (0:ℂ × ℂ) := (geometric_analytic g₂).comp_of_eq (f:=Prod.snd) analyticAt_snd rfl
  let K := fun y : ℂ × ℂ => F*(keys g₁ y.1)*(keys g₂ y.2)
  have hK : AnalyticAt ℂ K 0 := (analyticAt_const.mul h₁).mul h₂
  have hA : AnalyticAt ℂ ((integrateCLM μ) ∘ K) 0 := ((integrateCLM μ).analyticAt _).comp hK
  apply hA.congr
  have hsmall (g : C(X,ℂ)) : ∀ᶠ s : ℂ in 𝓝 0, ∀ x,1-s*g x≠0 := by
    have hc : Continuous (fun s : ℂ => ‖s‖*‖g‖) := continuous_norm.mul continuous_const
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
      (show ‖(0:ℂ)‖*‖g‖<1 by simp)] with s hs x
    apply sub_ne_zero.mpr
    intro he
    have hm : ‖s*g x‖ < 1 := by
      rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) (norm_nonneg _)).trans_lt hs
    rw [←he,norm_one] at hm
    exact hm.false
  filter_upwards [((continuous_fst.tendsto (0:ℂ × ℂ)).eventually (hsmall g₁)),
    ((continuous_snd.tendsto (0:ℂ × ℂ)).eventually (hsmall g₂))] with y h₁ h₂
  symm
  change (∫ x,F x*(1-y.1*g₁ x)⁻¹*(1-y.2*g₂ x)⁻¹ ∂μ)=∫ x,(K y) x ∂μ
  apply integral_congr_ae (Filter.Eventually.of_forall _)
  intro x
  change _=F x * Ring.inverse (denominator g₁ y.1) x * Ring.inverse (denominator g₂ y.2) x
  rw [invert_apply g₁ y.1 h₁ x,invert_apply g₂ y.2 h₂ x]

end
end LinIsing.UISDC.ResolventAverage
