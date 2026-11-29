import IsingCommon.UISDCLocalJointDescent

/-! Uniform holomorphic descent of the complete angular average. A
symmetric radial Cauchy kernel is integrated on the product of both
contours and the compact angular space. -/
namespace LinIsing.UISDC.ResolventAverage
noncomputable section
open Set Filter MeasureTheory Metric Complex
open scoped Topology BigOperators

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem joint_angular_square_average (μ : Measure X) [IsFiniteMeasure μ]
    {R : ℝ} (hR : 0<R) {H : E × (ℂ × ℂ) → ℂ} {g : X → E} (hg : Continuous g)
    (hH : ∀ x : X, ∀ a b : ℂ, ‖a‖≤R → ‖b‖≤R → AnalyticAt ℂ H (g x,(a,b))) :
    ∃ B : ℂ × ℂ → ℂ, AnalyticAt ℂ B 0 ∧ ∀ z w : ℂ, ‖z‖<R → ‖w‖<R →
      B (z,w^2)=∫ x,(H (g x,(z,w))+H (g x,(z,-w)))/2 ∂μ := by
  let p : X × Torus → E × (ℂ × ℂ) := fun t => (g t.1,squarePoints R t.2)
  have hp : Continuous p := (hg.comp continuous_fst).prodMk ((squarePoints_continuous R).comp continuous_snd)
  let F : C(X × Torus,ℂ) := ⟨H ∘ p,by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hH t.1 _ _ (circlePoint_norm hR t.2.1).le (circlePoint_norm hR t.2.2).le).continuousAt.comp
      (f:=p) hp.continuousAt⟩
  let g₁ : C(X × Torus,ℂ) := (firstMultiplier R hR).comp (ContinuousMap.snd : C(X × Torus,Torus))
  let g₂ : C(X × Torus,ℂ) := (squareMultiplier R hR).comp (ContinuousMap.snd : C(X × Torus,Torus))
  let M : Measure (X × Torus) := μ.prod torusMeasure
  let : IsFiniteMeasure M := inferInstanceAs (IsFiniteMeasure (μ.prod torusMeasure))
  let c : ℂ := 2*Real.pi
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  let B : ℂ × ℂ → ℂ := fun y => (c^2)⁻¹*(∫ t,F t*(1-y.1*g₁ t)⁻¹*(1-y.2*g₂ t)⁻¹ ∂M)
  refine ⟨B,analyticAt_const.mul (double_resolvent_analytic M F g₁ g₂),?_⟩
  intro z w hz hw
  let f := fun x : X => fun y : ℂ × ℂ => H (g x,y)
  let K := fun t : X × Torus => torusKernel (f t.1) R z (w^2) t.2
  have h₁ := (circlePoint_continuous R).comp (continuous_fst.comp (continuous_snd (X:=X) (Y:=Torus)))
  have h₂ := (circlePoint_continuous R).comp (continuous_snd.comp (continuous_snd (X:=X) (Y:=Torus)))
  have hK : Continuous K := (F.continuous.mul
    ((continuous_const.sub (continuous_const.div h₁ (fun t => circlePoint_ne hR t.2.1))).inv₀
      (fun t => kernel_den_ne hR hz t.2.1))).mul
    ((continuous_const.sub (continuous_const.div (h₂.pow 2) (fun t => pow_ne_zero 2 (circlePoint_ne hR t.2.2)))).inv₀
      (fun t => squared_kernel_ne hR hw t.2.2))
  have hKi : Integrable K (μ.prod torusMeasure) := int_cont M ⟨K,hK⟩
  have he : B (z,w^2)=(c^2)⁻¹*∫ t,K t ∂μ.prod torusMeasure := by
    dsimp only [B,K,torusKernel,F,g₁,g₂,firstMultiplier,squareMultiplier,ContinuousMap.comp_apply,
      ContinuousMap.snd_apply,p,M,f,ContinuousMap.coe_mk,Function.comp_apply]
    simp only [div_eq_mul_inv,squarePoints]
    rfl
  have row (x : X) :
      (∫ t : Torus,K (x,t) ∂torusMeasure)= c^2*((H (g x,(z,w))+H (g x,(z,-w)))/2) := by
    change (∫ t : Torus,torusKernel (f x) R z (w^2) t ∂torusMeasure)=
      (2*Real.pi:ℂ)^2*((f x (z,w)+f x (z,-w))/2)
    apply joint_cauchy_symmetric (f:=f x) hR _ hz hw
    intro a b ha hb
    exact (hH x a b ha hb).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  rw [he,integral_prod _ hKi,show (fun x : X => ∫ t : Torus,K (x,t) ∂torusMeasure)=_
    from funext row,integral_const_mul,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 hc),one_mul]

end
end LinIsing.UISDC.ResolventAverage
