import IsingCommon.UISDCLocalLinearRouche

/-! A uniform derivative margin turns the averaged shape error into a
genuine Rouché circle. The same derivative bound gives injectivity on the
original common disk, including at zero shape. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology Interval

theorem derivative_increment_bound {f : ℂ→ℂ} {a c : ℂ} {r M : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hb : ∀ z∈closedBall c r,‖deriv f z-a‖≤M)
    {x y : ℂ} (hx : x∈closedBall c r) (hy : y∈closedBall c r) :
    ‖f y-f x-a*(y-x)‖≤M*‖y-x‖ := by
  let P := fun z : ℂ => f z-a*z
  have hD (z : ℂ) (hz : z∈closedBall c r) : HasDerivWithinAt P (deriv f z-a) (closedBall c r) z := by
    have h := ((hf z hz).differentiableAt.hasDerivAt.sub ((hasDerivAt_id z).const_mul a)).hasDerivWithinAt (s:=closedBall c r)
    convert h using 1 <;> first | rfl | simp
  have h := (convex_closedBall c r).norm_image_sub_le_of_norm_hasDerivWithin_le hD hb hx hy
  have he : P y-P x=f y-f x-a*(y-x) := by dsimp [P];ring
  rwa [he] at h

theorem quantitative_linear_rouche {f : ℂ→ℂ} {c a : ℂ} {r R : ℝ}
    (hR : 0<R) (hRr : R≤r) (ha : a≠0) (hf : AnalyticOnNhd ℂ f (closedBall c r))
    (hb : ∀ z∈closedBall c r,‖deriv f z-a‖≤‖a‖/2) (hcenter : ‖f c‖<‖a‖*R/2) :
    (∮ z in C(c,R),deriv f z/f z)=2*(Real.pi:ℂ)*I ∧
    ∃ T∈ball c R,f T=0 ∧ deriv f T≠0 ∧ ∀ z∈closedBall c r,f z=0 → z=T := by
  have hr := hR.trans_le hRr
  have hcl : closedBall c R⊆closedBall c r := closedBall_subset_closedBall hRr
  have hnear (z : ℂ) (hz : z∈sphere c R) : ‖f z-a*(z-c)‖<‖a*(z-c)‖ := by
    have h := derivative_increment_bound hf hb (mem_closedBall_self hr.le) (hcl (sphere_subset_closedBall hz))
    rw [mem_sphere_iff_norm.mp hz] at h
    rw [norm_mul,mem_sphere_iff_norm.mp hz]
    have h₁ : f z-a*(z-c)=f z-f c-a*(z-c)+f c := by ring
    rw [h₁]
    exact (norm_add_le _ _).trans_lt (by linarith)
  obtain ⟨hc,T,hT,hfT⟩ := linear_rouche hR ha (hf.mono hcl) hnear
  have hT' := hcl (ball_subset_closedBall hT)
  have hap := norm_pos_iff.mpr ha
  refine ⟨hc,T,hT,hfT,?_,?_⟩
  · intro hz
    have h := hb T hT'
    rw [hz,zero_sub,norm_neg] at h
    linarith
  · intro z hz he
    have h := derivative_increment_bound hf hb hT' hz
    rw [he,hfT,sub_zero,zero_sub,norm_neg,norm_mul] at h
    by_contra hne
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    nlinarith only [h,mul_pos hap hp]

end
end LinIsing.UISDC.Negative
