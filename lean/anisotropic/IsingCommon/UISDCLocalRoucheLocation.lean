import IsingCommon.UISDCLocalQuantitativeRouche

/-! The location error follows on the original common Rouché circle
also at zero shape; no division by the shape is needed. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology Interval

theorem rouche_zero_location {f : ℂ→ℂ} {c a : ℂ} {r : ℝ}
    (hr : 0<r) (ha : a≠0) (hf : AnalyticOnNhd ℂ f (closedBall c r))
    (hb : ∀ z∈closedBall c r,‖deriv f z-a‖≤‖a‖/2) (hc : ‖f c‖<‖a‖*r/2) :
    (∮ z in C(c,r),deriv f z/f z)=2*(Real.pi:ℂ)*I ∧
    ∃ T∈ball c r,f T=0 ∧ deriv f T≠0 ∧ ‖T-c‖≤2*‖f c‖/‖a‖ ∧ ∀ z∈closedBall c r,f z=0 → z=T := by
  obtain ⟨hw,T,hT,hfT,hder,hu⟩ := quantitative_linear_rouche hr le_rfl ha hf hb hc
  refine ⟨hw,T,hT,hfT,hder,?_,hu⟩
  have hinc := derivative_increment_bound hf hb (mem_closedBall_self hr.le) (ball_subset_closedBall hT)
  rw [hfT,zero_sub] at hinc
  have he : a*(T-c)= -(-f c-a*(T-c))-f c := by ring
  have h : ‖a‖*‖T-c‖≤‖-f c-a*(T-c)‖+‖f c‖ := by
    calc ‖a‖*‖T-c‖=‖a*(T-c)‖ := (norm_mul _ _).symm
         _=‖-(-f c-a*(T-c))-f c‖ := congrArg norm he
         _≤‖-(-f c-a*(T-c))‖+‖f c‖ := norm_sub_le _ _
         _=_ := by rw [norm_neg]
  apply (le_div_iff₀ (norm_pos_iff.mpr ha)).mpr
  linarith only [h,hinc]

end
end LinIsing.UISDC.Negative
