import IsingCommon.UISDCLocalPhaseEstimates

/-! Original 2359–2373. Localized scalar, temperature and angular Taylor bounds on the physical two-variable phase. See negative-sharp-taylor-reuse.tsv. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter
open scoped Topology BigOperators

theorem analytic_joint_uniform_estimates {H : ℂ × ℂ → ℂ}
    (hH : AnalyticAt ℂ H (0, 0)) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ AnalyticOnNhd ℂ H (Metric.ball (0, 0) r) ∧
      (∀ p ∈ Metric.ball (0, 0) r, ‖fderiv ℂ H p‖ ≤ M) ∧
      ∀ p ∈ Metric.ball (0, 0) r, ∀ q ∈ Metric.ball (0, 0) r,
        ‖H q - H p - fderiv ℂ H p (q - p)‖ ≤ M * ‖q - p‖ ^ 2 := by
  let M : ℝ := ‖fderiv ℂ H (0, 0)‖ + ‖fderiv ℂ (fderiv ℂ H) (0, 0)‖ + 2
  have hM : 0 < M := by dsimp [M]; positivity
  have hb₁ : ∀ᶠ p in 𝓝 (0, 0), ‖fderiv ℂ H p‖ < M :=
    hH.fderiv.continuousAt.norm.eventually (Iio_mem_nhds (by
      dsimp [M]; linarith [norm_nonneg (fderiv ℂ (fderiv ℂ H) (0, 0))]))
  have hb₂ : ∀ᶠ p in 𝓝 (0, 0), ‖fderiv ℂ (fderiv ℂ H) p‖ < M :=
    hH.fderiv.fderiv.continuousAt.norm.eventually (Iio_mem_nhds (by
      dsimp [M]; linarith [norm_nonneg (fderiv ℂ H (0, 0))]))
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp
    (hH.eventually_analyticAt.and (hb₁.and hb₂))
  have ha (p : ℂ × ℂ) (hp : p ∈ Metric.ball (0, 0) r) := hh (Metric.mem_ball.mp hp)
  have hLip (p : ℂ × ℂ) (hp : p ∈ Metric.ball (0, 0) r)
      (q : ℂ × ℂ) (hq : q ∈ Metric.ball (0, 0) r) :
      ‖fderiv ℂ H q - fderiv ℂ H p‖ ≤ M * ‖q - p‖ :=
    (convex_ball (0 : ℂ × ℂ) r).norm_image_sub_le_of_norm_fderiv_le
      (fun a ha' => (ha a ha').1.fderiv.differentiableAt)
      (fun a ha' => (ha a ha').2.2.le) hp hq
  refine ⟨r, M, hr, hM, (fun p hp => (ha p hp).1),
    (fun p hp => (ha p hp).2.1.le), ?_⟩
  intro p hp q hq
  have hs := (convex_ball (0 : ℂ × ℂ) r).segment_subset hp hq
  have hb : ∀ a ∈ segment ℝ p q, ‖fderiv ℂ H a - fderiv ℂ H p‖ ≤ M * ‖q - p‖ := by
    intro a ha'
    exact (hLip p hp a (hs ha')).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment ha') hM.le)
  have he := (convex_segment p q).norm_image_sub_le_of_norm_fderiv_le'
    (fun a ha' => (ha a (hs ha')).1.differentiableAt) hb
    (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  simpa only [pow_two, mul_assoc] using he

def phaseTemperatureDerivative (g : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  fderiv ℂ g p (1, 0)

theorem scalar_power_bound_of_derivative {s : Set ℂ} (hs : Convex ℝ s)
    {f f' : ℂ → ℂ} {c : ℂ} {M : ℝ} {k : ℕ}
    (hc : c ∈ s) (hM : 0 ≤ M) (hfc : f c = 0)
    (hderiv : ∀ y ∈ s, HasDerivAt f (f' y) y)
    (hbound : ∀ y ∈ s, ‖f' y‖ ≤ M * ‖y - c‖ ^ k) :
    ∀ x ∈ s, ‖f x‖ ≤ M * ‖x - c‖ ^ (k + 1) := by
  intro x hx
  have hseg := hs.segment_subset hc hx
  have hb (y : ℂ) (hy : y ∈ segment ℝ c x) : ‖deriv f y‖ ≤ M * ‖x - c‖ ^ k := by
    rw [(hderiv y (hseg hy)).deriv]
    apply (hbound y (hseg hy)).trans
    gcongr
    exact norm_sub_le_of_mem_segment hy
  have hh := (convex_segment c x).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (hderiv y (hseg hy)).differentiableAt) hb
    (left_mem_segment ℝ c x) (right_mem_segment ℝ c x)
  simpa only [hfc, sub_zero, pow_succ, mul_assoc] using hh

set_option maxHeartbeats 1000000 in
theorem scalar_third_taylor_remainder {s : Set ℂ} (hs : Convex ℝ s)
    {f : ℂ → ℂ} {c : ℂ} {M : ℝ}
    (hf : AnalyticOnNhd ℂ f s) (hc : c ∈ s) (hM : 0 ≤ M)
    (hfour : ∀ y ∈ s, ‖deriv (deriv (deriv (deriv f))) y‖ ≤ M) :
    ∀ x ∈ s,
      ‖f x - f c - deriv f c * (x - c) -
        (deriv (deriv f) c / 2) * (x - c) ^ 2 -
        (deriv (deriv (deriv f)) c / 6) * (x - c) ^ 3‖ ≤ M * ‖x - c‖ ^ 4 := by
  let R₃ : ℂ → ℂ := fun x => deriv (deriv (deriv f)) x - deriv (deriv (deriv f)) c
  let R₂ : ℂ → ℂ := fun x => deriv (deriv f) x - deriv (deriv f) c -
    deriv (deriv (deriv f)) c * (x - c)
  let R₁ : ℂ → ℂ := fun x => deriv f x - deriv f c - deriv (deriv f) c * (x - c) -
    (deriv (deriv (deriv f)) c / 2) * (x - c) ^ 2
  let R₀ : ℂ → ℂ := fun x => f x - f c - deriv f c * (x - c) -
    (deriv (deriv f) c / 2) * (x - c) ^ 2 -
    (deriv (deriv (deriv f)) c / 6) * (x - c) ^ 3
  have hR₃ (x : ℂ) (hx : x ∈ s) : HasDerivAt R₃ (deriv (deriv (deriv (deriv f))) x) x :=
    (hf x hx).deriv.deriv.deriv.differentiableAt.hasDerivAt.sub_const _
  have hR₂ (x : ℂ) (hx : x ∈ s) : HasDerivAt R₂ (R₃ x) x := by
    have hl : HasDerivAt (fun y : ℂ => deriv (deriv (deriv f)) c * (y - c))
        (deriv (deriv (deriv f)) c) x := by
      simpa only [Function.comp_def, one_smul] using
        (hasDerivAt_const_mul (deriv (deriv (deriv f)) c)).scomp x
          ((hasDerivAt_id' x).sub_const c)
    exact ((hf x hx).deriv.deriv.differentiableAt.hasDerivAt.sub_const _).sub hl
  have hR₁ (x : ℂ) (hx : x ∈ s) : HasDerivAt R₁ (R₂ x) x := by
    have hl : HasDerivAt (fun y : ℂ => deriv (deriv f) c * (y - c)) (deriv (deriv f) c) x := by
      simpa only [Function.comp_def, one_smul] using
        (hasDerivAt_const_mul (deriv (deriv f) c)).scomp x ((hasDerivAt_id' x).sub_const c)
    have hq := (((hasDerivAt_id' x).sub_const c).pow 2).const_smul (deriv (deriv (deriv f)) c / 2)
    convert (((hf x hx).deriv.differentiableAt.hasDerivAt.sub_const _).sub hl).sub hq using 1
    dsimp [R₁, R₂]
    ring
  have hR₀ (x : ℂ) (hx : x ∈ s) : HasDerivAt R₀ (R₁ x) x := by
    have hl : HasDerivAt (fun y : ℂ => deriv f c * (y - c)) (deriv f c) x := by
      simpa only [Function.comp_def, one_smul] using
        (hasDerivAt_const_mul (deriv f c)).scomp x ((hasDerivAt_id' x).sub_const c)
    have hq := (((hasDerivAt_id' x).sub_const c).pow 2).const_smul (deriv (deriv f) c / 2)
    have ht := (((hasDerivAt_id' x).sub_const c).pow 3).const_smul (deriv (deriv (deriv f)) c / 6)
    convert ((((hf x hx).differentiableAt.hasDerivAt.sub_const _).sub hl).sub hq).sub ht using 1
    dsimp [R₀, R₁]
    ring
  have hb₃ : ∀ x ∈ s, ‖R₃ x‖ ≤ M * ‖x - c‖ ^ 1 :=
    scalar_power_bound_of_derivative (k := 0) hs hc hM (by simp [R₃]) hR₃
      (fun x hx => by simpa only [pow_zero, mul_one] using hfour x hx)
  have hb₂ : ∀ x ∈ s, ‖R₂ x‖ ≤ M * ‖x - c‖ ^ 2 :=
    scalar_power_bound_of_derivative (k := 1) hs hc hM (by simp [R₂]) hR₂ hb₃
  have hb₁ : ∀ x ∈ s, ‖R₁ x‖ ≤ M * ‖x - c‖ ^ 3 :=
    scalar_power_bound_of_derivative (k := 2) hs hc hM (by simp [R₁]) hR₁ hb₂
  exact scalar_power_bound_of_derivative (k := 3) hs hc hM (by simp) hR₀ hb₁

end
end LinIsing.UISDC.Negative
