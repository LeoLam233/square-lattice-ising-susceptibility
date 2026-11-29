import IsingCommon.UISDCLocalQuantitativeRouche

/-! Uniform scalar phase variation and the cancellation of all linear shape terms. Original 2344–2352. The selected elementary calculus and sum lemmas are listed with provenance in negative-phase-scalar-reuse.tsv. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter
open scoped Topology BigOperators

theorem analytic_phase_uniform_estimates {g : ℂ × ℂ → ℂ}
    (hg : AnalyticAt ℂ g (0, 0))
    (hc : fderiv ℂ g (0, 0) (1, 0) ≠ 0) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧
      (∀ p ∈ Metric.ball (0, 0) r, AnalyticAt ℂ g p ∧
        ‖fderiv ℂ g p (1, 0) - fderiv ℂ g (0, 0) (1, 0)‖ ≤
          ‖fderiv ℂ g (0, 0) (1, 0)‖ / 2) ∧
      (∀ p ∈ Metric.ball (0, 0) r, ∀ q ∈ Metric.ball (0, 0) r,
        ‖fderiv ℂ g q - fderiv ℂ g p‖ ≤ M * ‖q - p‖) ∧
      ∀ p ∈ Metric.ball (0, 0) r, ∀ q ∈ Metric.ball (0, 0) r,
        ‖g q - g p - fderiv ℂ g p (q - p)‖ ≤ M * ‖q - p‖ ^ 2 := by
  let c : ℂ := fderiv ℂ g (0, 0) (1, 0)
  let M : ℝ := ‖fderiv ℂ (fderiv ℂ g) (0, 0)‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hbM : ∀ᶠ p in 𝓝 (0, 0), ‖fderiv ℂ (fderiv ℂ g) p‖ < M :=
    hg.fderiv.fderiv.continuousAt.norm.eventually
      (Iio_mem_nhds (by dsimp [M]; linarith))
  have htemp : ContinuousAt (fun p => fderiv ℂ g p (1, 0) - c) (0, 0) :=
    (hg.fderiv.continuousAt.clm_apply continuousAt_const).sub_const c
  have hbT : ∀ᶠ p in 𝓝 (0, 0), ‖fderiv ℂ g p (1, 0) - c‖ < ‖c‖ / 2 :=
    htemp.norm.eventually (Iio_mem_nhds (by
      simp only [c, sub_self, norm_zero]
      exact half_pos (norm_pos_iff.mpr hc)))
  obtain ⟨r, hr, hall⟩ := Metric.eventually_nhds_iff.mp
    (hg.eventually_analyticAt.and (hbM.and hbT))
  have hh (p : ℂ × ℂ) (hp : p ∈ Metric.ball (0, 0) r) :
      AnalyticAt ℂ g p ∧ ‖fderiv ℂ (fderiv ℂ g) p‖ ≤ M ∧
        ‖fderiv ℂ g p (1, 0) - c‖ ≤ ‖c‖ / 2 := by
    obtain ⟨ha, hm, ht⟩ := hall (Metric.mem_ball.mp hp)
    exact ⟨ha, hm.le, ht.le⟩
  have hL (p : ℂ × ℂ) (hp : p ∈ Metric.ball (0, 0) r)
      (q : ℂ × ℂ) (hq : q ∈ Metric.ball (0, 0) r) :
      ‖fderiv ℂ g q - fderiv ℂ g p‖ ≤ M * ‖q - p‖ :=
    (convex_ball (0 : ℂ × ℂ) r).norm_image_sub_le_of_norm_fderiv_le
      (fun a ha => (hh a ha).1.fderiv.differentiableAt)
      (fun a ha => (hh a ha).2.1) hp hq
  refine ⟨r, M, hr, hM, (fun p hp => ⟨(hh p hp).1, (hh p hp).2.2⟩), hL, ?_⟩
  intro p hp q hq
  have hs : segment ℝ p q ⊆ Metric.ball (0, 0) r :=
    (convex_ball (0 : ℂ × ℂ) r).segment_subset hp hq
  have hb : ∀ a ∈ segment ℝ p q,
      ‖fderiv ℂ g a - fderiv ℂ g p‖ ≤ M * ‖q - p‖ := by
    intro a ha
    exact (hL p hp a (hs ha)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment ha) hM.le)
  have he := (convex_segment p q).norm_image_sub_le_of_norm_fderiv_le'
    (fun a ha => (hh a (hs ha)).1.differentiableAt) hb
    (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  simpa only [pow_two, mul_assoc] using he

def centeredPhaseAverage (n : ℕ) (g : ℂ × ℂ → ℂ) (γ d : ℂ)
    (v : Fin n → ℂ) (t : ℂ) : ℂ :=
  (∑ i, (g (t, d + v i) - γ)) / (n : ℂ)

def displacementSquare (n : ℕ) (v : Fin n → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

theorem displacementSquare_nonneg (n : ℕ) (v : Fin n → ℂ) :
    0 ≤ displacementSquare n v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem centeredPhaseAverage_hasDerivAt (n : ℕ) (g : ℂ × ℂ → ℂ) (γ d : ℂ)
    (v : Fin n → ℂ) (t : ℂ)
    (hg : ∀ i, DifferentiableAt ℂ g (t, d + v i)) :
    HasDerivAt (centeredPhaseAverage n g γ d v)
      ((∑ i, fderiv ℂ g (t, d + v i) (1, 0)) / (n : ℂ)) t := by
  have h (i : Fin n) : HasDerivAt (fun t => g (t, d + v i) - γ)
      (fderiv ℂ g (t, d + v i) (1, 0)) t :=
    ((hg i).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (d + v i)))).sub_const γ
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)).div_const (n : ℂ)

theorem centeredPhaseAverage_deriv_close (n : ℕ) (g : ℂ × ℂ → ℂ) (γ d c : ℂ)
    (v : Fin n → ℂ) (t : ℂ) (hn : 0 < n)
    (hg : ∀ i, DifferentiableAt ℂ g (t, d + v i))
    (hb : ∀ i, ‖fderiv ℂ g (t, d + v i) (1, 0) - c‖ ≤ ‖c‖ / 2) :
    ‖deriv (centeredPhaseAverage n g γ d v) t - c‖ ≤ ‖c‖ / 2 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [(centeredPhaseAverage_hasDerivAt n g γ d v t hg).deriv]
  have he : (∑ i, fderiv ℂ g (t, d + v i) (1, 0)) / (n : ℂ) - c =
      (∑ i, (fderiv ℂ g (t, d + v i) (1, 0) - c)) / (n : ℂ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  rw [he, norm_div, norm_natCast]
  apply (div_le_iff₀ hnR).mpr
  have hb' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  have hs := (norm_sum_le Finset.univ
    (fun i => fderiv ℂ g (t, d + v i) (1, 0) - c)).trans hb'
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm] using hs

theorem centeredPhaseAverage_quadratic_bound (n : ℕ) (g : ℂ × ℂ → ℂ)
    (γ d τ : ℂ) (v : Fin n → ℂ) (M : ℝ)
    (hcenter : g (τ, d) = γ) (hsum : (∑ i, v i) = 0)
    (hbound : ∀ i,
      ‖g (τ, d + v i) - g (τ, d) - fderiv ℂ g (τ, d) ((τ, d + v i) - (τ, d))‖ ≤
        M * ‖(τ, d + v i) - (τ, d)‖ ^ 2) :
    ‖centeredPhaseAverage n g γ d v τ‖ ≤ M * displacementSquare n v / (n : ℝ) := by
  have hlin : (∑ i, fderiv ℂ g (τ, d) ((τ, d + v i) - (τ, d))) = 0 := by
    rw [← map_sum]
    have hv : (∑ i : Fin n, ((τ, d + v i) - (τ, d))) = (0 : ℂ × ℂ) := by
      simp only [Prod.mk_sub_mk, sub_self, add_sub_cancel_left]
      rw [← prod_mk_sum]
      simp only [Finset.sum_const_zero, hsum, Prod.mk_zero_zero]
    rw [hv, map_zero]
  have he : (∑ i, (g (τ, d + v i) - γ)) =
      ∑ i, (g (τ, d + v i) - g (τ, d) -
        fderiv ℂ g (τ, d) ((τ, d + v i) - (τ, d))) := by
    conv_rhs => rw [Finset.sum_sub_distrib, hlin, sub_zero, hcenter]
  have hpair (i : Fin n) : ‖(τ, d + v i) - (τ, d)‖ = ‖v i‖ := by
    simp [Prod.norm_def]
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hbound i)
  have hs := (norm_sum_le Finset.univ
    (fun i => g (τ, d + v i) - g (τ, d) -
      fderiv ℂ g (τ, d) ((τ, d + v i) - (τ, d)))).trans hb
  simp only [hpair, ← Finset.mul_sum] at hs
  unfold centeredPhaseAverage
  rw [he, norm_div, norm_natCast]
  exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg n)

end
end LinIsing.UISDC.Negative
