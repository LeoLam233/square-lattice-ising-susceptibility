import IsingCommon.UISDCLocalScalarTaylor

/-! Analytic scalar log and phase derivative estimates for the original physical residue. The sum-of-linear-terms cancellation is supplied in the next module. See negative-density-local-reuse.tsv. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex
open scoped Topology BigOperators

theorem analytic_scalar_lipschitz_ball {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ AnalyticOnNhd ℂ f (Metric.ball x r) ∧
      ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
        ‖f z - f y‖ ≤ K * ‖z - y‖ := by
  let K : ℝ := ‖deriv f x‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hb : ∀ᶠ y in 𝓝 x, ‖deriv f y‖ < K :=
    hf.deriv.continuousAt.norm.eventually (Iio_mem_nhds (by dsimp [K]; linarith))
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp (hf.eventually_analyticAt.and hb)
  have ha (y : ℂ) (hy : y ∈ Metric.ball x r) : AnalyticAt ℂ f y :=
    (hh (Metric.mem_ball.mp hy)).1
  refine ⟨r, K, hr, hK, ha, ?_⟩
  intro y hy z hz
  exact (convex_ball x r).norm_image_sub_le_of_norm_deriv_le
    (fun a ha' => (ha a ha').differentiableAt)
    (fun a ha' => (hh (Metric.mem_ball.mp ha')).2.le) hy hz

theorem exists_normalized_local_log {f : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hf0 : f x ≠ 0) :
    ∃ L : ℂ → ℂ, ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ L x = 0 ∧
      AnalyticOnNhd ℂ L (Metric.ball x r) ∧
      (∀ y ∈ Metric.ball x r, f y ≠ 0 ∧ Complex.exp (L y) = f y / f x) ∧
      ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
        ‖L z - L y‖ ≤ K * ‖z - y‖ := by
  let L : ℂ → ℂ := fun y => Complex.log (f y / f x)
  have hx : f x / f x ∈ Complex.slitPlane := by simp only [div_self hf0]; exact Complex.one_mem_slitPlane
  have hLa : AnalyticAt ℂ L x := hf.div_const.clog hx
  have hL0 : L x = 0 := by simp only [L, div_self hf0, Complex.log_one]
  obtain ⟨r, K, hr, hK, hL, hLip⟩ := analytic_scalar_lipschitz_ball hLa
  have hne : ∀ᶠ y in 𝓝 x, f y ≠ 0 := hf.continuousAt.eventually_ne hf0
  obtain ⟨s, hs, hsn⟩ := Metric.eventually_nhds_iff.mp hne
  let R : ℝ := min r s
  have hR : 0 < R := lt_min hr hs
  have hRr : Metric.ball x R ⊆ Metric.ball x r := Metric.ball_subset_ball (min_le_left _ _)
  have hRs : Metric.ball x R ⊆ Metric.ball x s := Metric.ball_subset_ball (min_le_right _ _)
  refine ⟨L, R, K, hR, hK, hL0, hL.mono hRr, ?_, ?_⟩
  · intro y hy
    have hfy := hsn (Metric.mem_ball.mp (hRs hy))
    exact ⟨hfy, Complex.exp_log (div_ne_zero hfy hf0)⟩
  · intro y hy z hz
    exact hLip y (hRr hy) z (hRr hz)

theorem analytic_scalar_quadratic_of_deriv_zero {f : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hdf : deriv f x = 0) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ AnalyticOnNhd ℂ f (Metric.ball x r) ∧
      ∀ z ∈ Metric.ball x r, ‖f z - f x‖ ≤ K * ‖z - x‖ ^ 2 := by
  obtain ⟨r, K, hr, hK, _, hLip⟩ := analytic_scalar_lipschitz_ball hf.deriv
  obtain ⟨s, hs, hsa⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  let R : ℝ := min r s
  have hR : 0 < R := lt_min hr hs
  have hRr : Metric.ball x R ⊆ Metric.ball x r := Metric.ball_subset_ball (min_le_left _ _)
  have hRs : Metric.ball x R ⊆ Metric.ball x s := Metric.ball_subset_ball (min_le_right _ _)
  have hfa : AnalyticOnNhd ℂ f (Metric.ball x R) := fun y hy => hsa (Metric.mem_ball.mp (hRs hy))
  refine ⟨R, K, hR, hK, hfa, ?_⟩
  intro z hz
  have hx : x ∈ Metric.ball x R := Metric.mem_ball_self hR
  have hseg : segment ℝ x z ⊆ Metric.ball x R := (convex_ball x R).segment_subset hx hz
  have hb (y : ℂ) (hy : y ∈ segment ℝ x z) : ‖deriv f y‖ ≤ K * ‖z - x‖ := by
    have hh := hLip x (hRr hx) y (hRr (hseg hy))
    rw [hdf, sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hy) hK.le)
  have he := (convex_segment x z).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (hfa y (hseg hy)).differentiableAt) hb
    (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
  simpa only [pow_two, mul_assoc] using he

theorem deriv_zero_of_even {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0)
    (heven : ∀ z : ℂ, f (-z) = f z) : deriv f 0 = 0 := by
  have hneg : HasDerivAt (fun z : ℂ => f (-z)) (-deriv f 0) 0 := by
    have hf' : HasDerivAt f (deriv f 0) (-(0 : ℂ)) := by simpa using hf.hasDerivAt
    simpa only [Function.comp_def, neg_one_smul] using
      hf'.scomp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
  have hsame : HasDerivAt (fun z : ℂ => f (-z)) (deriv f 0) 0 := by
    simpa only [heven] using hf.hasDerivAt
  have hh := hneg.unique hsame
  linear_combination -hh / 2

theorem even_phase_angular_derivative_zero {g : ℂ × ℂ → ℂ} {t : ℂ}
    (hg : DifferentiableAt ℂ g (t, 0))
    (heven : ∀ a d : ℂ, g (a, -d) = g (a, d)) :
    fderiv ℂ g (t, 0) (0, 1) = 0 := by
  have hd : HasDerivAt (fun d : ℂ => g (t, d))
      (fderiv ℂ g (t, 0) (0, 1)) 0 :=
    hg.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℂ) t).prodMk (hasDerivAt_id (0 : ℂ)))
  rw [← hd.deriv]
  exact deriv_zero_of_even hd.differentiableAt (heven t)

theorem exists_uniform_even_phase_variation {g : ℂ × ℂ → ℂ}
    (hg : AnalyticAt ℂ g (0, 0))
    (hc : fderiv ℂ g (0, 0) (1, 0) ≠ 0)
    (heven : ∀ t d : ℂ, g (t, -d) = g (t, d)) :
    ∃ r K : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < K ∧
      AnalyticOnNhd ℂ g (Metric.ball (0, 0) r) ∧
      ∀ τ d t v : ℂ, (τ, d) ∈ Metric.ball (0, 0) r →
        (t, d + v) ∈ Metric.ball (0, 0) r → ‖t - τ‖ ≤ 1 →
        ‖g (t, d + v) - g (τ, d)‖ ≤
          K * (‖t - τ‖ + ‖d‖ * ‖v‖ + ‖v‖ ^ 2) := by
  obtain ⟨s, M, hs, hM, ha, hLip, hQuad⟩ := analytic_phase_uniform_estimates hg hc
  let r : ℝ := min s 1
  let K : ℝ := ‖fderiv ℂ g (0, 0)‖ + 2 * M + 1
  have hr : 0 < r := lt_min hs zero_lt_one
  have hrs : Metric.ball (0 : ℂ × ℂ) r ⊆ Metric.ball 0 s :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hr1 : r ≤ 1 := min_le_right _ _
  have hK : 0 < K := by dsimp [K]; positivity
  have ha' : AnalyticOnNhd ℂ g (Metric.ball (0, 0) r) := fun p hp => (ha p (hrs hp)).1
  refine ⟨r, K, hr, hr1, hK, ha', ?_⟩
  intro τ d t v hp hq hu
  have hp0 : (τ, (0 : ℂ)) ∈ Metric.ball (0, 0) r := by
    simpa only [Metric.mem_ball, dist_eq_norm, Prod.mk_sub_mk, sub_zero,
      Prod.norm_def, norm_zero, max_eq_left (norm_nonneg τ)] using
      lt_of_le_of_lt (le_max_left ‖τ‖ ‖d‖)
        (by simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def] using hp : max ‖τ‖ ‖d‖ < r)
  have hzero := even_phase_angular_derivative_zero (ha' (τ, 0) hp0).differentiableAt heven
  have he : ‖fderiv ℂ g (τ, d) (0, 1)‖ ≤ M * ‖d‖ := by
    have hb := (ContinuousLinearMap.le_opNorm
      (fderiv ℂ g (τ, d) - fderiv ℂ g (τ, 0)) ((0, 1) : ℂ × ℂ))
    simp only [sub_apply, hzero, sub_zero, Prod.norm_def,
      norm_zero, norm_one, zero_le_one, max_eq_right, mul_one] at hb
    exact hb.trans (by simpa [Prod.norm_def] using hLip (τ, 0) (hrs hp0) (τ, d) (hrs hp))
  have hfd : ‖fderiv ℂ g (τ, d)‖ ≤ ‖fderiv ℂ g (0, 0)‖ + M := by
    have hb := norm_le_norm_add_norm_sub (fderiv ℂ g (0, 0)) (fderiv ℂ g (τ, d))
    rw [norm_sub_rev (fderiv ℂ g (0, 0)) (fderiv ℂ g (τ, d))] at hb
    have hl := hLip (0, 0) (Metric.mem_ball_self hs) (τ, d) (hrs hp)
    have hpn : ‖(τ, d) - (0, 0)‖ ≤ 1 :=
      by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hp).le.trans hr1
    have hm := mul_le_mul_of_nonneg_left hpn hM.le
    linarith
  have hc' : ‖fderiv ℂ g (τ, d) (1, 0)‖ ≤ ‖fderiv ℂ g (0, 0)‖ + M := by
    have hh : ‖fderiv ℂ g (τ, d) (1, 0)‖ ≤ ‖fderiv ℂ g (τ, d)‖ := by
      simpa [Prod.norm_def] using (fderiv ℂ g (τ, d)).le_opNorm ((1, 0) : ℂ × ℂ)
    exact hh.trans hfd
  have hd : (t, d + v) - (τ, d) = (t - τ) • ((1, 0) : ℂ × ℂ) + v • ((0, 1) : ℂ × ℂ) := by
    ext <;> simp
  have hlin : ‖fderiv ℂ g (τ, d) ((t, d + v) - (τ, d))‖ ≤
      (‖fderiv ℂ g (0, 0)‖ + M) * ‖t - τ‖ + M * ‖d‖ * ‖v‖ := by
    rw [hd, map_add, map_smul, map_smul]
    exact (norm_add_le _ _).trans (by
      simp only [norm_smul]
      nlinarith [mul_le_mul_of_nonneg_left hc' (norm_nonneg (t - τ)),
        mul_le_mul_of_nonneg_left he (norm_nonneg v)])
  have hnorm : ‖(t, d + v) - (τ, d)‖ ^ 2 ≤ ‖t - τ‖ ^ 2 + ‖v‖ ^ 2 := by
    simp only [Prod.mk_sub_mk, add_sub_cancel_left, Prod.norm_def]
    rcases le_total ‖t - τ‖ ‖v‖ with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg ‖t - τ‖]
    · rw [max_eq_left h]; nlinarith [sq_nonneg ‖v‖]
  have hq' := hQuad (τ, d) (hrs hp) (t, d + v) (hrs hq)
  have hrem : ‖g (t, d + v) - g (τ, d) -
      fderiv ℂ g (τ, d) ((t, d + v) - (τ, d))‖ ≤ M * (‖t - τ‖ + ‖v‖ ^ 2) := by
    have hu2 : ‖t - τ‖ ^ 2 ≤ ‖t - τ‖ := by nlinarith [norm_nonneg (t - τ)]
    exact hq'.trans (mul_le_mul_of_nonneg_left (hnorm.trans (by linarith)) hM.le)
  have hsplit := norm_le_norm_add_norm_sub
    (fderiv ℂ g (τ, d) ((t, d + v) - (τ, d))) (g (t, d + v) - g (τ, d))
  rw [norm_sub_rev (fderiv ℂ g (τ, d) ((t, d + v) - (τ, d)))
    (g (t, d + v) - g (τ, d))] at hsplit
  have hK1 : ‖fderiv ℂ g (0, 0)‖ + 2 * M ≤ K := by dsimp [K]; linarith
  have hK2 : M ≤ K := by dsimp [K]; linarith [norm_nonneg (fderiv ℂ g (0, 0))]
  calc
    ‖g (t, d + v) - g (τ, d)‖ ≤
        (‖fderiv ℂ g (0, 0)‖ + 2 * M) * ‖t - τ‖ + M * (‖d‖ * ‖v‖) + M * ‖v‖ ^ 2 := by
      linarith
    _ ≤ K * ‖t - τ‖ + K * (‖d‖ * ‖v‖) + K * ‖v‖ ^ 2 := by gcongr
    _ = K * (‖t - τ‖ + ‖d‖ * ‖v‖ + ‖v‖ ^ 2) := by ring

theorem exists_averaged_zero_sum_shift_bound {H : ℂ × ℂ → ℂ}
    (hH : AnalyticAt ℂ H (0, 0)) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧
      ∀ n : ℕ, 0 < n → ∀ τ d t : ℂ, ∀ v : Fin n → ℂ,
        (∑ i, v i) = 0 → (τ, d) ∈ Metric.ball (0, 0) r →
        (t, d) ∈ Metric.ball (0, 0) r →
        (∀ i, (t, d + v i) ∈ Metric.ball (0, 0) r) →
        ‖(∑ i, H (t, d + v i)) / (n : ℂ) - H (τ, d)‖ ≤
          M * (‖t - τ‖ + displacementSquare n v / (n : ℝ)) := by
  obtain ⟨r, M, hr, hM, ha, hfd, hquad⟩ := analytic_joint_uniform_estimates hH
  refine ⟨r, M, hr, hM, ?_⟩
  intro n hn τ d t v hsum hp hq hv
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have htime : ‖H (t, d) - H (τ, d)‖ ≤ M * ‖t - τ‖ := by
    simpa [Prod.norm_def] using
      (convex_ball (0 : ℂ × ℂ) r).norm_image_sub_le_of_norm_fderiv_le
        (fun p hp' => (ha p hp').differentiableAt) hfd hp hq
  have hspace := centeredPhaseAverage_quadratic_bound n H (H (t, d)) d t v M rfl hsum
    (fun i => hquad (t, d) hq (t, d + v i) (hv i))
  have he : centeredPhaseAverage n H (H (t, d)) d v t =
      (∑ i, H (t, d + v i)) / (n : ℂ) - H (t, d) := by
    unfold centeredPhaseAverage
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [he] at hspace
  calc
    _ = ‖((∑ i, H (t, d + v i)) / (n : ℂ) - H (t, d)) + (H (t, d) - H (τ, d))‖ := by congr 1; ring
    _ ≤ ‖(∑ i, H (t, d + v i)) / (n : ℂ) - H (t, d)‖ + ‖H (t, d) - H (τ, d)‖ := norm_add_le _ _
    _ ≤ M * displacementSquare n v / (n : ℝ) + M * ‖t - τ‖ := add_le_add hspace htime
    _ = M * (‖t - τ‖ + displacementSquare n v / (n : ℝ)) := by ring

theorem phaseTemperatureDerivative_analyticAt {g : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hg : AnalyticAt ℂ g p) : AnalyticAt ℂ (phaseTemperatureDerivative g) p :=
  ((ContinuousLinearMap.apply ℂ ℂ ((1, 0) : ℂ × ℂ)).analyticAt _).comp hg.fderiv

def phaseTemperatureSum (n : ℕ) (g : ℂ × ℂ → ℂ) (d t : ℂ)
    (v : Fin n → ℂ) : ℂ :=
  ∑ i, fderiv ℂ g (t, d + v i) (1, 0)

theorem phaseTemperatureSum_hasDerivAt (n : ℕ) (g : ℂ × ℂ → ℂ) (d t : ℂ)
    (v : Fin n → ℂ) (hg : ∀ i, DifferentiableAt ℂ g (t, d + v i)) :
    HasDerivAt (fun t => ∑ i, g (t, d + v i)) (phaseTemperatureSum n g d t v) t := by
  apply HasDerivAt.fun_sum
  intro i _
  exact (hg i).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (d + v i)))

theorem exists_phase_derivative_ratio_bound {g : ℂ × ℂ → ℂ}
    (hg : AnalyticAt ℂ g (0, 0)) (hc : phaseTemperatureDerivative g (0, 0) ≠ 0) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
      ∀ n : ℕ, 0 < n → ∀ τ d t : ℂ, ∀ v : Fin n → ℂ,
        (∑ i, v i) = 0 → (τ, d) ∈ Metric.ball (0, 0) r →
        (t, d) ∈ Metric.ball (0, 0) r →
        (∀ i, (t, d + v i) ∈ Metric.ball (0, 0) r) →
        phaseTemperatureDerivative g (τ, d) ≠ 0 ∧
        ‖phaseTemperatureSum n g d t v /
          ((n : ℂ) * phaseTemperatureDerivative g (τ, d)) - 1‖ ≤
            K * (‖t - τ‖ + displacementSquare n v / (n : ℝ)) := by
  let H := phaseTemperatureDerivative g
  have hH : AnalyticAt ℂ H (0, 0) := phaseTemperatureDerivative_analyticAt hg
  obtain ⟨r, M, hr, hM, hb⟩ := exists_averaged_zero_sum_shift_bound hH
  have hcpos : 0 < ‖H (0, 0)‖ := norm_pos_iff.mpr hc
  have hclose : ∀ᶠ p in 𝓝 (0, 0), ‖H p - H (0, 0)‖ < ‖H (0, 0)‖ / 2 :=
    (hH.continuousAt.sub_const _).norm.eventually
      (Iio_mem_nhds (by simpa only [sub_self, norm_zero] using half_pos hcpos))
  obtain ⟨s, hs, hsn⟩ := Metric.eventually_nhds_iff.mp hclose
  let R : ℝ := min r s
  let K : ℝ := M / (‖H (0, 0)‖ / 2)
  have hR : 0 < R := lt_min hr hs
  have hRr : Metric.ball (0 : ℂ × ℂ) R ⊆ Metric.ball 0 r := Metric.ball_subset_ball (min_le_left _ _)
  have hRs : Metric.ball (0 : ℂ × ℂ) R ⊆ Metric.ball 0 s := Metric.ball_subset_ball (min_le_right _ _)
  have hK : 0 < K := div_pos hM (half_pos hcpos)
  refine ⟨R, K, hR, hK, ?_⟩
  intro n hn τ d t v hsum hp hq hv
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcen : ‖H (0, 0)‖ / 2 ≤ ‖H (τ, d)‖ := by
    have hh := hsn (Metric.mem_ball.mp (hRs hp))
    have hn' := norm_sub_norm_le (H (0, 0)) (H (τ, d))
    rw [norm_sub_rev] at hn'
    linarith
  have hcn : H (τ, d) ≠ 0 := norm_pos_iff.mp ((half_pos hcpos).trans_le hcen)
  refine ⟨hcn, ?_⟩
  have he : phaseTemperatureSum n g d t v / ((n : ℂ) * H (τ, d)) - 1 =
      ((∑ i, H (t, d + v i)) / (n : ℂ) - H (τ, d)) / H (τ, d) := by
    unfold phaseTemperatureSum
    change (∑ i, H (t, d + v i)) / ((n : ℂ) * H (τ, d)) - 1 = _
    field_simp
  rw [he, norm_div]
  have havg := hb n hn τ d t v hsum (hRr hp) (hRr hq) (fun i => hRr (hv i))
  have hnon : 0 ≤ ‖t - τ‖ + displacementSquare n v / (n : ℝ) :=
    add_nonneg (norm_nonneg _) (div_nonneg (displacementSquare_nonneg n v) (Nat.cast_nonneg n))
  calc
    _ ≤ (M * (‖t - τ‖ + displacementSquare n v / (n : ℝ))) / ‖H (τ, d)‖ :=
      div_le_div_of_nonneg_right havg (norm_nonneg _)
    _ ≤ (M * (‖t - τ‖ + displacementSquare n v / (n : ℝ))) / (‖H (0, 0)‖ / 2) := by
      gcongr
    _ = K * (‖t - τ‖ + displacementSquare n v / (n : ℝ)) := by dsimp [K]; ring

end
end LinIsing.UISDC.Negative
