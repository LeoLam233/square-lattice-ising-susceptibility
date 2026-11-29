import IsingCommon.UISDCLocalScalarTaylor
import IsingCommon.UISDCLocalA4AngularPreparation

/-! Original 2359–2373. Localized scalar, temperature and angular Taylor bounds on the physical two-variable phase. See negative-sharp-taylor-reuse.tsv. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter
open scoped Topology BigOperators

def angularJet (n : ℕ) (g : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  iteratedDeriv n (fun d : ℂ => g (p.1, d)) p.2

theorem angularJet_analyticAt {g : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hg : AnalyticAt ℂ g p) (n : ℕ) : AnalyticAt ℂ (angularJet n g) p := by
  have hswap : AnalyticAt ℂ (fun q : ℂ × ℂ => g (q.2, q.1)) (p.2, p.1) :=
    hg.comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
  have hj := IsingBulk.AnisoF002.RegularTail.C03.parameterIteratedDeriv_analyticAt hswap n
  exact hj.comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl

theorem angularJet_three_zero {g : ℂ × ℂ → ℂ}
    (heven : ∀ t d : ℂ, g (t, -d) = g (t, d)) (t : ℂ) :
    angularJet 3 g (t, 0) = 0 := by
  have he : (fun d : ℂ => g (t, -d)) = (fun d : ℂ => g (t, d)) := funext (heven t)
  have hh := iteratedDeriv_comp_neg 3 (fun d : ℂ => g (t, d)) (0 : ℂ)
  rw [he] at hh
  simp only [neg_zero, show (-1 : ℂ) ^ 3 = -1 by norm_num, neg_one_smul] at hh
  unfold angularJet
  linear_combination hh / 2

theorem exists_uniform_even_angular_jet_bounds {g : ℂ × ℂ → ℂ}
    (hg : AnalyticAt ℂ g (0, 0))
    (heven : ∀ t d : ℂ, g (t, -d) = g (t, d)) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ AnalyticOnNhd ℂ g (Metric.ball (0, 0) r) ∧
      (∀ p ∈ Metric.ball (0, 0) r, ‖angularJet 4 g p‖ ≤ M) ∧
      (∀ τ d t : ℂ, (τ, d) ∈ Metric.ball (0, 0) r → (t, d) ∈ Metric.ball (0, 0) r →
        ‖angularJet 2 g (t, d) - angularJet 2 g (τ, d)‖ ≤ M * ‖t - τ‖) ∧
      ∀ t d : ℂ, (t, d) ∈ Metric.ball (0, 0) r → ‖angularJet 3 g (t, d)‖ ≤ M * ‖d‖ := by
  obtain ⟨r₂, M₂, hr₂, hM₂, ha₂, hb₂, _⟩ := analytic_joint_uniform_estimates (angularJet_analyticAt hg 2)
  obtain ⟨r₃, M₃, hr₃, hM₃, ha₃, hb₃, _⟩ := analytic_joint_uniform_estimates (angularJet_analyticAt hg 3)
  let M₄ : ℝ := ‖angularJet 4 g (0, 0)‖ + 1
  have hM₄ : 0 < M₄ := by dsimp [M₄]; positivity
  have hb₄ : ∀ᶠ p in 𝓝 (0, 0), ‖angularJet 4 g p‖ < M₄ :=
    (angularJet_analyticAt hg 4).continuousAt.norm.eventually
      (Iio_mem_nhds (by dsimp [M₄]; linarith))
  obtain ⟨r₄, hr₄, hh₄⟩ := Metric.eventually_nhds_iff.mp (hg.eventually_analyticAt.and hb₄)
  let r : ℝ := min r₂ (min r₃ r₄)
  let M : ℝ := M₂ + M₃ + M₄
  have hr : 0 < r := lt_min hr₂ (lt_min hr₃ hr₄)
  have hM : 0 < M := by dsimp [M]; positivity
  have h₂ : r ≤ r₂ := min_le_left _ _
  have h₃ : r ≤ r₃ := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : r ≤ r₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hM₂' : M₂ ≤ M := by dsimp [M]; linarith
  have hM₃' : M₃ ≤ M := by dsimp [M]; linarith
  have hM₄' : M₄ ≤ M := by dsimp [M]; linarith
  refine ⟨r, M, hr, hM,
    (fun p hp => (hh₄ (Metric.mem_ball.mp (Metric.ball_subset_ball h₄ hp))).1),
    (fun p hp => (hh₄ (Metric.mem_ball.mp (Metric.ball_subset_ball h₄ hp))).2.le.trans hM₄'), ?_, ?_⟩
  · intro τ d t hp hq
    have hh := (convex_ball (0 : ℂ × ℂ) r₂).norm_image_sub_le_of_norm_fderiv_le
      (fun p hp' => (ha₂ p hp').differentiableAt) hb₂
      (Metric.ball_subset_ball h₂ hp) (Metric.ball_subset_ball h₂ hq)
    have ht : ‖angularJet 2 g (t, d) - angularJet 2 g (τ, d)‖ ≤ M₂ * ‖t - τ‖ := by
      simpa [Prod.norm_def] using hh
    exact ht.trans (mul_le_mul_of_nonneg_right hM₂' (norm_nonneg _))
  · intro t d hp
    have hp0 : (t, (0 : ℂ)) ∈ Metric.ball (0, 0) r := by
      have ht : ‖t‖ < r := (le_max_left ‖t‖ ‖d‖).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def] using hp)
      simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def] using ht
    have hh := (convex_ball (0 : ℂ × ℂ) r₃).norm_image_sub_le_of_norm_fderiv_le
      (fun p hp' => (ha₃ p hp').differentiableAt) hb₃
      (Metric.ball_subset_ball h₃ hp0) (Metric.ball_subset_ball h₃ hp)
    have ht : ‖angularJet 3 g (t, d)‖ ≤ M₃ * ‖d‖ := by
      simpa [angularJet_three_zero heven t, Prod.norm_def] using hh
    exact ht.trans (mul_le_mul_of_nonneg_right hM₃' (norm_nonneg _))

theorem angular_quadratic_remainder {g : ℂ × ℂ → ℂ} {r M : ℝ}
    (hM : 0 ≤ M) (ha : AnalyticOnNhd ℂ g (Metric.ball (0, 0) r))
    (hfour : ∀ p ∈ Metric.ball (0, 0) r, ‖angularJet 4 g p‖ ≤ M)
    (hthree : ∀ t d : ℂ, (t, d) ∈ Metric.ball (0, 0) r →
      ‖angularJet 3 g (t, d)‖ ≤ M * ‖d‖)
    {t d v : ℂ} (hp : (t, d) ∈ Metric.ball (0, 0) r)
    (hq : (t, d + v) ∈ Metric.ball (0, 0) r) :
    ‖g (t, d + v) - g (t, d) - angularJet 1 g (t, d) * v -
      (angularJet 2 g (t, d) / 2) * v ^ 2‖ ≤
        M * (‖d‖ * ‖v‖ ^ 3 + ‖v‖ ^ 4) := by
  have htd : ‖t‖ < r ∧ ‖d‖ < r := by
    simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def] using hp
  have hdv : ‖d + v‖ < r := (le_max_right ‖t‖ ‖d + v‖).trans_lt
    (by simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def] using hq)
  have hpair (δ : ℂ) (hδ : δ ∈ Metric.ball 0 r) :
      (t, δ) ∈ Metric.ball (0, 0) r := by
    simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def] using
      And.intro htd.1 (show ‖δ‖ < r by simpa [Metric.mem_ball, dist_eq_norm] using hδ)
  have hslice : AnalyticOnNhd ℂ (fun δ : ℂ => g (t, δ)) (Metric.ball 0 r) := by
    intro δ hδ
    exact (ha (t, δ) (hpair δ hδ)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hf (δ : ℂ) (hδ : δ ∈ Metric.ball 0 r) :
      ‖deriv (deriv (deriv (deriv (fun δ : ℂ => g (t, δ))))) δ‖ ≤ M := by
    simpa only [angularJet, iteratedDeriv_succ, iteratedDeriv_zero] using
      hfour (t, δ) (hpair δ hδ)
  have hh := scalar_third_taylor_remainder (convex_ball (0 : ℂ) r) hslice
    (show d ∈ Metric.ball 0 r by simpa [Metric.mem_ball, dist_eq_norm] using htd.2)
    hM hf (d + v) (by simpa [Metric.mem_ball, dist_eq_norm] using hdv)
  have hr : ‖g (t, d + v) - g (t, d) - angularJet 1 g (t, d) * v -
      (angularJet 2 g (t, d) / 2) * v ^ 2 -
      (angularJet 3 g (t, d) / 6) * v ^ 3‖ ≤ M * ‖v‖ ^ 4 := by
    simpa only [angularJet, iteratedDeriv_succ, iteratedDeriv_zero, add_sub_cancel_left] using hh
  have hc : ‖angularJet 3 g (t, d) / 6‖ ≤ M * ‖d‖ := by
    rw [norm_div, show ‖(6 : ℂ)‖ = (6 : ℝ) by norm_num]
    exact (div_le_self (norm_nonneg _) (by norm_num : (1 : ℝ) ≤ 6)).trans (hthree t d hp)
  calc
    _ = ‖(g (t, d + v) - g (t, d) - angularJet 1 g (t, d) * v -
        (angularJet 2 g (t, d) / 2) * v ^ 2 -
        (angularJet 3 g (t, d) / 6) * v ^ 3) +
        (angularJet 3 g (t, d) / 6) * v ^ 3‖ := by congr 1; ring
    _ ≤ ‖g (t, d + v) - g (t, d) - angularJet 1 g (t, d) * v -
        (angularJet 2 g (t, d) / 2) * v ^ 2 -
        (angularJet 3 g (t, d) / 6) * v ^ 3‖ +
        ‖(angularJet 3 g (t, d) / 6) * v ^ 3‖ := norm_add_le
        (g (t, d + v) - g (t, d) - angularJet 1 g (t, d) * v -
          (angularJet 2 g (t, d) / 2) * v ^ 2 -
          (angularJet 3 g (t, d) / 6) * v ^ 3)
        ((angularJet 3 g (t, d) / 6) * v ^ 3)
    _ ≤ M * ‖v‖ ^ 4 + (M * ‖d‖) * ‖v‖ ^ 3 :=
      add_le_add hr (by rw [norm_mul, norm_pow]; gcongr)
    _ = _ := by ring

theorem full_phase_angular_remainder {g : ℂ × ℂ → ℂ} {r M : ℝ}
    (hM : 0 ≤ M) (ha : AnalyticOnNhd ℂ g (Metric.ball (0, 0) r))
    (hfour : ∀ p ∈ Metric.ball (0, 0) r, ‖angularJet 4 g p‖ ≤ M)
    (hthree : ∀ t d : ℂ, (t, d) ∈ Metric.ball (0, 0) r →
      ‖angularJet 3 g (t, d)‖ ≤ M * ‖d‖)
    (n : ℕ) {t d : ℂ} {v : Fin n → ℂ} (hsum : (∑ i, v i) = 0)
    (hp : (t, d) ∈ Metric.ball (0, 0) r)
    (hv : ∀ i, (t, d + v i) ∈ Metric.ball (0, 0) r) :
    ‖(∑ i, g (t, d + v i)) - (n : ℂ) * g (t, d) -
      (angularJet 2 g (t, d) / 2) * (∑ i, v i ^ 2)‖ ≤
      M * (‖d‖ * (∑ i, ‖v i‖ ^ 3) + ∑ i, ‖v i‖ ^ 4) := by
  have he : (∑ i, g (t, d + v i)) - (n : ℂ) * g (t, d) -
      (angularJet 2 g (t, d) / 2) * (∑ i, v i ^ 2) =
      ∑ i, (g (t, d + v i) - g (t, d) - angularJet 1 g (t, d) * v i -
        (angularJet 2 g (t, d) / 2) * v i ^ 2) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum, mul_zero, sub_zero]
  rw [he]
  calc
    _ ≤ ∑ i, ‖g (t, d + v i) - g (t, d) - angularJet 1 g (t, d) * v i -
        (angularJet 2 g (t, d) / 2) * v i ^ 2‖ := norm_sum_le _ _
    _ ≤ ∑ i, M * (‖d‖ * ‖v i‖ ^ 3 + ‖v i‖ ^ 4) :=
      Finset.sum_le_sum (fun i _ => angular_quadratic_remainder hM ha hfour hthree hp (hv i))
    _ = _ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum]

theorem norm_sum_squares_le_displacement (n : ℕ) (v : Fin n → ℂ) :
    ‖∑ i, v i ^ 2‖ ≤ displacementSquare n v := by
  apply (norm_sum_le Finset.univ (fun i => v i ^ 2)).trans
  apply Finset.sum_le_sum
  intro i _
  exact le_of_eq (norm_pow (v i) 2)

theorem full_phase_expansion_of_estimates
    (n : ℕ) (g : ℂ × ℂ → ℂ) (τ d t : ℂ) (v : Fin n → ℂ) (M : ℝ)
    (hM : 0 ≤ M)
    (ha : ‖(∑ i, g (t, d + v i)) - (n : ℂ) * g (t, d) -
      (angularJet 2 g (t, d) / 2) * (∑ i, v i ^ 2)‖ ≤
        M * (‖d‖ * (∑ i, ‖v i‖ ^ 3) + ∑ i, ‖v i‖ ^ 4))
    (ht : ‖g (t, d) - g (τ, d) - phaseTemperatureDerivative g (τ, d) * (t - τ)‖ ≤
      M * ‖t - τ‖ ^ 2)
    (hj : ‖angularJet 2 g (t, d) - angularJet 2 g (τ, d)‖ ≤ M * ‖t - τ‖) :
    ‖(∑ i, g (t, d + v i)) - (n : ℂ) * g (τ, d) -
      (n : ℂ) * phaseTemperatureDerivative g (τ, d) * (t - τ) -
      (angularJet 2 g (τ, d) / 2) * (∑ i, v i ^ 2)‖ ≤
      M * ((n : ℝ) * ‖t - τ‖ ^ 2 + ‖t - τ‖ * displacementSquare n v +
        ‖d‖ * (∑ i, ‖v i‖ ^ 3) + ∑ i, ‖v i‖ ^ 4) := by
  have htime : ‖(n : ℂ) *
      (g (t, d) - g (τ, d) - phaseTemperatureDerivative g (τ, d) * (t - τ))‖ ≤
      (n : ℝ) * (M * ‖t - τ‖ ^ 2) := by
    rw [norm_mul, show ‖(n : ℂ)‖ = (n : ℝ) by simp]
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)
  have hjet : ‖((angularJet 2 g (t, d) - angularJet 2 g (τ, d)) / 2) *
      (∑ i, v i ^ 2)‖ ≤ M * ‖t - τ‖ * displacementSquare n v := by
    rw [norm_mul, norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    have hcoef : ‖angularJet 2 g (t, d) - angularJet 2 g (τ, d)‖ / 2 ≤ M * ‖t - τ‖ :=
      (div_le_self (norm_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans hj
    exact mul_le_mul hcoef (norm_sum_squares_le_displacement n v)
      (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))
  calc
    _ = ‖((∑ i, g (t, d + v i)) - (n : ℂ) * g (t, d) -
        (angularJet 2 g (t, d) / 2) * (∑ i, v i ^ 2)) +
        (n : ℂ) * (g (t, d) - g (τ, d) - phaseTemperatureDerivative g (τ, d) * (t - τ)) +
        ((angularJet 2 g (t, d) - angularJet 2 g (τ, d)) / 2) * (∑ i, v i ^ 2)‖ := by
      congr 1
      ring
    _ ≤ ‖(∑ i, g (t, d + v i)) - (n : ℂ) * g (t, d) -
        (angularJet 2 g (t, d) / 2) * (∑ i, v i ^ 2)‖ +
        ‖(n : ℂ) * (g (t, d) - g (τ, d) - phaseTemperatureDerivative g (τ, d) * (t - τ))‖ +
        ‖((angularJet 2 g (t, d) - angularJet 2 g (τ, d)) / 2) * (∑ i, v i ^ 2)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ M * (‖d‖ * (∑ i, ‖v i‖ ^ 3) + ∑ i, ‖v i‖ ^ 4) +
        (n : ℝ) * (M * ‖t - τ‖ ^ 2) + M * ‖t - τ‖ * displacementSquare n v :=
      add_le_add (add_le_add ha htime) hjet
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem exists_uniform_full_phase_expansion {g : ℂ × ℂ → ℂ}
    (hg : AnalyticAt ℂ g (0, 0))
    (heven : ∀ t d : ℂ, g (t, -d) = g (t, d)) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧
      ∀ n : ℕ, ∀ τ d t : ℂ, ∀ v : Fin n → ℂ,
        (∑ i, v i) = 0 → (τ, d) ∈ Metric.ball (0, 0) r →
        (t, d) ∈ Metric.ball (0, 0) r →
        (∀ i, (t, d + v i) ∈ Metric.ball (0, 0) r) →
        ‖(∑ i, g (t, d + v i)) - (n : ℂ) * g (τ, d) -
          (n : ℂ) * phaseTemperatureDerivative g (τ, d) * (t - τ) -
          (angularJet 2 g (τ, d) / 2) * (∑ i, v i ^ 2)‖ ≤
          M * ((n : ℝ) * ‖t - τ‖ ^ 2 + ‖t - τ‖ * displacementSquare n v +
            ‖d‖ * (∑ i, ‖v i‖ ^ 3) + ∑ i, ‖v i‖ ^ 4) := by
  obtain ⟨r₀, M₀, hr₀, hM₀, _, _, hquad⟩ := analytic_joint_uniform_estimates hg
  obtain ⟨r₁, M₁, hr₁, hM₁, ha, hfour, hjet, hthree⟩ :=
    exists_uniform_even_angular_jet_bounds hg heven
  let r := min r₀ r₁
  let M := M₀ + M₁
  have hM : 0 < M := by dsimp [M]; positivity
  have hM₀' : M₀ ≤ M := by dsimp [M]; linarith
  have hM₁' : M₁ ≤ M := by dsimp [M]; linarith
  have hs₀ : Metric.ball (0 : ℂ × ℂ) r ⊆ Metric.ball 0 r₀ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hs₁ : Metric.ball (0 : ℂ × ℂ) r ⊆ Metric.ball 0 r₁ :=
    Metric.ball_subset_ball (min_le_right _ _)
  refine ⟨r, M, lt_min hr₀ hr₁, hM, ?_⟩
  intro n τ d t v hsum hp hq hv
  apply full_phase_expansion_of_estimates n g τ d t v M hM.le
  · exact (full_phase_angular_remainder hM₁.le ha hfour hthree n hsum (hs₁ hq)
      (fun i => hs₁ (hv i))).trans (mul_le_mul_of_nonneg_right hM₁' (by positivity))
  · have hh := hquad (τ, d) (hs₀ hp) (t, d) (hs₀ hq)
    have hlin : fderiv ℂ g (τ, d) ((t, d) - (τ, d)) =
        phaseTemperatureDerivative g (τ, d) * (t - τ) := by
      have hdiff : (t, d) - (τ, d) = (t - τ) • ((1, 0) : ℂ × ℂ) := by ext <;> simp
      rw [hdiff, map_smul, smul_eq_mul, mul_comm]
      rfl
    rw [hlin] at hh
    have htime : ‖g (t, d) - g (τ, d) - phaseTemperatureDerivative g (τ, d) * (t - τ)‖ ≤
        M₀ * ‖t - τ‖ ^ 2 := by simpa [Prod.norm_def] using hh
    exact htime.trans (mul_le_mul_of_nonneg_right hM₀' (sq_nonneg _))
  · exact (hjet τ d t (hs₁ hp) (hs₁ hq)).trans
      (mul_le_mul_of_nonneg_right hM₁' (norm_nonneg _))

end
end LinIsing.UISDC.Negative
