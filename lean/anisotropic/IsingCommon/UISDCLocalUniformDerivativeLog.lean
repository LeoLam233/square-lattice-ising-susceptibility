import IsingCommon.UISDCLocalUniformSharpScalar
import IsingCommon.UISDCLocalDerivativeLog

/-! Uniform logarithm of the derivative of the full moving denominator.
The common bound retains the cancellation of the linear zero-sum variations. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem common_averaged_phase_derivative {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧
      ∀ η∈parameterSet F,let H := phaseTemperatureDerivative (physicalScalar F η)
      ∀ n : ℕ, 0 < n → ∀ τ d t : ℂ, ∀ v : Fin n → ℂ,
        (∑ i, v i) = 0 → (τ, d) ∈ Metric.ball (0, 0) r →
        (t, d) ∈ Metric.ball (0, 0) r →
        (∀ i, (t, d + v i) ∈ Metric.ball (0, 0) r) →
        ‖(∑ i, H (t, d + v i)) / (n : ℂ) - H (τ, d)‖ ≤
          M * (‖t - τ‖ + displacementSquare n v / (n : ℝ)) := by
  obtain ⟨S,hS,B,hB,_,_,hbox⟩ := scalar_family_angular_box hF
  let r₀ := S/2
  let C := 2*B/r₀
  have hr₀ : 0<r₀ := half_pos hS
  have hC : 0<C := div_pos (mul_pos (by norm_num) hB) hr₀
  have hs : 2*r₀=S := by dsimp only [r₀];ring
  let T := fun η=>phaseTemperatureDerivative (physicalScalar F η)
  have hb (η) (hη : η∈parameterSet F) : AnalyticOnNhd ℂ (T η) (ball 0 r₀) ∧
       ∀ z∈ball (0:ℂ × ℂ) r₀,‖T η z‖≤C := by
    obtain ⟨hol,bnd,_⟩ := hbox η hη
    refine ⟨fun z hz=>phaseTemperatureDerivative_analyticAt (hol z (ball_subset_ball (half_le_self hS.le) hz)),?_⟩
    have hd := schwarz_inner_derivative hr₀ (f:=physicalScalar F η) (C:=B)
      (by rw [hs];exact hol) (by rw [hs];exact bnd)
    intro z hz
    have h : ‖T η z‖≤‖fderiv ℂ (physicalScalar F η) z‖ := by
      simpa [T,phaseTemperatureDerivative,Prod.norm_def] using (fderiv ℂ (physicalScalar F η) z).le_opNorm ((1,0):ℂ × ℂ)
    exact h.trans (hd z hz)
  obtain ⟨r,hr,M,hM,data⟩ := common_box_calculus hr₀ hC hb
  refine ⟨r,M,hr,hM,?_⟩
  intro η hη
  dsimp only
  intro n hn τ d t v hsum hp hq hv
  let H := T η
  obtain ⟨ha,hfd,hquad⟩ := data η hη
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


theorem common_phase_derivative_ratio {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
      ∀ η∈parameterSet F,let g := physicalScalar F η
      ∀ n : ℕ, 0 < n → ∀ τ d t : ℂ, ∀ v : Fin n → ℂ,
        (∑ i, v i) = 0 → (τ, d) ∈ Metric.ball (0, 0) r →
        (t, d) ∈ Metric.ball (0, 0) r →
        (∀ i, (t, d + v i) ∈ Metric.ball (0, 0) r) →
        phaseTemperatureDerivative g (τ, d) ≠ 0 ∧
        ‖phaseTemperatureSum n g d t v /
          ((n : ℂ) * phaseTemperatureDerivative g (τ, d)) - 1‖ ≤
            K * (‖t - τ‖ + displacementSquare n v / (n : ℝ)) := by
  obtain ⟨r,M,hr,hM,hb'⟩ := common_averaged_phase_derivative hF
  obtain ⟨s,hs,_,_,c,hc,H₀⟩ := common_phase_scalar_estimates (physicalScalar F) (scalar_family_angular_box hF)
  let R : ℝ := min r s
  let K : ℝ := M / (c/2)
  have hR : 0 < R := lt_min hr hs
  have hRr : Metric.ball (0 : ℂ × ℂ) R ⊆ Metric.ball 0 r := Metric.ball_subset_ball (min_le_left _ _)
  have hRs : Metric.ball (0 : ℂ × ℂ) R ⊆ Metric.ball 0 s := Metric.ball_subset_ball (min_le_right _ _)
  have hK : 0 < K := div_pos hM (half_pos hc)
  refine ⟨R, K, hR, hK, ?_⟩
  intro η hη
  dsimp only
  intro n hn τ d t v hsum hp hq hv
  let g := physicalScalar F η
  let H := phaseTemperatureDerivative g
  have hb := hb' η hη
  have hd := H₀ η hη
  have hn0 : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hcen : c/2≤‖H (τ,d)‖ := by
    have hh := (hd.2.2.1 (τ,d) (hRs hp)).2
    have hs' := norm_sub_norm_le (H (0,0)) (H (τ,d))
    rw [norm_sub_rev] at hs'
    change ‖H (τ,d)-H (0,0)‖≤‖H (0,0)‖/2 at hh
    have hlow : c≤‖H (0,0)‖ := hd.1
    linarith only [hs',hh,hlow]
  have hcn : H (τ,d)≠0 := norm_pos_iff.mp ((half_pos hc).trans_le hcen)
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
    _ ≤ (M * (‖t - τ‖ + displacementSquare n v / (n : ℝ))) / (c/2) := by
      gcongr
    _ = K * (‖t - τ‖ + displacementSquare n v / (n : ℝ)) := by dsimp [K]; ring


theorem common_physical_derivative_log {s : ℕ} {F : Family s} (hF : Admissible F) {L : ℝ} (hL : 0<L) :
    ∃ σ>0, ∃ C>0,∀ᶠ n : ℕ in atTop,∀ η∈parameterSet F,∀ v : Fin n→ℂ,∀ t : ℂ,
      (∑ i,v i)=0 → displacementSquare n v<σ → ‖t-(tau n:ℂ)‖≤L*displacementSquare n v/(n:ℝ) →
      windingDerivative F η (tau n:ℂ) (0:Fin n→ℂ)≠0 ∧ windingDerivative F η t v≠0 ∧
      exp (log (derivativeRatio F η t v))=derivativeRatio F η t v ∧
      ‖log (derivativeRatio F η t v)‖≤C*displacementSquare n v/(n:ℝ) := by
  obtain ⟨r,K,hr,hK,h⟩ := common_phase_derivative_ratio hF
  obtain ⟨s,hs,_,_,_,_,H⟩ := scalar_family_angular_box hF
  obtain ⟨r',M,hr',hM,_,hlog⟩ := analytic_scalar_lipschitz_ball (analyticAt_clog one_mem_slitPlane)
  obtain ⟨S,hS,_,hbox⟩ := pole_chart_neighborhood (lt_min hr hs) hL
  let D := K*(L+1)
  have hD : 0<D := by dsimp [D];positivity
  let σ := min S (min r' 1 / D)
  refine ⟨σ,lt_min hS (div_pos (lt_min hr' zero_lt_one) hD),M*D,mul_pos hM hD,?_⟩
  filter_upwards [hbox,eventually_ge_atTop (1:ℕ)] with n hh hn
  intro η hη v t hsum hv hu
  let g := physicalScalar F η
  have hA {p : ℂ × ℂ} (hp : dist p (0,0)<s) := (H η hη).1 p hp
  have h := h η hη
  let τ : ℂ := tau n
  let d := windingCenter n
  let Q := displacementSquare n v
  have hnr : 1≤(n:ℝ) := by exact_mod_cast hn
  let R := min r s
  have hsubs : ball ((0:ℂ),(0:ℂ)) R⊆ball (0,0) s := ball_subset_ball (min_le_right _ _)
  have hsubr : ball ((0:ℂ),(0:ℂ)) R⊆ball (0,0) r := ball_subset_ball (min_le_left _ _)
  obtain ⟨hc,ht,hi,_⟩ := hh v t (hv.trans_le (min_le_left _ _)) hu
  obtain ⟨hcen,hest⟩ := h n hn τ d t v hsum (hsubr hc) (hsubr ht) (fun i => hsubr (hi i))
  have ha' : DifferentiableAt ℂ g (τ,d) := (hA (mem_ball.mp (hsubs hc))).differentiableAt
  have hzero (i : Fin n) : DifferentiableAt ℂ g (τ,d+(0:Fin n→ℂ) i) := by simpa using ha'
  have hcen' : windingDerivative F η τ (0:Fin n→ℂ)=(n:ℂ)*phaseTemperatureDerivative g (τ,d) := by
    change deriv (fun z => ∑ i,g (z,d+(0:Fin n→ℂ) i)) τ=_
    rw [(phaseTemperatureSum_hasDerivAt n g d τ 0 hzero).deriv]
    simp [phaseTemperatureSum,phaseTemperatureDerivative]
  have hcir : windingDerivative F η t v=phaseTemperatureSum n g d t v :=
    (phaseTemperatureSum_hasDerivAt n g d t v (fun i => (hA (mem_ball.mp (hsubs (hi i)))).differentiableAt)).deriv
  have hden : windingDerivative F η τ (0:Fin n→ℂ)≠0 := by
    rw [hcen']
    exact mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hn)) hcen
  let a := derivativeRatio F η t v
  have hrange : ‖a-1‖≤D*Q/(n:ℝ) := by
    change ‖windingDerivative F η t v/windingDerivative F η τ (0:Fin n→ℂ)-1‖≤_
    rw [hcir,hcen']
    apply hest.trans
    calc K*(‖t-τ‖+Q/(n:ℝ)) ≤ K*(L*Q/(n:ℝ)+Q/(n:ℝ)) := by gcongr
         _=D*Q/(n:ℝ) := by dsimp [D];ring
  have hsmall : D*Q<min r' 1 := by
    have hh := (lt_div_iff₀ hD).mp (hv.trans_le (min_le_right _ _))
    linarith
  have habs := hrange.trans (div_le_self (mul_nonneg hD.le (displacementSquare_nonneg n v)) hnr)
  have hne : a≠0 := by
    intro hz
    have ht' := habs.trans_lt (hsmall.trans_le (min_le_right _ _))
    rw [hz,zero_sub,norm_neg,norm_one] at ht'
    exact (lt_irrefl _ ht')
  have hnum : windingDerivative F η t v≠0 := fun hz => hne (by change windingDerivative F η t v/_=0;rw [hz,zero_div])
  have hmem : a∈ball (1:ℂ) r' := by rw [mem_ball,dist_eq_norm];exact habs.trans_lt (hsmall.trans_le (min_le_left _ _))
  have hl := hlog 1 (mem_ball_self hr') a hmem
  rw [Complex.log_one,sub_zero] at hl
  refine ⟨hden,hnum,exp_log hne,?_⟩
  exact hl.trans ((mul_le_mul_of_nonneg_left hrange hM.le).trans_eq (by ring))


end
end LinIsing.UISDC.Negative
