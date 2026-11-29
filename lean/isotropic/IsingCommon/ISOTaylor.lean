import IsingCommon.ISOAngularJet
import IsingCommon.ISOSector
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Joint energy and constrained-angle Taylor expansion at a physical collision.
The parameter norms are the actual product and angular sup norms, so the
error is uniform over nearby angular directions, including a varying direction. -/
namespace LinIsing.ISO

noncomputable section
open Filter Asymptotics
open scoped Topology BigOperators

abbrev ChartParam (n : ℕ) := ℂ × (Fin n → ℂ)

def chartD {n : ℕ} (σ : Sign) (x q : ℝ) (L : ℂ) (y : ChartParam n) : ℂ :=
  1 - signValue σ * ∏ i, upperRoot ((x : ℂ) + y.1 - Complex.cos ((q : ℂ)+L*y.2 i))

theorem chartD_analytic {n : ℕ} (σ : Sign) {x q : ℝ} (L : ℂ)
    (h₀ : 0 < x) (h₂ : x < 2) (hq : |q| < endpointAngle x) :
    AnalyticAt ℂ (chartD (n := n) σ x q L) 0 := by
  unfold chartD
  apply analyticAt_const.sub
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  intro i _
  let G := fun y : ChartParam n => (x : ℂ) + y.1 - Complex.cos ((q : ℂ)+L*y.2 i)
  have hfst : AnalyticAt ℂ (fun y : ChartParam n => y.1) 0 := analyticAt_fst
  have hz : AnalyticAt ℂ (fun y : ChartParam n => y.2 i) 0 :=
    ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (Fin n → ℂ))).analyticAt _
  have harg : AnalyticAt ℂ (fun y : ChartParam n => (q : ℂ)+L*y.2 i) 0 :=
    analyticAt_const.add (analyticAt_const.mul hz)
  have hG : AnalyticAt ℂ G 0 :=
    (analyticAt_const.add hfst).sub (Complex.analyticAt_cos.comp (f := fun y : ChartParam n => (q : ℂ)+L*y.2 i) harg)
  obtain ⟨ha,hb,hcos⟩ := interior_phase h₀ h₂ hq
  have hw : G 0 = (Real.cos (boundaryPhase x q) : ℂ) := by simp [G, hcos]
  have hroot : AnalyticAt ℂ upperRoot (G 0) := by rw [hw]; exact upperRoot_analyticAt_angle ha hb
  exact hroot.comp (f := G) hG

theorem ray_taylor_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ} (h : HasFPowerSeriesAt F p 0)
    (v : E) (k : ℕ) :
    p k (fun _ => v) = iteratedDeriv k (fun z : ℂ => F (z • v)) 0 / k.factorial := by
  let U := ContinuousLinearMap.toSpanSingleton ℂ v
  have hU : HasFPowerSeriesAt F p (U 0) := by simpa [U] using h
  have hline := hU.compContinuousLinearMap (u := U)
  have eq := hline.eq_formalMultilinearSeries hline.analyticAt.hasFPowerSeriesAt
  have hv := congrArg (fun P : FormalMultilinearSeries ℂ ℂ ℂ => P.coeff k) eq
  change (p.compContinuousLinearMap U).coeff k = (FormalMultilinearSeries.ofScalars ℂ _).coeff k at hv
  rw [FormalMultilinearSeries.coeff_ofScalars] at hv
  simpa only [FormalMultilinearSeries.coeff, FormalMultilinearSeries.compContinuousLinearMap_apply,
    U, Function.comp_def, Pi.one_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hv

theorem cast_tangent_ray {n : ℕ} (σ : Sign) (x q : ℝ) (L : ℂ) (v : Fin n → ℝ) :
    (fun z : ℂ => chartD σ x q L (z • ((0 : ℂ), fun i => (v i : ℂ)))) =
    fun z : ℂ => angularDenominatorLine σ x q v (z*L) := by
  funext z
  unfold chartD angularDenominatorLine
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  rw [show L * (z * (v i : ℂ)) = z*L*(v i : ℂ) by ring]

theorem chartD_energy_ray {n : ℕ} (σ : Sign) (x q : ℝ) (L η : ℂ) :
    (fun z : ℂ => chartD σ x q L (z • (η, (0 : Fin n → ℂ)))) =
    fun z : ℂ => collisionDenominatorOnAxis σ n q ((x : ℂ)+z*η) := by
  funext z
  simp [chartD, collisionDenominatorOnAxis]

theorem angular_taylor_coeffs {n : ℕ} {σ : Sign} {x q : ℝ} (L : ℂ)
    {p : FormalMultilinearSeries ℂ (ChartParam n) ℂ} (h : HasFPowerSeriesAt (chartD σ x q L) p 0)
    (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x n q)
    (v : Fin n → ℝ) (hv : ∑ i, v i = 0) :
    let a : ChartParam n := (0, fun i => (v i : ℂ))
    p 1 (fun _ => a) = 0 ∧ p 2 (fun _ => a) =
      Complex.I * ((phaseCurvature x q * tangentQ v : ℝ) : ℂ) * L^2 / 2 := by
  dsimp only
  obtain ⟨ha,hb⟩ := collision_graph_angular_jet L h₀ h₂ hc hv
  constructor
  · rw [ray_taylor_coeff h, cast_tangent_ray, iteratedDeriv_one]
    simp [ha.deriv]
  · rw [ray_taylor_coeff h, cast_tangent_ray]
    simp [iteratedDeriv_succ', hb.deriv, Nat.factorial]

theorem energy_taylor_coeff {n : ℕ} {σ : Sign} {x q : ℝ} (L : ℂ)
    {p : FormalMultilinearSeries ℂ (ChartParam n) ℂ} (h : HasFPowerSeriesAt (chartD σ x q L) p 0)
    (hn : 0 < n) (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x n q) (η : ℂ) :
    p 1 (fun _ => (η, (0 : Fin n → ℂ))) =
      (-Complex.I * n / (Real.sin (boundaryPhase x q) : ℂ)) * η := by
  obtain ⟨_,hd⟩ := collisionDenominator_axis_jet hn h₀ h₂ hc
  have hz : HasDerivAt (fun z : ℂ => (x : ℂ)+z*η) η 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).mul_const η).const_add (x : ℂ)
  have hd' : HasDerivAt (collisionDenominatorOnAxis σ n q) (-Complex.I * n / (Real.sin (boundaryPhase x q) : ℂ)) ((x : ℂ)+(0:ℂ)*η) := by simpa using hd
  rw [ray_taylor_coeff h, chartD_energy_ray, iteratedDeriv_one]
  simpa [Function.comp_def] using (hd'.comp (h := fun z : ℂ => (x : ℂ)+z*η) 0 hz).deriv

theorem taylor_mixed_uniform {n : ℕ} {F : ChartParam n → ℂ}
    {p : FormalMultilinearSeries ℂ (ChartParam n) ℂ} (h : HasFPowerSeriesAt F p 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ChartParam n in 𝓝 0,
      ‖F y - F 0 - p 1 (fun _ => y) - p 2 (fun _ => ((0 : ℂ),y.2))‖ ≤
        C*(‖y.1‖^2 + ‖y.1‖*‖y.2‖ + ‖y.2‖^3) := by
  obtain ⟨M,hM,hTaylor⟩ := isBigO_iff'.mp (h.isBigO_sub_partialSum_pow 3)
  let A := ‖p 2‖
  have hA : 0 ≤ A := norm_nonneg _
  refine ⟨M+2*A, by positivity, ?_⟩
  have hsmall : ∀ᶠ y : ChartParam n in 𝓝 0, ‖y‖ < 1 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [hTaylor,hsmall] with y ht hy
  have hrad : ‖y‖ = max ‖y.1‖ ‖y.2‖ := rfl
  have hsum : ‖y‖ ≤ ‖y.1‖+‖y.2‖ := by rw [hrad]; exact max_le (by linarith [norm_nonneg y.2]) (by linarith [norm_nonneg y.1])
  have hy1 : ‖y.1‖ ≤ ‖y‖ := le_max_left _ _
  have hy2 : ‖y.2‖ ≤ ‖y‖ := le_max_right _ _
  have h3 : ‖y‖^3 ≤ ‖y.1‖^2 + ‖y.2‖^3 := by
    rcases le_total ‖y.1‖ ‖y.2‖ with hab|hba
    · rw [hrad,max_eq_right hab]
      linarith [sq_nonneg ‖y.1‖]
    · rw [hrad,max_eq_left hba]
      nlinarith [mul_nonneg (sq_nonneg ‖y.1‖) (sub_nonneg.mpr (hy1.trans hy.le)), pow_nonneg (norm_nonneg y.2) 3]
  have hdiff : (fun _ : Fin 2 => y) - (fun _ : Fin 2 => ((0 : ℂ),y.2)) =
      fun _ => (y.1,(0 : Fin n → ℂ)) := by funext i; ext <;> simp
  have hq := (p 2).norm_image_sub_le (fun _ => y) (fun _ => ((0 : ℂ),y.2))
  rw [hdiff] at hq
  simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.reduceSub, pow_one, pi_norm_const,
    Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), max_eq_left (norm_nonneg _), max_eq_left hy2] at hq
  have hq' : ‖p 2 (fun _ => y) - p 2 (fun _ => ((0 : ℂ),y.2))‖ ≤ 2*A*(‖y.1‖^2+‖y.1‖*‖y.2‖) := by
    apply hq.trans
    change A * 2 * ‖y‖ * ‖y.1‖ ≤ _
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hA) (norm_nonneg y.1)]
  have ht' : ‖F y - p.partialSum 3 y‖ ≤ M*‖y‖^3 := by
    simpa only [zero_add, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg y) 3)] using ht
  calc
    _ = ‖(F y-p.partialSum 3 y) + (p 2 (fun _ => y)-p 2 (fun _ => ((0 : ℂ),y.2)))‖ := by
      congr 1
      simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, h.coeff_zero]
      ring
    _ ≤ _ := (norm_add_le _ _).trans <| (add_le_add ht' hq').trans <| by
      nlinarith [mul_le_mul_of_nonneg_left h3 hM.le, mul_nonneg hA (pow_nonneg (norm_nonneg y.2) 3),
        mul_nonneg hM.le (mul_nonneg (norm_nonneg y.1) (norm_nonneg y.2))]

def complexTangent {n : ℕ} (v : Fin n → ℝ) : Fin n → ℂ := fun i => (v i : ℂ)

theorem complexTangent_norm {n : ℕ} (v : Fin n → ℝ) : ‖complexTangent v‖ = ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
    intro i
    simpa [complexTangent] using norm_le_pi_norm v i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexTangent v))).mpr
    intro i
    simpa [complexTangent] using norm_le_pi_norm (complexTangent v) i

/-- Equation (8) with one constant on a joint neighborhood of energy and
all angular coordinates. The constraint is the actual zero-sum tangent
space, and the tilt need not be real or nonzero for the Taylor formula. -/
theorem collision_joint_expansion {n : ℕ} {σ : Sign} {x q : ℝ} (L : ℂ) (hn : 0 < n)
    (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x n q) :
    let d := (n : ℝ)/Real.sin (boundaryPhase x q)
    let h := -phaseCurvature x q/2
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℂ × (Fin n → ℝ) in 𝓝 0, (∑ i, y.2 i = 0) →
      ‖chartD σ x q L (y.1, complexTangent y.2) -
        (-Complex.I * ((d : ℂ)*y.1 + (h : ℂ)*L^2*(tangentQ y.2 : ℂ)))‖ ≤
        C*(‖y.1‖^2 + ‖y.1‖*‖y.2‖ + ‖y.2‖^3) := by
  dsimp only
  let F := chartD (n := n) σ x q L
  obtain ⟨p,hp⟩ := chartD_analytic (n := n) σ L h₀ h₂ hc.1
  have hD : F 0 = 0 := by
    have ha := (collisionDenominator_axis_jet hn h₀ h₂ hc).1
    simpa [F, chartD, collisionDenominatorOnAxis] using ha
  have hlin (z : ChartParam n) : p 1 (fun _ => z) = (fderiv ℂ F 0) z := by
    rw [hp.fderiv_eq, continuousMultilinearCurryFin1_apply, Fin.snoc_zero]
  obtain ⟨C,hC,herr⟩ := taylor_mixed_uniform hp
  let U (y : ℂ × (Fin n → ℝ)) : ChartParam n := (y.1,complexTangent y.2)
  have hu : Tendsto U (𝓝 0) (𝓝 0) := by
    have hcont : Continuous U := by unfold U complexTangent; fun_prop
    have hz : U 0 = 0 := by ext <;> simp [U,complexTangent]
    exact hz ▸ hcont.tendsto 0
  refine ⟨C,hC,?_⟩
  filter_upwards [hu.eventually herr] with y hy hv
  let a : ChartParam n := (0,complexTangent y.2)
  let b : ChartParam n := (y.1,0)
  have hu' : U y = b+a := by simp [U,a,b]
  obtain ⟨ha,hq2⟩ := angular_taylor_coeffs L hp h₀ h₂ hc y.2 hv
  have hq1 := energy_taylor_coeff L hp hn h₀ h₂ hc y.1
  have hlin' : p 1 (fun _ => U y) = (-Complex.I * n / (Real.sin (boundaryPhase x q) : ℂ))*y.1 := by
    rw [hlin, hu', map_add, ← hlin, ← hlin]
    change p 1 (fun _ => (y.1,0)) + p 1 (fun _ => (0,complexTangent y.2)) = _
    rw [hq1, show p 1 (fun _ => (0,complexTangent y.2)) = 0 from ha, add_zero]
  change ‖F (U y) - F 0 - p 1 (fun _ => U y) - p 2 (fun _ => a)‖ ≤
    C*(‖y.1‖^2 + ‖y.1‖*‖complexTangent y.2‖ + ‖complexTangent y.2‖^3) at hy
  rw [complexTangent_norm, hD, sub_zero, hlin', show p 2 (fun _ => a) = _ from hq2] at hy
  convert hy using 2
  push_cast
  ring

theorem tangentQ_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ tangentQ v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem tangent_norm_sq_le {n : ℕ} (v : Fin n → ℝ) : ‖v‖^2 ≤ tangentQ v := by
  have hv : ‖v‖ ≤ Real.sqrt (tangentQ v) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    have hi : (v i)^2 ≤ tangentQ v := Finset.single_le_sum (f := fun j : Fin n => (v j)^2)
      (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    apply (Real.le_sqrt (abs_nonneg _) (tangentQ_nonneg v)).mpr
    rwa [sq_abs]
  exact (Real.le_sqrt (norm_nonneg v) (tangentQ_nonneg v)).mp hv

/-- The lower bound now holds for the actual chart denominator on a whole
upper neighborhood, after absorbing the proved mixed Taylor error. -/
theorem physical_chart_denominator_gap {n : ℕ} {σ : Sign} {x q ε : ℝ} (hn : 0 < n)
    (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x n q) (he : 0 < ε) :
    let L := 1+(ε : ℂ)*Complex.I
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℂ × (Fin n → ℝ) in 𝓝 0,
      (∑ i, y.2 i = 0) → 0 ≤ y.1.im →
      c*(‖y.1‖+tangentQ y.2) ≤ ‖chartD σ x q L (y.1, complexTangent y.2)‖ := by
  let L := 1+(ε : ℂ)*Complex.I
  let d := (n : ℝ)/Real.sin (boundaryPhase x q)
  let h := -phaseCurvature x q/2
  obtain ⟨c,hc',hsec⟩ := collision_sector_bound hn h₀ h₂ hc he
  obtain ⟨C,hC,herr⟩ := collision_joint_expansion L hn h₀ h₂ hc
  let δ := c/(4*C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : C*δ = c/4 := by dsimp [δ]; field_simp
  have hsmall : ∀ᶠ y : ℂ × (Fin n → ℝ) in 𝓝 0, ‖y‖ < δ :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [herr,hsmall] with y hTaylor hy hs hη
  let F := chartD σ x q L (y.1,complexTangent y.2)
  let T := (d : ℂ)*y.1 + (h : ℂ)*L^2*(tangentQ y.2 : ℂ)
  have ht : c*(‖y.1‖+tangentQ y.2) ≤ ‖T‖ := hsec hη (tangentQ_nonneg y.2)
  have ht' : ‖-Complex.I*T‖ ≤ ‖F‖+‖F-(-Complex.I*T)‖ := calc
    _ = ‖F-(F-(-Complex.I*T))‖ := by ring_nf
    _ ≤ _ := norm_sub_le _ _
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul] at ht'
  have h₁ : ‖y.1‖ ≤ δ := (le_max_left ‖y.1‖ ‖y.2‖).trans hy.le
  have h₂' : ‖y.2‖ ≤ δ := (le_max_right ‖y.1‖ ‖y.2‖).trans hy.le
  have hsmallerr : ‖F-(-Complex.I*T)‖ ≤ (c/2)*(‖y.1‖+tangentQ y.2) := by
    apply (hTaylor hs).trans
    have e₁ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg y.1)
    have e₂ := mul_le_mul_of_nonneg_left h₂' (norm_nonneg y.1)
    have e₃ := (mul_le_mul_of_nonneg_right h₂' (sq_nonneg ‖y.2‖)).trans
      (mul_le_mul_of_nonneg_left (tangent_norm_sq_le y.2) hδ.le)
    calc
      _ ≤ C*(δ*‖y.1‖ + δ*‖y.1‖ + δ*tangentQ y.2) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        nlinarith
      _ ≤ _ := by nlinarith [mul_nonneg hc'.le (tangentQ_nonneg y.2),
          congrArg (fun z : ℝ => z * ‖y.1‖) hδ', congrArg (fun z : ℝ => z*tangentQ y.2) hδ']
  change c/2*(‖y.1‖+tangentQ y.2) ≤ ‖F‖
  linarith

end
end LinIsing.ISO
