import IsingCommon.ISOTaylor
import IsingCommon.ISOCollision
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The highest differentiated pole and the lower-pole analytic numerator in
the actual collision chart. The derivative acts on energy with all angular
variables held fixed, while analyticity and bounds concern their joint space. -/
namespace LinIsing.ISO

noncomputable section
open Filter
open scoped Topology BigOperators

def energyPartial {n : ℕ} (F : ChartParam n → ℂ) (y : ChartParam n) : ℂ :=
  fderiv ℂ F y ((1 : ℂ),(0 : Fin n → ℂ))

theorem energyPartial_analytic {n : ℕ} {F : ChartParam n → ℂ} {y : ChartParam n}
    (hF : AnalyticAt ℂ F y) : AnalyticAt ℂ (energyPartial F) y := by
  let a : ChartParam n := (1,0)
  let e := ContinuousLinearMap.apply ℂ ℂ a
  exact (e.analyticAt _).comp (f := fun z : ChartParam n => fderiv ℂ F z) hF.fderiv

theorem energyPartial_hasDerivAt {n : ℕ} {F : ChartParam n → ℂ} {y : ChartParam n}
    (hF : AnalyticAt ℂ F y) :
    HasDerivAt (fun η : ℂ => F (η,y.2)) (energyPartial F y) y.1 := by
  have he : HasDerivAt (fun η : ℂ => (η,y.2)) ((1 : ℂ),(0 : Fin n → ℂ)) y.1 :=
    (hasDerivAt_id y.1).prodMk (hasDerivAt_const _ _)
  exact hF.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun η : ℂ => (η,y.2)) y.1 he

def poleNumerator {n : ℕ} (B D : ChartParam n → ℂ) : ℕ → ChartParam n → ℂ
  | 0 => B
  | k+1 => fun y => D y * energyPartial (poleNumerator B D k) y -
                     (k+1 : ℂ) * poleNumerator B D k y * energyPartial D y

def lowerPoleNumerator {n : ℕ} (B D : ChartParam n → ℂ) : ℕ → ChartParam n → ℂ
  | 0 => fun _ => 0
  | k+1 => fun y => energyPartial (poleNumerator B D k) y -
                     (k+1 : ℂ) * lowerPoleNumerator B D k y * energyPartial D y

theorem poleNumerator_analytic {n : ℕ} {B D : ChartParam n → ℂ} {y : ChartParam n}
    (hB : AnalyticAt ℂ B y) (hD : AnalyticAt ℂ D y) (k : ℕ) :
    AnalyticAt ℂ (poleNumerator B D k) y ∧ AnalyticAt ℂ (lowerPoleNumerator B D k) y := by
  induction k with
  | zero => exact ⟨hB,analyticAt_const⟩
  | succ k ih =>
    exact ⟨(hD.mul (energyPartial_analytic ih.1)).sub ((analyticAt_const.mul ih.1).mul (energyPartial_analytic hD)),
      (energyPartial_analytic ih.1).sub ((analyticAt_const.mul ih.2).mul (energyPartial_analytic hD))⟩

theorem poleNumerator_split {n : ℕ} (B D : ChartParam n → ℂ) (y : ChartParam n) (k : ℕ) :
    poleNumerator B D k y = (-1 : ℂ)^k * k.factorial * B y * (energyPartial D y)^k +
      D y * lowerPoleNumerator B D k y := by
  induction k with
  | zero => simp [poleNumerator,lowerPoleNumerator]
  | succ k ih =>
    simp only [poleNumerator, lowerPoleNumerator, ih, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    ring

theorem energyQuotient_deriv {n : ℕ} {B D : ChartParam n → ℂ} (k : ℕ) {y : ChartParam n}
    (hB : AnalyticAt ℂ B y) (hD : AnalyticAt ℂ D y) (hgap : D y ≠ 0) :
    iteratedDeriv k (fun η : ℂ => B (η,y.2) / D (η,y.2)) y.1 =
      poleNumerator B D k y / (D y)^(k+1) := by
  induction k generalizing y with
  | zero => simp [poleNumerator]
  | succ k ih =>
    let S := fun η : ℂ => (η,y.2)
    have hs : Tendsto S (𝓝 y.1) (𝓝 y) := (continuous_id.prodMk continuous_const).continuousAt
    have he : iteratedDeriv k (fun η : ℂ => B (η,y.2)/D (η,y.2)) =ᶠ[𝓝 y.1]
        fun η => poleNumerator B D k (S η)/(D (S η))^(k+1) := by
      filter_upwards [hs.eventually hB.eventually_analyticAt, hs.eventually hD.eventually_analyticAt,
        hs.eventually (hD.continuousAt.eventually_ne hgap)] with η hb hd hz
      exact ih hb hd hz
    have hp := energyPartial_hasDerivAt (poleNumerator_analytic hB hD k).1
    have hd := (energyPartial_hasDerivAt hD).pow (k+1)
    rw [iteratedDeriv_succ, he.deriv_eq]
    change deriv ((fun η => poleNumerator B D k (η,y.2)) / (fun η => D (η,y.2))^(k+1)) y.1 = _
    rw [(hp.div hd (pow_ne_zero _ hgap)).deriv]
    simp only [Pi.pow_apply, Prod.mk.eta, poleNumerator, Nat.add_one_sub_one, Nat.cast_add_one, pow_succ]
    field_simp [hgap]

/-- All lower pole terms are collected in one genuinely jointly analytic
numerator over D^k. Its boundedness near the collision is automatic. -/
theorem highest_energy_pole {n : ℕ} {B D : ChartParam n → ℂ} (k : ℕ) {y : ChartParam n}
    (hB : AnalyticAt ℂ B y) (hD : AnalyticAt ℂ D y) (hgap : D y ≠ 0) :
    iteratedDeriv k (fun η : ℂ => B (η,y.2)/D (η,y.2)) y.1 =
      ((-1 : ℂ)^k * k.factorial * B y * (energyPartial D y)^k)/(D y)^(k+1) +
        lowerPoleNumerator B D k y/(D y)^k := by
  rw [energyQuotient_deriv k hB hD hgap, poleNumerator_split, pow_succ]
  field_simp [hgap]

def chartRoots {n : ℕ} (x q : ℝ) (L : ℂ) (y : ChartParam n) (i : Fin n) : ℂ :=
  upperRoot ((x : ℂ)+y.1-Complex.cos ((q : ℂ)+L*y.2 i))

def chartB {n : ℕ} (σ : Sign) (x q : ℝ) (L : ℂ) (y : ChartParam n) : ℂ :=
  chartNumerator σ (q : ℂ) L y.2 (chartRoots x q L y)

theorem chartRoot_regular {n : ℕ} {x q : ℝ} (L : ℂ) (h₀ : 0 < x) (h₂ : x < 2)
    (hq : |q| < endpointAngle x) :
    (∀ i : Fin n, AnalyticAt ℂ (fun y : ChartParam n => chartRoots x q L y i) 0) ∧
    (∀ i j : Fin n, 1 - chartRoots x q L 0 i * chartRoots x q L 0 j ≠ 0) := by
  obtain ⟨ha,hb,hcos⟩ := interior_phase h₀ h₂ hq
  have hw : (x : ℂ) - Complex.cos (q : ℂ) = (Real.cos (boundaryPhase x q) : ℂ) := by simp [hcos]
  constructor
  · intro i
    let G := fun y : ChartParam n => (x : ℂ)+y.1-Complex.cos ((q : ℂ)+L*y.2 i)
    have harg : AnalyticAt ℂ (fun y : ChartParam n => (q : ℂ)+L*y.2 i) 0 :=
      analyticAt_const.add (analyticAt_const.mul (((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.snd ℂ ℂ (Fin n → ℂ))).analyticAt _))
    have hG : AnalyticAt ℂ G 0 := (analyticAt_const.add analyticAt_fst).sub
      (Complex.analyticAt_cos.comp (f := fun y : ChartParam n => (q : ℂ)+L*y.2 i) harg)
    have hh : G 0 = (Real.cos (boundaryPhase x q) : ℂ) := by simpa [G] using hw
    have hu : AnalyticAt ℂ upperRoot (G 0) := by rw [hh]; exact upperRoot_analyticAt_angle ha hb
    exact hu.comp (f := G) hG
  · intro i j
    simp only [chartRoots, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, add_zero, hw, ← pow_two]
    intro h
    have hr := oneBody_at_interior_angle ha hb
    rw [oneBody,h,div_zero] at hr
    have hs : (Real.sin (boundaryPhase x q) : ℂ) ≠ 0 := by exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi ha hb).ne'
    exact (inv_ne_zero (mul_ne_zero Complex.I_ne_zero hs)) hr.symm

theorem analytic_exp_dslope : AnalyticAt ℂ (dslope Complex.exp 0) 0 := by
  have h : AnalyticAt ℂ Complex.exp (0 : ℂ) := by fun_prop
  obtain ⟨p,hp⟩ := h
  exact hp.has_fpower_series_dslope_fslope.analyticAt

theorem chartB_analytic {n : ℕ} (σ : Sign) {x q : ℝ} (L : ℂ) (h₀ : 0 < x) (h₂ : x < 2)
    (hq : |q| < endpointAngle x) : AnalyticAt ℂ (chartB (n := n) σ x q L) 0 := by
  obtain ⟨hU,hgap⟩ := chartRoot_regular (n := n) L h₀ h₂ hq
  have hV (i : Fin n) : AnalyticAt ℂ (fun y : ChartParam n => y.2 i) 0 :=
    ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (Fin n → ℂ))).analyticAt _
  have hz (i : Fin n) : AnalyticAt ℂ (fun y : ChartParam n => anglePoint ((q : ℂ)+L*y.2 i)) 0 :=
    ((analyticAt_const.add (analyticAt_const.mul (hV i))).mul analyticAt_const).cexp
  have hsec (i j : Fin n) : AnalyticAt ℂ (fun y : ChartParam n => angleSecant q L (y.2 i) (y.2 j)) 0 := by
    let T := fun y : ChartParam n => (L*(y.2 i-y.2 j))*Complex.I
    have hT : AnalyticAt ℂ T 0 := (analyticAt_const.mul ((hV i).sub (hV j))).mul analyticAt_const
    have hd : AnalyticAt ℂ (dslope Complex.exp 0) (T 0) := by simpa [T] using analytic_exp_dslope
    exact ((hz j).mul analyticAt_const).mul (hd.comp (f := T) hT)
  have hp (i j : Fin n) : AnalyticAt ℂ (fun y : ChartParam n => dividedPair q L (y.2 i) (y.2 j)
      (chartRoots x q L y i) (chartRoots x q L y j)) 0 := by
    have ha := ((hU i).mul (hU j)).neg.div ((hz i).mul (hz j))
      (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    have hb := (hsec i j).div (analyticAt_const.sub ((hU i).mul (hU j))) (hgap i j)
    exact ha.mul (hb.pow 2)
  unfold chartB chartNumerator
  apply AnalyticAt.mul
  · apply AnalyticAt.mul
    · exact analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul (Finset.univ.analyticAt_fun_prod (fun i _ => hU i))))
    · unfold dividedPairs pairProduct
      exact Finset.univ.analyticAt_fun_prod (fun j _ => Finset.univ.analyticAt_fun_prod (fun _ _ => hp _ j))
  · apply Finset.analyticAt_fun_prod
    intro i _
    exact (analyticAt_const.mul (hU i)).div (analyticAt_const.sub ((hU i).pow 2)) (by simpa [pow_two] using hgap i i)

/-- The k+1 pole acts on the same physical chart numerator and denominator
that occur in the pulled-back density. Lower terms have an analytic numerator
on the entire joint neighborhood of the collision. -/
theorem physical_highest_pole {n : ℕ} {σ : Sign} {x q : ℝ} (L : ℂ) (h₀ : 0 < x) (h₂ : x < 2)
    (hc : isCollision σ x n q) (k : ℕ) :
    let B := chartB (n := n) σ x q L
    let D := chartD (n := n) σ x q L
    AnalyticAt ℂ (lowerPoleNumerator B D k) 0 ∧
    ∀ᶠ y in 𝓝 0, D y ≠ 0 →
      iteratedDeriv k (fun η : ℂ => B (η,y.2)/D (η,y.2)) y.1 =
        ((-1 : ℂ)^k * k.factorial * B y * (energyPartial D y)^k)/(D y)^(k+1) +
          lowerPoleNumerator B D k y/(D y)^k := by
  have hb := chartB_analytic (n := n) σ L h₀ h₂ hc.1
  have hd := chartD_analytic (n := n) σ L h₀ h₂ hc.1
  refine ⟨(poleNumerator_analytic hb hd k).2, ?_⟩
  filter_upwards [hb.eventually_analyticAt, hd.eventually_analyticAt] with y hyB hyD hy
  exact highest_energy_pole k hyB hyD hy

end
end LinIsing.ISO
