import IsingCommon.ISOChartIntegral

/-! An actual integrable majorant for every lower-order local pole. The
measure is the original angular Haar volume, and the estimate is uniform
in the upper complex energy neighborhood as in 374–384 and 465–469. -/
namespace LinIsing.ISO

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators

def localExponent (n s : ℕ) : ℤ := 2*(pairCount n : ℤ) - 2*(s : ℤ)

def localBall (m : ℕ) (R : ℝ) : Set (Fin m → ℝ) := (realTangentEquiv m) ⁻¹' Metric.ball 0 R

def localProfile (m s : ℕ) (y : Fin m → ℝ) : ℝ := ‖realTangentMap y‖^(localExponent (m+1) s)

theorem subcritical_profile_integrable {m s : ℕ} (hm : 0 < m) (he : -1 < radialExponent (m+1) s) (δ : ℝ) :
    IntegrableOn (localProfile m s) (localBall m δ) volume := by
  let : MeasurableSpace (tangentPlane (m+1)) := borel _
  have : BorelSpace (tangentPlane (m+1)) := ⟨rfl⟩
  let E := tangentPlane (m+1)
  let μ := physicalPlaneMeasure m
  have : μ.IsAddHaarMeasure := physicalPlaneMeasure_haar m
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [tangentPlane_finrank])
  let e := radialExponent (m+1) s
  have hN : 0 ≤ e := by dsimp only [e]; omega
  have hpow : IntegrableOn (fun r : ℝ => r^(e.toNat)) (Ioo 0 δ) volume :=
    ((continuous_id.pow _).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hrad : IntegrableOn (fun y : E => ‖y‖^(localExponent (m+1) s)) (Metric.ball 0 δ) μ := by
    rw [integrableOn_fun_norm_addHaar μ (f := fun r : ℝ => r^(localExponent (m+1) s)),tangentPlane_finrank]
    apply hpow.congr_fun _ measurableSet_Ioo
    intro r hr
    dsimp only
    rw [smul_eq_mul,← zpow_natCast,← zpow_natCast,← zpow_add₀ hr.1.ne',Int.toNat_of_nonneg hN]
    congr 1
    unfold localExponent e radialExponent
    have hpair := twice_pairCount_add (m+1)
    omega
  exact (realTangentEquiv m).toHomeomorph.measurableEmbedding.integrableOn_map_iff.mp hrad

theorem vandermonde_upper {n : ℕ} (v : tangentPlane n) :
    planeVandermonde v ≤ (2*‖v‖)^(2*pairCount n) := by
  have hcoord (i : Fin n) : |(v : AnglesEuclidean n) i| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (v : AnglesEuclidean n) i
  have hbound (i j : Fin n) : (((v : AnglesEuclidean n) i) - (v : AnglesEuclidean n) j)^2 ≤ (2*‖v‖)^2 := by
    have h := abs_sub ((v : AnglesEuclidean n) i) ((v : AnglesEuclidean n) j)
    have hab := h.trans (add_le_add (hcoord i) (hcoord j))
    have hs : |(v : AnglesEuclidean n) i - (v : AnglesEuclidean n) j| ≤ 2*‖v‖ := by linarith
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2
  calc
    _ ≤ ∏ j : Fin n, ∏ _i : Fin j.val, (2*‖v‖)^2 := by
      unfold planeVandermonde
      apply Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _)
      intro j _
      exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun _ _ => hbound _ j)
    _ = _ := by simp [Finset.prod_pow_eq_pow_sum,sum_finite_ranks,pow_mul]

/-- Actual lower pole E↦R(η,v)/D(η,v)^s under its squared Vandermonde.
The majorant is independent of η over the whole closed upper half-disk.
The origin is omitted from its pointwise statement; it is a Haar-null site. -/
theorem chart_pole_uniform_majorant {m s : ℕ} {σ : Sign} {x q ε : ℝ} (hm : 0 < m)
    (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x (m+1) q) (he : 0 < ε)
    (hsub : -1 < radialExponent (m+1) s) (R : ChartParam (m+1) → ℂ) (hR : AnalyticAt ℂ R 0) :
    let L := 1+(ε : ℂ)*Complex.I
    let D := chartD (n := m+1) σ x q L
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ IntegrableOn (fun y => C*localProfile m s y) (localBall m δ) volume ∧
      ∀ {η : ℂ}, 0 ≤ η.im → ‖η‖ < δ → ∀ {y : Fin m → ℝ}, 0 < ‖realTangentMap y‖ → ‖realTangentMap y‖ < δ →
        let z := (η,complexTangent (independentAngles y))
        ‖(planeVandermonde (realTangentMap y) : ℂ)*R z/(D z)^s‖ ≤ C*localProfile m s y := by
  let n := m+1
  let L := 1+(ε : ℂ)*Complex.I
  let D := chartD (n := n) σ x q L
  let M := ‖R 0‖+1
  let U (w : ℂ × (Fin n → ℝ)) : ChartParam n := (w.1,complexTangent w.2)
  have hu : Tendsto U (𝓝 0) (𝓝 0) := by
    have hu' : Continuous U := by unfold U complexTangent; fun_prop
    have hzero : U 0 = 0 := by ext <;> simp [U,complexTangent]
    exact hzero ▸ hu'.tendsto 0
  have hM : 0 < M := by dsimp [M]; positivity
  have hru : ∀ᶠ w in 𝓝 (0 : ℂ × (Fin n → ℝ)), ‖R (U w)‖ < M := by
    have hx : ∀ᶠ z in 𝓝 (0 : ChartParam n), ‖R z‖ < M :=
      hR.continuousAt.norm.eventually_lt continuousAt_const (by dsimp [M]; linarith)
    exact hu.eventually hx
  obtain ⟨c,hc',hgap⟩ := physical_chart_denominator_gap (n := n) (Nat.succ_pos m) h₀ h₂ hc he
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (hru.and hgap)
  let e := 2*pairCount n
  let C := (2:ℝ)^e*M/c^s
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨δ,C,hδ,hC,(subcritical_profile_integrable hm hsub δ).const_mul C,?_⟩
  intro η him hη y hr hyr
  let r := ‖realTangentMap y‖
  let w := (η,independentAngles y)
  let z := (η,complexTangent (independentAngles y))
  have hw : w ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball,dist_zero_right]
    exact max_lt hη ((independentAngles_norm_le y).trans_lt hyr)
  obtain ⟨hR',hD⟩ := hs hw
  have hden := hD (independentAngles_sum y) him
  rw [independentAngles_quadratic] at hden
  have hd : c*r^2 ≤ ‖D z‖ := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg η)) hc'.le).trans hden
  have hv := vandermonde_upper (realTangentMap y)
  change ‖(planeVandermonde (realTangentMap y) : ℂ)*R z/(D z)^s‖ ≤ C*r^(localExponent n s)
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (planeVandermonde_nonneg _),norm_pow]
  calc
    _ ≤ (2*r)^e*M / (c*r^2)^s := by
      apply div_le_div₀ (mul_nonneg (le_of_lt (pow_pos (by positivity) _)) hM.le)
        (mul_le_mul hv hR'.le (norm_nonneg _) (pow_nonneg (by positivity) _)) (pow_pos (mul_pos hc' (sq_pos_of_pos hr)) _) (pow_le_pow_left₀ (by positivity) hd _)
    _ = _ := by
      have heq : localExponent n s = (e : ℤ) - (2*s : ℕ) := by dsimp [e,localExponent]
      rw [heq,zpow_sub₀ hr.ne',zpow_natCast,zpow_natCast]
      change (2*r)^e*M/(c*r^2)^s = ((2:ℝ)^e*M/c^s)*(r^e/r^(2*s))
      rw [mul_pow (2:ℝ) r e, mul_pow c (r^2) s, pow_mul r 2 s]
      ring

/-- One integrable, energy-independent majorant on the actual independent
angular ball, uniform on the entire upper energy half-disk. -/
def UniformLocalMajorant (m s : ℕ) (G : ℂ → (Fin m → ℝ) → ℂ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ IntegrableOn (fun y => C*localProfile m s y) (localBall m δ) volume ∧
    ∀ {η : ℂ}, 0 ≤ η.im → ‖η‖ < δ → ∀ {y : Fin m → ℝ}, 0 < ‖realTangentMap y‖ → ‖realTangentMap y‖ < δ →
      ‖G η y‖ ≤ C*localProfile m s y

def localLowerTerm {m : ℕ} (σ : Sign) (x q : ℝ) (L : ℂ) (j : ℕ) (η : ℂ) (y : Fin m → ℝ) : ℂ :=
  let z := (η,complexTangent (independentAngles y))
  let B := chartB σ x q L
  let D := chartD σ x q L
  (planeVandermonde (realTangentMap y) : ℂ) * lowerPoleNumerator B D j z / (D z)^j

def localDensityDerivative {m : ℕ} (σ : Sign) (x q : ℝ) (L : ℂ) (j : ℕ) (η : ℂ) (y : Fin m → ℝ) : ℂ :=
  let v := complexTangent (independentAngles y)
  (planeVandermonde (realTangentMap y) : ℂ)*iteratedDeriv j
    (fun a : ℂ => chartB σ x q L (a,v)/chartD σ x q L (a,v)) η

theorem actual_lower_poles_uniform {m j : ℕ} {σ : Sign} {x q ε : ℝ} (hm : 0 < m)
    (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x (m+1) q) (he : 0 < ε)
    (hj : j ≤ criticalOrder (m+1)) : UniformLocalMajorant m j (localLowerTerm σ x q (1+(ε : ℂ)*Complex.I) j) := by
  let L := 1+(ε : ℂ)*Complex.I
  have hB := chartB_analytic (n := m+1) σ L h₀ h₂ hc.1
  have hD := chartD_analytic (n := m+1) σ L h₀ h₂ hc.1
  exact chart_pole_uniform_majorant hm h₀ h₂ hc he (lower_poles_integrable_exponent (by omega) hj)
    _ (poleNumerator_analytic hB hD j).2

theorem actual_full_jet_uniform {m j : ℕ} {σ : Sign} {x q ε : ℝ} (hm : 0 < m)
    (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x (m+1) q) (he : 0 < ε)
    (hsub : -1 < radialExponent (m+1) (j+1)) :
    UniformLocalMajorant m (j+1) (localDensityDerivative σ x q (1+(ε : ℂ)*Complex.I) j) := by
  let L := 1+(ε : ℂ)*Complex.I
  let B := chartB (n := m+1) σ x q L
  let D := chartD (n := m+1) σ x q L
  have hB : AnalyticAt ℂ B 0 := chartB_analytic σ L h₀ h₂ hc.1
  have hD : AnalyticAt ℂ D 0 := chartD_analytic σ L h₀ h₂ hc.1
  obtain ⟨δ,C,hδ,hC,hint,hbd⟩ := chart_pole_uniform_majorant hm h₀ h₂ hc he hsub _ (poleNumerator_analytic hB hD j).1
  let U (w : ℂ × (Fin (m+1) → ℝ)) : ChartParam (m+1) := (w.1,complexTangent w.2)
  have hu : Tendsto U (𝓝 0) (𝓝 0) := by
    have hu' : Continuous U := by unfold U complexTangent; fun_prop
    have hzero : U 0 = 0 := by ext <;> simp [U,complexTangent]
    exact hzero ▸ hu'.tendsto 0
  obtain ⟨c,cp,hgap⟩ := physical_chart_denominator_gap (n := m+1) (Nat.succ_pos m) h₀ h₂ hc he
  obtain ⟨ρ,hρ,hs⟩ := Metric.mem_nhds_iff.mp ((hu.eventually hB.eventually_analyticAt).and
    ((hu.eventually hD.eventually_analyticAt).and hgap))
  have hset : localBall m (min δ ρ) ⊆ localBall m δ := preimage_mono (Metric.ball_subset_ball (min_le_left _ _))
  refine ⟨min δ ρ,C,lt_min hδ hρ,hC,hint.mono_set hset,?_⟩
  intro η hη hηs y hr hyr
  let w := (η,independentAngles y)
  have hw : w ∈ Metric.ball 0 ρ := by
    rw [Metric.mem_ball,dist_zero_right]
    exact max_lt (hηs.trans_le (min_le_right _ _)) (((independentAngles_norm_le y).trans_lt hyr).trans_le (min_le_right _ _))
  obtain ⟨hb',hd',hdgap⟩ := hs hw
  have hpos := hdgap (independentAngles_sum y) hη
  rw [independentAngles_quadratic] at hpos
  have hne : D (U w) ≠ 0 := norm_pos_iff.mp ((mul_pos cp (add_pos_of_nonneg_of_pos (norm_nonneg _) (sq_pos_of_pos hr))).trans_le hpos)
  have hh := energyQuotient_deriv j hb' hd' hne
  have hbd' := hbd hη (hηs.trans_le (min_le_left _ _)) hr (hyr.trans_le (min_le_left _ _))
  unfold localDensityDerivative
  change ‖(planeVandermonde (realTangentMap y) : ℂ)*iteratedDeriv j
    (fun a : ℂ => B (a,(U w).2)/D (a,(U w).2)) (U w).1‖ ≤ C*localProfile m (j+1) y
  rw [hh,← mul_div_assoc]
  exact hbd'

/-- Every higher particle order has an integrable majorant for the top
critical derivative of the smallest particle number, even when it too has
an independent regular collision. The phase does not restrict the order. -/
theorem higher_particle_actual_jet_uniform {m n : ℕ} {σ : Sign} {x q ε : ℝ} (hn : 2 ≤ n) (hN : n < m+1)
    (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x (m+1) q) (he : 0 < ε) :
    UniformLocalMajorant m (criticalOrder n+1) (localDensityDerivative σ x q (1+(ε : ℂ)*Complex.I) (criticalOrder n)) :=
  actual_full_jet_uniform (by omega) h₀ h₂ hc he (higher_orders_integrable_exponent hn hN)

theorem below_critical_actual_jet_uniform {m j : ℕ} {σ : Sign} {x q ε : ℝ} (hm : 0 < m)
    (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x (m+1) q) (he : 0 < ε)
    (hj : j < criticalOrder (m+1)) :
    UniformLocalMajorant m (j+1) (localDensityDerivative σ x q (1+(ε : ℂ)*Complex.I) j) :=
  actual_full_jet_uniform hm h₀ h₂ hc he (lower_poles_integrable_exponent (by omega) (by omega))

end
end LinIsing.ISO
