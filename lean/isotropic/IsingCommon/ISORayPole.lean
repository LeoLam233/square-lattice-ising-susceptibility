import IsingCommon.ISOPole
import Mathlib.Analysis.Asymptotics.Prod

/-! Uniform control of the highest pole on the manuscript's single actual
ray, including the relative angular error and the common complex phase. -/
namespace LinIsing.ISO

noncomputable section
open Filter Set Asymptotics
open scoped Topology BigOperators

def rayChart {n : ℕ} (L : ℂ) (w : ℝ × (Fin n → ℝ)) : ChartParam n :=
  (L^2*(w.1 : ℂ), complexTangent w.2)

def rayModel {n : ℕ} (d h : ℝ) (L : ℂ) (w : ℝ × (Fin n → ℝ)) : ℂ :=
  -Complex.I*L^2*((d*w.1+h*tangentQ w.2 : ℝ) : ℂ)

theorem positive_quadratic_weight {d h t Q : ℝ} (ht : 0 ≤ t) (hQ : 0 ≤ Q) : min d h*(t+Q) ≤ d*t+h*Q := by
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) ht)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hQ)

theorem rayChart_tendsto {n : ℕ} (L : ℂ) : Tendsto (rayChart (n := n) L) (𝓝 0) (𝓝 0) := by
  have h : Continuous (rayChart (n := n) L) := by unfold rayChart complexTangent; fun_prop
  have hz : rayChart (n := n) L 0 = 0 := by ext <;> simp [rayChart,complexTangent]
  exact hz ▸ h.tendsto 0

theorem ray_relative_error {n : ℕ} {σ : Sign} {x q : ℝ} {L : ℂ} (hL : L ≠ 0) (hn : 0 < n)
    (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x n q) :
    let d := (n : ℝ)/Real.sin (boundaryPhase x q)
    let h := -phaseCurvature x q/2
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ w : ℝ × (Fin n → ℝ) in 𝓝 0, 0 < w.1 → (∑ i, w.2 i = 0) →
      ‖chartD σ x q L (rayChart L w) / rayModel d h L w - 1‖ ≤ K*(w.1+‖w.2‖) := by
  let d := (n : ℝ)/Real.sin (boundaryPhase x q)
  let h := -phaseCurvature x q/2
  let a := ‖L^2‖
  let m := min d h
  have ha : 0 < a := norm_pos_iff.mpr (pow_ne_zero _ hL)
  obtain ⟨hd,hh⟩ := collision_quadratic_constants_pos hn h₀ h₂ hc
  have hm : 0 < m := lt_min hd hh
  obtain ⟨C,hC,hErr⟩ := collision_joint_expansion L hn h₀ h₂ hc
  let U (w : ℝ × (Fin n → ℝ)) : ℂ × (Fin n → ℝ) := (L^2*(w.1 : ℂ),w.2)
  have hu : Tendsto U (𝓝 0) (𝓝 0) := by
    have hCont : Continuous U := by unfold U; fun_prop
    have hz : U 0 = 0 := by simp [U]
    exact hz ▸ hCont.tendsto 0
  let K := C*(a^2+a+1)/(a*m)
  have hK : 0 < K := by dsimp [K]; positivity
  have hscale : K*(a*m) = C*(a^2+a+1) := div_mul_cancel₀ _ (mul_pos ha hm).ne'
  refine ⟨K,hK,?_⟩
  filter_upwards [hu.eventually hErr] with w he ht hs
  let t := w.1
  let v := w.2
  let Q := tangentQ v
  let r := ‖v‖
  have hQ : 0 ≤ Q := tangentQ_nonneg v
  have hr : 0 ≤ r := norm_nonneg _
  have ht' : 0 < t := ht
  have htq : 0 < t+Q := add_pos_of_pos_of_nonneg ht hQ
  have htr : 0 ≤ t+r := add_nonneg ht.le hr
  let P := rayModel d h L w
  let D := chartD σ x q L (rayChart L w)
  have hW : 0 < d*t+h*Q := add_pos_of_pos_of_nonneg (mul_pos hd ht') (mul_nonneg hh.le hQ)
  have hp : ‖P‖ = a*(d*t+h*Q) := by
    simp only [P,rayModel,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_pos hW]
  have hlower : a*m*(t+Q) ≤ ‖P‖ := by
    rw [hp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (positive_quadratic_weight (d := d) (h := h) ht.le hQ) ha.le
  have hP : P ≠ 0 := norm_pos_iff.mp ((mul_pos (mul_pos ha hm) htq).trans_le hlower)
  have hE : ‖L^2*(t : ℂ)‖ = a*t := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht']
  have hMain : -Complex.I*((d : ℂ)*(L^2*(t : ℂ))+(h : ℂ)*L^2*(Q : ℂ)) = P := by
    unfold P rayModel
    push_cast
    change _ = -Complex.I * L^2 * ((d : ℂ)*(t : ℂ)+(h : ℂ)*(Q : ℂ))
    ring
  have hnum : ‖D-P‖ ≤ C*((a*t)^2+(a*t)*r+r^3) := by
    have hx := he hs
    change ‖D-(-Complex.I*((d : ℂ)*(L^2*(t : ℂ))+(h : ℂ)*L^2*(Q : ℂ)))‖ ≤
      C*(‖L^2*(t : ℂ)‖^2+‖L^2*(t : ℂ)‖*r+r^3) at hx
    rwa [hMain,hE] at hx
  let W := (t+Q)*(t+r)
  have h₁ : t*t ≤ W := mul_le_mul (le_add_of_nonneg_right hQ) (le_add_of_nonneg_right hr) ht.le htq.le
  have h₂' : t*r ≤ W := mul_le_mul (le_add_of_nonneg_right hQ) (le_add_of_nonneg_left ht.le) hr htq.le
  have h₃ : r^3 ≤ W := calc
    _ = r^2*r := by ring
    _ ≤ Q*r := mul_le_mul_of_nonneg_right (tangent_norm_sq_le v) hr
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left ht.le) (le_add_of_nonneg_left ht.le) hr htq.le
  have hprod : (a*t)^2+(a*t)*r+r^3 ≤ (a^2+a+1)*W := by
    nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg a),mul_le_mul_of_nonneg_left h₂' ha.le]
  change ‖D/P-1‖ ≤ K*(t+r)
  rw [show D/P-1=(D-P)/P by field_simp, norm_div, div_le_iff₀ (norm_pos_iff.mpr hP)]
  calc
    _ ≤ C*((a^2+a+1)*W) := hnum.trans (mul_le_mul_of_nonneg_left hprod hC.le)
    _ = K*(t+r)*(a*m*(t+Q)) := by rw [← mul_assoc, ←hscale]; dsimp [W]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlower (mul_nonneg hK.le htr)

def rayDomain (n : ℕ) : Set (ℝ × (Fin n → ℝ)) := {w | 0 < w.1 ∧ ∑ i, w.2 i = 0}

def rayFilter (n : ℕ) : Filter (ℝ × (Fin n → ℝ)) := 𝓝[rayDomain n] 0

theorem ray_denominator_ratio {n : ℕ} {σ : Sign} {x q : ℝ} {L : ℂ} (hL : L ≠ 0) (hn : 0 < n)
    (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x n q) :
    let d := (n : ℝ)/Real.sin (boundaryPhase x q)
    let h := -phaseCurvature x q/2
    Tendsto (fun w => chartD σ x q L (rayChart L w)/rayModel d h L w) (rayFilter n) (𝓝 1) := by
  obtain ⟨K,_,hK⟩ := ray_relative_error hL hn h₀ h₂ hc
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
  · filter_upwards [hK.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin (s := rayDomain n)] with w h hw
    exact h hw.1 hw.2
  · have hh : Continuous (fun w : ℝ × (Fin n → ℝ) => K*(w.1+‖w.2‖)) := by fun_prop
    exact (show Tendsto (fun w : ℝ × (Fin n → ℝ) => K*(w.1+‖w.2‖)) (𝓝 0) (𝓝 0) from by
      simpa using hh.tendsto 0).mono_left nhdsWithin_le_nhds

def topPoleTerm {n : ℕ} (B D : ChartParam n → ℂ) (k : ℕ) (y : ChartParam n) : ℂ :=
  ((-1 : ℂ)^k*k.factorial*B y*(energyPartial D y)^k)/(D y)^(k+1)

def derivativePhase (n k : ℕ) (L : ℂ) : ℂ :=
  ((-1 : ℂ)^k*k.factorial*commonCenterPhase n L*(-Complex.I)^k)/(-Complex.I*L^2)^(k+1)

theorem derivativePhase_ne_zero (n k : ℕ) {L : ℂ} (hL : L ≠ 0) : derivativePhase n k L ≠ 0 := by
  unfold derivativePhase
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hk)
    (commonCenterPhase_ne_zero hL)) (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)))
    (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (pow_ne_zero _ hL)))

theorem physical_center_energyPartial {n : ℕ} {σ : Sign} {x q : ℝ} (L : ℂ) (hn : 0 < n)
    (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x n q) :
    energyPartial (chartD (n := n) σ x q L) 0 = -Complex.I*((n : ℝ)/Real.sin (boundaryPhase x q) : ℝ) := by
  obtain ⟨p,hp⟩ := chartD_analytic (n := n) σ L h₀ h₂ hc.1
  have hh := energy_taylor_coeff L hp hn h₀ h₂ hc 1
  unfold energyPartial
  rw [hp.fderiv_eq,continuousMultilinearCurryFin1_apply,Fin.snoc_zero,hh]
  push_cast
  ring

/-- The two chart coordinates both have the manuscript's scale t + ‖v‖. -/
private theorem ray_chart_isBigO {n : ℕ} (L : ℂ) :
    rayChart (n := n) L =O[rayFilter n] (fun w => w.1 + ‖w.2‖) := by
  apply IsBigO.of_bound (‖L^2‖+1)
  filter_upwards [self_mem_nhdsWithin (s := rayDomain n)] with w hw
  have ht := hw.1.le
  have hv := norm_nonneg w.2
  have ha := norm_nonneg (L^2)
  rw [rayChart, Prod.norm_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht,
    complexTangent_norm, Real.norm_of_nonneg (add_nonneg ht hv)]
  exact max_le (by nlinarith [mul_nonneg ha hv]) (by nlinarith [mul_nonneg ha (add_nonneg ht hv)])

private theorem analytic_ray_deviation {n : ℕ} (L : ℂ) {F : ChartParam n → ℂ}
    (hF : AnalyticAt ℂ F 0) :
    (fun w => F (rayChart L w) - F 0) =O[rayFilter n] (fun w => w.1 + ‖w.2‖) := by
  have hU : Tendsto (rayChart (n := n) L) (rayFilter n) (𝓝 0) :=
    (rayChart_tendsto L).mono_left nhdsWithin_le_nhds
  have hf : (fun w => F (rayChart L w) - F 0) =O[rayFilter n] rayChart L := by
    simpa only [Function.comp_def, sub_zero] using hF.differentiableAt.isBigO_sub.comp_tendsto hU
  exact hf.trans (ray_chart_isBigO L)

private theorem ray_size_tendsto_zero (n : ℕ) :
    Tendsto (fun w : ℝ × (Fin n → ℝ) => w.1 + ‖w.2‖) (rayFilter n) (𝓝 0) := by
  have hc : Continuous (fun w : ℝ × (Fin n → ℝ) => w.1 + ‖w.2‖) := by fun_prop
  simpa using (hc.tendsto 0).mono_left (show rayFilter n ≤ 𝓝 0 from nhdsWithin_le_nhds)

/-- ISO 446. The physical energy derivative has the stated linear
error jointly for positive ray time and every zero-sum real tangent. -/
theorem physical_energyPartial_ray_rate {n : ℕ} {σ : Sign} {x q : ℝ} (L : ℂ) (hn : 0 < n)
    (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x n q) :
    let d := (n : ℝ)/Real.sin (boundaryPhase x q)
    (fun w => energyPartial (chartD (n := n) σ x q L) (rayChart L w) - (-Complex.I*(d:ℂ)))
      =O[rayFilter n] (fun w => w.1 + ‖w.2‖) := by
  dsimp only
  rw [← physical_center_energyPartial L hn h₀ h₂ hc]
  exact analytic_ray_deviation L (energyPartial_analytic (chartD_analytic σ L h₀ h₂ hc.1))

theorem derivativePhase_formula {n : ℕ} (hn : 0 < n) (k : ℕ) (L : ℂ) :
    derivativePhase n k L =
      ((-1:ℂ)^k*k.factorial*((Complex.I^(n*n))⁻¹*L^(n*n-1))*(-Complex.I)^k) /
        (-Complex.I*L^2)^(k+1) := by
  rw [derivativePhase, commonCenterPhase_formula hn]

/-- ISO 437–455. The true term of pole order k+1, multiplied by the
positive radial weight, has both its stated absolute error and its
relative error with respect to the common phase times b_q*d_q^k. -/
theorem physical_top_pole_rates {n : ℕ} {σ : Sign} {x q : ℝ} {L : ℂ} (hL : L ≠ 0)
    (hn : 0 < n) (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x n q) (k : ℕ) :
    let d := (n : ℝ)/Real.sin (boundaryPhase x q)
    let h := -phaseCurvature x q/2
    let b := centerWeight n (boundaryPhase x q)
    let B := chartB (n := n) σ x q L
    let D := chartD (n := n) σ x q L
    let Z := fun w => topPoleTerm B D k (rayChart L w) * ((d*w.1+h*tangentQ w.2 : ℝ):ℂ)^(k+1)
    let C := derivativePhase n k L * (b:ℂ) * (d:ℂ)^k
    (fun w => Z w-C) =O[rayFilter n] (fun w => w.1+‖w.2‖) ∧
      (fun w => Z w/C-1) =O[rayFilter n] (fun w => w.1+‖w.2‖) := by
  let d := (n : ℝ)/Real.sin (boundaryPhase x q)
  let h := -phaseCurvature x q/2
  let b := centerWeight n (boundaryPhase x q)
  let B := chartB (n := n) σ x q L
  let D := chartD (n := n) σ x q L
  let U := rayChart (n := n) L
  let A := -Complex.I*L^2
  let V := fun w : ℝ × (Fin n → ℝ) => d*w.1+h*tangentQ w.2
  let R := fun w => D (U w)/rayModel d h L w
  let C₀ := (Complex.I^(n*n))⁻¹*L^(n*n-1)
  let C := derivativePhase n k L * (b:ℂ) * (d:ℂ)^k
  let Z := fun w => topPoleTerm B D k (U w)*(V w:ℂ)^(k+1)
  let τ := fun w : ℝ × (Fin n → ℝ) => w.1+‖w.2‖
  let W := fun w => ((B (U w), energyPartial D (U w)), R w)
  let P : (ℂ × ℂ) × ℂ := (((b:ℂ)*C₀, -Complex.I*(d:ℂ)),1)
  let G := fun y : (ℂ × ℂ) × ℂ =>
    ((-1:ℂ)^k*k.factorial*y.1.1*y.1.2^k)/(y.2*A)^(k+1)
  have hA : A ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (pow_ne_zero _ hL)
  have hB0 : B 0 = (b:ℂ)*C₀ := by
    change chartNumerator σ (q:ℂ) L (fun _ => 0) (fun i => chartRoots x q L 0 i) =
      (b:ℂ)*((Complex.I^(n*n))⁻¹*L^(n*n-1))
    rw [← commonCenterPhase_formula hn]
    simpa only [chartRoots, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, add_zero, b] using
      (every_collision_center h₀ h₂ hc L).2
  have hBrate : (fun w => B (U w)-(b:ℂ)*C₀) =O[rayFilter n] τ := by
    rw [← hB0]
    exact analytic_ray_deviation L (chartB_analytic σ L h₀ h₂ hc.1)
  have hErate : (fun w => energyPartial D (U w)-(-Complex.I*(d:ℂ))) =O[rayFilter n] τ :=
    physical_energyPartial_ray_rate L hn h₀ h₂ hc
  have hRrate : (fun w => R w-1) =O[rayFilter n] τ := by
    obtain ⟨K, _, hK⟩ := ray_relative_error hL hn h₀ h₂ hc
    apply IsBigO.of_bound K
    filter_upwards [hK.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin (s := rayDomain n)]
      with w hbound hw
    rw [Real.norm_of_nonneg (add_nonneg hw.1.le (norm_nonneg w.2) : 0 ≤ τ w)]
    exact hbound hw.1 hw.2
  have hWrate : (fun w => W w-P) =O[rayFilter n] τ := (hBrate.prod_left hErate).prod_left hRrate
  have hBE : Tendsto (fun w => (B (U w), energyPartial D (U w))) (rayFilter n)
      (𝓝 ((b:ℂ)*C₀, -Complex.I*(d:ℂ))) :=
    tendsto_sub_nhds_zero_iff.mp ((hBrate.prod_left hErate).trans_tendsto (ray_size_tendsto_zero n))
  have hW : Tendsto W (rayFilter n) (𝓝 P) :=
    hBE.prodMk_nhds (ray_denominator_ratio hL hn h₀ h₂ hc)
  have hG : AnalyticAt ℂ G P := by
    have h₁ : AnalyticAt ℂ (fun y : (ℂ × ℂ) × ℂ => y.1.1) P := analyticAt_fst.comp analyticAt_fst
    have h₂' : AnalyticAt ℂ (fun y : (ℂ × ℂ) × ℂ => y.1.2) P := analyticAt_snd.comp analyticAt_fst
    exact ((analyticAt_const.mul h₁).mul (h₂'.pow k)).div
      ((analyticAt_snd.mul analyticAt_const).pow _) (by simpa only [P, one_mul] using pow_ne_zero (k+1) hA)
  have hbase : G P = C := by
    dsimp only [G, P, C, C₀, A]
    rw [derivativePhase_formula hn, one_mul, mul_pow]
    ring
  have hrep : ∀ᶠ w in rayFilter n, G (W w) = Z w := by
    filter_upwards [self_mem_nhdsWithin (s := rayDomain n) (a := 0)] with w hw
    obtain ⟨hd,hh⟩ := collision_quadratic_constants_pos hn h₀ h₂ hc
    have hv : 0 < V w := add_pos_of_pos_of_nonneg (mul_pos hd hw.1) (mul_nonneg hh.le (tangentQ_nonneg _))
    have hv' : (V w:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    have he : D (U w)/(A*(V w:ℂ))*A = D (U w)/(V w:ℂ) := by field_simp
    change ((-1:ℂ)^k*k.factorial*B (U w)*(energyPartial D (U w))^k) /
      (D (U w)/(A*(V w:ℂ))*A)^(k+1) = topPoleTerm B D k (U w)*(V w:ℂ)^(k+1)
    rw [he, div_pow, div_div_eq_mul_div]
    unfold topPoleTerm
    ring
  have H : (fun w => Z w-C) =O[rayFilter n] τ := by
    apply ((hG.differentiableAt.isBigO_sub.comp_tendsto hW).trans hWrate).congr' _ EventuallyEq.rfl
    filter_upwards [hrep] with w hw
    exact congrArg₂ (· - ·) hw hbase
  obtain ⟨hd,_⟩ := collision_quadratic_constants_pos hn h₀ h₂ hc
  have hb := (every_collision_center h₀ h₂ hc L).1
  have hC : C ≠ 0 := mul_ne_zero
    (mul_ne_zero (derivativePhase_ne_zero n k hL) (by exact_mod_cast hb.ne')) (pow_ne_zero _ (by exact_mod_cast hd.ne'))
  refine ⟨H, (H.const_mul_left C⁻¹).congr ?_ (fun _ => rfl)⟩
  intro w
  change C⁻¹*(Z w-C)=Z w/C-1
  field_simp [hC]

/-- The physical radial coordinate is r=√(Σvᵢ²). The stronger sup-norm
estimates imply both of the original O(t+r) estimates. -/
theorem physical_top_pole_radial_rates {n : ℕ} {σ : Sign} {x q : ℝ} {L : ℂ} (hL : L ≠ 0)
    (hn : 0 < n) (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x n q) (k : ℕ) :
    let d := (n : ℝ)/Real.sin (boundaryPhase x q)
    let h := -phaseCurvature x q/2
    let b := centerWeight n (boundaryPhase x q)
    let B := chartB (n := n) σ x q L
    let D := chartD (n := n) σ x q L
    let Z := fun w => topPoleTerm B D k (rayChart L w) * ((d*w.1+h*tangentQ w.2 : ℝ):ℂ)^(k+1)
    let C := derivativePhase n k L * (b:ℂ) * (d:ℂ)^k
    let τ := fun w : ℝ × (Fin n → ℝ) => w.1+Real.sqrt (tangentQ w.2)
    (fun w => energyPartial D (rayChart L w) - (-Complex.I*(d:ℂ))) =O[rayFilter n] τ ∧
      (fun w => Z w-C) =O[rayFilter n] τ ∧ (fun w => Z w/C-1) =O[rayFilter n] τ := by
  have hsize : (fun w : ℝ × (Fin n → ℝ) => w.1+‖w.2‖) =O[rayFilter n]
      (fun w => w.1+Real.sqrt (tangentQ w.2)) := by
    apply IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin (s := rayDomain n)] with w hw
    have h := (Real.le_sqrt (norm_nonneg w.2) (tangentQ_nonneg w.2)).mpr (tangent_norm_sq_le _)
    simpa only [one_mul, Real.norm_of_nonneg (add_nonneg hw.1.le (norm_nonneg w.2)),
      Real.norm_of_nonneg (add_nonneg hw.1.le (Real.sqrt_nonneg _))] using add_le_add_right h w.1
  have H := physical_top_pole_rates hL hn h₀ h₂ hc k
  exact ⟨(physical_energyPartial_ray_rate L hn h₀ h₂ hc).trans hsize, H.1.trans hsize, H.2.trans hsize⟩

/-- After multiplication by the positive radial weight, the exact top pole
converges jointly on the same tilted ray to the chart-independent complex
phase times positive weight b_q*d_q^k. -/
theorem physical_top_pole_limit {n : ℕ} {σ : Sign} {x q : ℝ} {L : ℂ} (hL : L ≠ 0) (hn : 0 < n)
    (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x n q) (k : ℕ) :
    let d := (n : ℝ)/Real.sin (boundaryPhase x q)
    let h := -phaseCurvature x q/2
    let b := centerWeight n (boundaryPhase x q)
    let B := chartB (n := n) σ x q L
    let D := chartD (n := n) σ x q L
    Tendsto (fun w : ℝ × (Fin n → ℝ) => topPoleTerm B D k (rayChart L w) *
      ((d*w.1+h*tangentQ w.2 : ℝ) : ℂ)^(k+1)) (rayFilter n) (𝓝 (derivativePhase n k L * (b : ℂ)*(d : ℂ)^k)) := by
  have hτ : Tendsto (fun w : ℝ × (Fin n → ℝ) => w.1+Real.sqrt (tangentQ w.2)) (rayFilter n) (𝓝 0) := by
    have h : Continuous (fun w : ℝ × (Fin n → ℝ) => w.1+Real.sqrt (tangentQ w.2)) := by
      unfold tangentQ
      fun_prop
    simpa [tangentQ] using (h.tendsto 0).mono_left (show rayFilter n ≤ 𝓝 0 from nhdsWithin_le_nhds)
  exact tendsto_sub_nhds_zero_iff.mp ((physical_top_pole_radial_rates hL hn h₀ h₂ hc k).2.1.trans_tendsto hτ)

def phaseRotation (ω : ℂ) : ℂ := starRingEnd ℂ ω / (‖ω‖ : ℂ)

theorem phaseRotation_mul {ω : ℂ} (hω : ω ≠ 0) : phaseRotation ω * ω = (‖ω‖ : ℂ) := by
  have hn : (‖ω‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hω)
  unfold phaseRotation
  rw [div_mul_eq_mul_div, Complex.conj_mul']
  field_simp

/-- The same rotation, independent of the collision angle, makes every
localized highest derivative term positively divergent with a uniform
pointwise lower bound throughout a small positive-ray tangent neighborhood. -/
theorem rotated_top_pole_lower {n : ℕ} {σ : Sign} {x q : ℝ} {L : ℂ} (hL : L ≠ 0) (hn : 0 < n)
    (h₀ : 0 < x) (h₂ : x < 2) (hc : isCollision σ x n q) (k : ℕ) :
    let B := chartB (n := n) σ x q L
    let D := chartD (n := n) σ x q L
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ w in rayFilter n,
      c/(w.1+tangentQ w.2)^(k+1) ≤ (phaseRotation (derivativePhase n k L) * topPoleTerm B D k (rayChart L w)).re := by
  let d := (n : ℝ)/Real.sin (boundaryPhase x q)
  let h := -phaseCurvature x q/2
  let b := centerWeight n (boundaryPhase x q)
  let ω := derivativePhase n k L
  let B := chartB (n := n) σ x q L
  let D := chartD (n := n) σ x q L
  let T (w : ℝ × (Fin n → ℝ)) := topPoleTerm B D k (rayChart L w)
  let V (w : ℝ × (Fin n → ℝ)) := d*w.1+h*tangentQ w.2
  let S := ‖ω‖*b*d^k
  let M := max d h
  have hω : ω ≠ 0 := derivativePhase_ne_zero n k hL
  obtain ⟨hd,hh⟩ := collision_quadratic_constants_pos hn h₀ h₂ hc
  have hb : 0 < b := (every_collision_center h₀ h₂ hc L).1
  have hM : 0 < M := hd.trans_le (le_max_left _ _)
  have hS : 0 < S := mul_pos (mul_pos (norm_pos_iff.mpr hω) hb) (pow_pos hd k)
  have hl := physical_top_pole_limit hL hn h₀ h₂ hc k
  have hrot : phaseRotation ω * (ω*(b : ℂ)*(d : ℂ)^k) = (S : ℂ) := by
    rw [← mul_assoc, ← mul_assoc, phaseRotation_mul hω]
    push_cast [S]
    ring
  have hr : Tendsto (fun w => (phaseRotation ω*(T w*(V w : ℂ)^(k+1))).re) (rayFilter n) (𝓝 S) := by
    have hh' := Complex.continuous_re.continuousAt.tendsto.comp (hl.const_mul (phaseRotation ω))
    change Tendsto _ _ (𝓝 (phaseRotation ω * (ω*(b : ℂ)*(d : ℂ)^k)).re) at hh'
    simpa only [hrot,Complex.ofReal_re,Function.comp_def] using hh'
  have half := hr.eventually_const_lt (show S/2 < S by linarith)
  refine ⟨(S/2)/M^(k+1), div_pos (by positivity) (pow_pos hM _), ?_⟩
  filter_upwards [half,self_mem_nhdsWithin (s := rayDomain n) (a := 0)] with w hlow hw
  have hQ := tangentQ_nonneg w.2
  have ht : 0 < w.1 := hw.1
  have htq : 0 < w.1+tangentQ w.2 := add_pos_of_pos_of_nonneg ht hQ
  have hV : 0 < V w := add_pos_of_pos_of_nonneg (mul_pos hd ht) (mul_nonneg hh.le hQ)
  have hVle : V w ≤ M*(w.1+tangentQ w.2) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ)
  have hreal : (phaseRotation ω*(T w*(V w : ℂ)^(k+1))).re =
      (phaseRotation ω*T w).re * V w^(k+1) := by
    rw [← mul_assoc,← Complex.ofReal_pow]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [hreal] at hlow
  have hrpos : 0 < (phaseRotation ω*T w).re := pos_of_mul_pos_left (lt_trans (by positivity : 0 < S/2) hlow) (pow_nonneg hV.le _)
  change S/2/M^(k+1)/(w.1+tangentQ w.2)^(k+1) ≤ (phaseRotation ω*T w).re
  rw [div_div,← mul_pow, div_le_iff₀ (pow_pos (mul_pos hM htq) _)]
  exact hlow.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV.le hVle _) hrpos.le)

end
end LinIsing.ISO
