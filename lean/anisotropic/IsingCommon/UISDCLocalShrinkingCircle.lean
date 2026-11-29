module

public import IsingCommon.UISDCLocalTransportCoefficients
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! The truncation A_{≤j} is tested on circles of literal radius
d log(j)/(j T M), with d=1−ε. Cauchy's estimate is applied to the
actual analytic function on each of these circles. -/
@[expose] public section

namespace LinIsing.UISDC.Negative.Transport
noncomputable section
open Filter Set Metric
open scoped Topology BigOperators ENNReal

def truncation (a : ℕ→ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (j+1), a m*z^m

theorem truncation_analytic (a : ℕ→ℂ) (j : ℕ) (z : ℂ) :
    AnalyticAt ℂ (truncation a j) z := by
  unfold truncation
  fun_prop

theorem truncation_taylor (a : ℕ→ℂ) (j k : ℕ) (hk : k≤j) :
    analyticTaylorCoefficient (truncation a j) k=a k := by
  unfold analyticTaylorCoefficient truncation
  rw [iteratedDeriv_fun_sum (fun m _=>((analyticAt_const.mul (analyticAt_id.pow m)).contDiffAt)),
    Finset.sum_div]
  simp only [iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single k]
  · simp [Nat.factorial_ne_zero]
  · intro m _ hm
    simp [Ne.symm hm]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim

theorem truncated_product_coefficient (a : ℕ→ℂ) {g : ℂ→ℂ} (hg : AnalyticAt ℂ g 0) (j : ℕ) :
    cauchyProduct a (analyticTaylorCoefficient g) j=
      analyticTaylorCoefficient (fun z=>truncation a j z*g z) j := by
  rw [← cauchyProduct_analyticTaylorCoefficient (truncation_analytic a j 0) hg,
    cauchyProduct_eq_sum,cauchyProduct_eq_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [truncation_taylor a j m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]

theorem truncated_compose_coefficient (a : ℕ→ℂ) {ψ : ℂ→ℂ} (hψ : AnalyticAt ℂ ψ 0)
    (hψ₀ : ψ 0=0) (j : ℕ) :
    composeCoefficients a (analyticTaylorCoefficient ψ) j=
      analyticTaylorCoefficient ((truncation a j) ∘ ψ) j := by
  rw [← composeCoefficients_analytic (truncation_analytic a j 0) hψ hψ₀,
    composeCoefficients_formula,composeCoefficients_formula]
  apply Finset.sum_congr rfl
  intro s _
  rw [truncation_taylor a j s.length s.length_le]

def shrinkingRadius (j : ℕ) (T d M : ℝ) : ℝ := d*indicatorWeight j/(T*M)

theorem shrinking_radius_tendsto (T d M : ℝ) :
    Tendsto (fun j=>shrinkingRadius j T d M) atTop (𝓝 0) := by
  simpa only [shrinkingRadius,mul_zero,zero_div] using
    (indicatorWeight_tendsto_zero.const_mul d).div_const (T*M)

theorem truncation_disk_bound (a : ℕ→ℂ) {K T d : ℝ} (hK : 0≤K) (hT : K<T)
    (hd : 0<d) (hd₁ : d<1) (hI : logarithmicIndicator a≤ENNReal.ofReal K) :
    ∃ C>0,∀ᶠ j in atTop,∀ z : ℂ,‖z‖≤d*indicatorWeight j/T → ‖truncation a j z‖≤C := by
  obtain ⟨C,hC,henv⟩ := coefficient_initial_segment_envelope a hK hT hI
  have hT₀ : 0<T := hK.trans_lt hT
  refine ⟨C*(1-d)⁻¹,mul_pos hC (inv_pos.mpr (sub_pos.mpr hd₁)),?_⟩
  filter_upwards [henv,eventually_ge_atTop (2:ℕ)] with j hj hj₂
  have hw : 0 < indicatorWeight j := indicatorWeight_pos (by omega)
  intro z hz
  have hratio : T/indicatorWeight j*‖z‖≤d := by
    calc
      _ ≤ T/indicatorWeight j*(d*indicatorWeight j/T) :=
        mul_le_mul_of_nonneg_left hz (div_nonneg hT₀.le hw.le)
      _ = d := by field_simp
  have term (m : ℕ) (hm : m∈Finset.range (j+1)) : ‖a m*z^m‖≤C*d^m := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ (C*(T/indicatorWeight j)^m)*‖z‖^m :=
        mul_le_mul_of_nonneg_right (hj m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))) (by positivity)
      _ = C*(T/indicatorWeight j*‖z‖)^m := by rw [mul_pow,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) hC.le
  have geom : ∑ m ∈ Finset.range (j+1),d^m≤(1-d)⁻¹ :=
    sum_le_hasSum _ (fun m _=>pow_nonneg hd.le m) (hasSum_geometric_of_lt_one hd.le hd₁)
  calc
    _ ≤ ∑ m ∈ Finset.range (j+1),‖a m*z^m‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range (j+1),C*d^m := Finset.sum_le_sum term
    _ = C*(∑ m ∈ Finset.range (j+1),d^m) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left geom hC.le

theorem coefficient_on_shrinking_disk {b : ℕ→ℂ} {G : ℕ→ℂ→ℂ} {T d M C : ℝ}
    (hT : 0<T) (hd : 0<d) (hM : 0<M) (hC : 0<C)
    (H : ∀ᶠ j in atTop, b j=analyticTaylorCoefficient (G j) j ∧
      AnalyticOnNhd ℂ (G j) (closedBall 0 (shrinkingRadius j T d M)) ∧
      ∀ z∈closedBall 0 (shrinkingRadius j T d M),‖G j z‖≤C) :
    logarithmicIndicator b≤ENNReal.ofReal (T*M/d) := by
  have bound : ∀ᶠ j in atTop,weightedRoot b j≤T*M/d*C^((j:ℝ)⁻¹) := by
    filter_upwards [H,eventually_ge_atTop (2:ℕ)] with j h hj
    obtain ⟨hb,ha,hg⟩ := h
    have hw : 0 < indicatorWeight j := indicatorWeight_pos (by omega)
    let r := shrinkingRadius j T d M
    have hr : 0<r := div_pos (mul_pos hd hw) (mul_pos hT hM)
    have hcl : DiffContOnCl ℂ (G j) (ball 0 r) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hr.ne']
      exact ha.differentiableOn
    have cauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (f:=G j) (c:=0) j hr (C:=C) hcl (fun z hz=>hg z (sphere_subset_closedBall hz))
    have hfac : (0:ℝ)<j.factorial := by exact_mod_cast j.factorial_pos
    have hcoef : ‖b j‖≤r⁻¹^j*C := by
      rw [hb,analyticTaylorCoefficient,norm_div,Complex.norm_natCast]
      apply (div_le_div_of_nonneg_right cauchy hfac.le).trans_eq
      rw [inv_pow]
      field_simp
    have hi : (j:ℝ)⁻¹≥0 := by positivity
    have hjne : j≠0 := by omega
    have hscalar : indicatorWeight j*r⁻¹=T*M/d := by
      dsimp only [r,shrinkingRadius];field_simp
    calc
      _ ≤ indicatorWeight j*(r⁻¹^j*C)^((j:ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hcoef hi) hw.le
      _ = _ := by rw [Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hr.le) _) hC.le,
          Real.pow_rpow_inv_natCast (inv_nonneg.mpr hr.le) hjne,← mul_assoc,hscalar]
  have hinv : Tendsto (fun j : ℕ=>(j:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hcp : Tendsto (fun j : ℕ=>C^((j:ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Real.rpow_zero] using
      (Real.continuousAt_const_rpow hC.ne').tendsto.comp hinv
  have hlim : Tendsto (fun j : ℕ=>ENNReal.ofReal (T*M/d*C^((j:ℝ)⁻¹))) atTop
      (𝓝 (ENNReal.ofReal (T*M/d))) := by
    simpa only [Function.comp_def,mul_one] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hcp.const_mul (T*M/d))
  calc
    logarithmicIndicator b≤limsup (fun j : ℕ=>ENNReal.ofReal (T*M/d*C^((j:ℝ)⁻¹))) atTop :=
      limsup_le_limsup (bound.mono fun _ q=>ENNReal.ofReal_le_ofReal q)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = _ := hlim.limsup_eq

theorem decreasing_parameter {Q : ℝ≥0∞} {A K : ℝ} (H : ∀ S>K,Q≤ENNReal.ofReal (A*S)) :
    Q≤ENNReal.ofReal (A*K) := by
  have hs : Tendsto (fun m : ℕ=>(m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n=>le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have he := tendsto_inv_atTop_zero.comp hs
  have hlim : Tendsto (fun m : ℕ=>ENNReal.ofReal (A*(K+((m:ℝ)+1)⁻¹))) atTop
      (𝓝 (ENNReal.ofReal (A*K))) := by
    simpa only [Function.comp_def,add_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((he.const_add K).const_mul A)
  exact ge_of_tendsto hlim (Eventually.of_forall fun n=>H _ (lt_add_of_pos_right _ (by positivity)))

theorem product_upper (a : ℕ→ℂ) {g : ℂ→ℂ} (hg : AnalyticAt ℂ g 0)
    {K : ℝ} (hK : 0≤K) (hI : logarithmicIndicator a≤ENNReal.ofReal K) :
    logarithmicIndicator (cauchyProduct a (analyticTaylorCoefficient g))≤ENNReal.ofReal K := by
  rw [← one_mul K]
  apply decreasing_parameter
  intro S hS
  let T := (K+S)/2
  let d := T/S
  have hT : K<T := by dsimp [T];linarith
  have hT₁ : T<S := by dsimp [T];linarith
  have hT₀ := hK.trans_lt hT
  have hS₀ := hK.trans_lt hS
  have hd : 0<d := div_pos hT₀ hS₀
  have hd₁ : d<1 := (div_lt_one hS₀).mpr hT₁
  obtain ⟨C,hC,H⟩ := truncation_disk_bound a hK hT hd hd₁ hI
  let V := ‖g 0‖+1
  have hV : 0<V := by dsimp [V];positivity
  have hbd := hg.continuousAt.norm.eventually (gt_mem_nhds (show ‖g 0‖<V by dsimp [V];linarith))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hg.eventually_analyticAt.and hbd)
  have Hdisk : ∀ᶠ j in atTop,shrinkingRadius j T d 1<r :=
    (shrinking_radius_tendsto T d 1).eventually (gt_mem_nhds hr)
  have hres := coefficient_on_shrinking_disk (b:=cauchyProduct a (analyticTaylorCoefficient g))
    (G:=fun j z=>truncation a j z*g z) hT₀ hd zero_lt_one (mul_pos hC hV) (by
      filter_upwards [H,Hdisk] with j hKj hj
      have hzball (z : ℂ) (hz : z∈closedBall 0 (shrinkingRadius j T d 1)) : z∈ball 0 r :=
        closedBall_subset_ball hj hz
      refine ⟨truncated_product_coefficient a hg j,fun z hz=>(truncation_analytic a j z).mul
        ((hball (hzball z hz)).1),?_⟩
      intro z hz
      rw [norm_mul]
      have hrz : ‖z‖≤d*indicatorWeight j/T := by
        simpa only [shrinkingRadius,mul_one] using (mem_closedBall_zero_iff.mp hz)
      exact mul_le_mul (hKj z hrz) (hball (hzball z hz)).2.le (norm_nonneg _) hC.le)
  have eq : T*1/d=1*S := by dsimp only [d];field_simp
  rwa [eq] at hres

theorem coordinate_upper (a : ℕ→ℂ) {ψ : ℂ→ℂ} (hψ : AnalyticAt ℂ ψ 0)
    (hψ₀ : ψ 0=0) {K : ℝ} (hK : 0≤K) (hI : logarithmicIndicator a≤ENNReal.ofReal K) :
    logarithmicIndicator (composeCoefficients a (analyticTaylorCoefficient ψ))≤
      ENNReal.ofReal (‖deriv ψ 0‖*K) := by
  rw [mul_comm ‖deriv ψ 0‖ K]
  apply decreasing_parameter
  intro M hM
  rw [mul_comm K M]
  apply decreasing_parameter
  intro S hS
  let T := (K+S)/2
  let d := T/S
  have hT : K<T := by dsimp [T];linarith
  have hT₁ : T<S := by dsimp [T];linarith
  have hT₀ := hK.trans_lt hT
  have hS₀ := hK.trans_lt hS
  have hM₀ := (norm_nonneg _).trans_lt hM
  have hd : 0<d := div_pos hT₀ hS₀
  have hd₁ : d<1 := (div_lt_one hS₀).mpr hT₁
  obtain ⟨C,hC,H⟩ := truncation_disk_bound a hK hT hd hd₁ hI
  obtain ⟨r,hr,ha,hlin⟩ := analytic_coordinate_local_bound hψ hψ₀ hM
  have Hdisk : ∀ᶠ j in atTop,shrinkingRadius j T d M<r :=
    (shrinking_radius_tendsto T d M).eventually (gt_mem_nhds hr)
  have hres := coefficient_on_shrinking_disk (b:=composeCoefficients a (analyticTaylorCoefficient ψ))
    (G:=fun j=>truncation a j ∘ ψ) hT₀ hd hM₀ hC (by
      filter_upwards [H,Hdisk] with j hKj hj
      have incl : closedBall (0:ℂ) (shrinkingRadius j T d M)⊆closedBall 0 r := closedBall_subset_closedBall hj.le
      refine ⟨truncated_compose_coefficient a hψ hψ₀ j,fun z hz=>
        (truncation_analytic a j (ψ z)).comp (ha z (incl hz)),?_⟩
      intro z hz
      apply hKj
      calc
        ‖ψ z‖≤M*‖z‖ := hlin z (incl hz)
        _ ≤ M*shrinkingRadius j T d M := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hM₀.le
        _ = d*indicatorWeight j/T := by dsimp only [shrinkingRadius];field_simp)
  have eq : T*M/d=M*S := by dsimp only [d];field_simp
  rwa [eq] at hres

end
end LinIsing.UISDC.Negative.Transport
