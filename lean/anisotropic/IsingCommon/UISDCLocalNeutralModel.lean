import IsingCommon.UISDCLocalBetaModelCoefficient
import IsingCommon.UISDCLocalSeriesCost
import IsingCommon.UISDCLocalNegativeBranch
import IsingCommon.UISDCLocalCoefficientStirling
import IsingCommon.UISDCLocalUniformMiddle
import IsingCommon.UISDCLocalResonantOrder
import IsingCommon.UISDCLocalNonzeroModel

/-! The three replacements in the manuscript's positive M0 preserve the
constant, branch modulus and normalization of the full complex model. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex
open scoped Topology BigOperators

def neutralTau (n : ℕ) := Real.pi^2/(2*(n:ℝ)^2)

def commonModelAmplitude (n j : ℕ) (u b h t : ℝ) :=
  modelScale n u*b^(alpha n-1/2)*h^(-alpha n)*t^(alpha n-(j:ℝ)-1)*
    (Real.Gamma ((j:ℝ)+1-alpha n)/Real.Gamma ((j:ℝ)+1))

def neutralModel {s : ℕ} (F : Family s) (η : Fin s→ℂ) (n j : ℕ) :=
  commonModelAmplitude n j (Real.sin (phase F)) ‖F.chart 0 η‖ 1 (neutralTau n)

theorem chosen_power_modulus (sheet : ℤ) {b : ℂ} (hb : b≠0) (a : ℝ) :
    ‖cexp ((a:ℂ)*chosenLog sheet b)‖=‖b‖^a := by
  have hlog : (chosenLog sheet b).re=Real.log ‖b‖ := by
    calc
      _=Real.log ‖cexp (chosenLog sheet b)‖ := by rw [Complex.norm_exp,Real.log_exp]
      _=Real.log ‖b‖ := by rw [exp_chosenLog sheet hb]
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    hlog,Real.rpow_def_of_pos (norm_pos_iff.mpr hb),mul_comm]

theorem full_model_amplitude {s : ℕ} {F : Family s} (hF : Admissible F)
    (η : Fin s→ℂ) {n : ℕ} (hn : 0<n) (j : ℕ) (hj : alpha n<(j:ℝ)+1)
    (hB : F.chart (tau n:ℂ) η≠0) :
    ‖model F η n j‖=commonModelAmplitude n j (Real.sin (phase F)) ‖F.chart (tau n:ℂ) η‖
      ‖modelH F η n‖ (tau n) := by
  have ht : 0<tau n := IsingBulk.Anisotropic.NegativeDominance.tau_pos n hn
  have hp : 0<factorialProduct n := Finset.prod_pos (fun _ _=>div_pos (by positivity) (by positivity))
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  have hgs := Real.Gamma_pos_of_pos (sub_pos.mpr hj)
  have hgj := Real.Gamma_pos_of_pos (by positivity : 0<(j:ℝ)+1)
  have hs := admissible_sine_pos hF
  unfold model commonModelAmplitude modelScale
  rw [show (-(alpha n:ℂ))=((-alpha n:ℝ):ℂ) by exact (Complex.ofReal_neg _).symm]
  simp (disch := positivity) only [norm_mul,norm_div,norm_neg,chosen_power_modulus _ hB,
    Complex.norm_cpow_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos]
  ring

theorem model_amplitude_positive {n j : ℕ} (hn : 0<n) (hj : alpha n<(j:ℝ)+1)
    {u b h t : ℝ} (hu : 0<u) (hb : 0<b) (hh : 0<h) (ht : 0<t) :
    0<commonModelAmplitude n j u b h t := by
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  have hP : 0<factorialProduct n := Finset.prod_pos (fun _ _=>div_pos (by positivity) (by positivity))
  have H := Real.Gamma_pos_of_pos (sub_pos.mpr hj)
  have H' := Real.Gamma_pos_of_pos (by positivity : 0<(j:ℝ)+1)
  unfold commonModelAmplitude modelScale
  positivity

theorem neutral_log_difference {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) {n : ℕ} (hn : 0<n) (j : ℕ) (hj : alpha n<(j:ℝ)+1)
    (hB : F.chart (tau n:ℂ) η≠0) (hH : modelH F η n≠0) :
    Real.log (neutralModel F η n j / ‖model F η n j‖)=
      -(alpha n-1/2)*(Real.log ‖F.chart (tau n:ℂ) η‖-Real.log ‖F.chart 0 η‖)+
        alpha n*Real.log ‖modelH F η n‖+
        (alpha n-(j:ℝ)-1)*(Real.log (neutralTau n)-Real.log (tau n)) := by
  let u := Real.sin (phase F)
  have hu : 0<u := admissible_sine_pos hF
  have hb₀ : 0<‖F.chart 0 η‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (admissible_chart_slit hF hη))
  have hb₁ := norm_pos_iff.mpr hB
  have hh := norm_pos_iff.mpr hH
  have ht : 0<tau n := IsingBulk.Anisotropic.NegativeDominance.tau_pos n hn
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  have ht₀ : 0<neutralTau n := by unfold neutralTau;positivity
  have hP : 0<factorialProduct n := Finset.prod_pos (fun _ _=>div_pos (by positivity) (by positivity))
  have hs : 0<modelScale n u := by unfold modelScale;positivity
  have hg : 0<Real.Gamma ((j:ℝ)+1-alpha n)/Real.Gamma ((j:ℝ)+1) :=
    div_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hj)) (Real.Gamma_pos_of_pos (by positivity))
  rw [full_model_amplitude hF η hn j hj hB]
  unfold neutralModel commonModelAmplitude
  change Real.log ((modelScale n u*_*_*_*_)/(modelScale n u*_*_*_*_))=_
  simp (disch := positivity) only [Real.log_div,Real.log_mul,Real.log_rpow,Real.log_one,Real.one_rpow,add_zero]
  ring

theorem neutral_tau_log {n : ℕ} (hn : 0<n) :
    Real.log (neutralTau n)=Real.log (Real.pi^2/2)-2*Real.log (n:ℝ) := by
  have hN : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have h2 : (2:ℝ)≠0 := by norm_num
  calc
    Real.log (neutralTau n) = Real.log (Real.pi^2) - (Real.log 2 + 2*Real.log (n:ℝ)) := by
      unfold neutralTau
      rw [Real.log_div (pow_ne_zero _ Real.pi_ne_zero) (mul_ne_zero h2 (pow_ne_zero 2 hN)),
        Real.log_mul h2 (pow_ne_zero 2 hN),Real.log_pow (n:ℝ) 2]
      norm_num
    _ = _ := by rw [Real.log_div (pow_ne_zero _ Real.pi_ne_zero) h2];ring

theorem neutral_model_log_cost {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) : ∃ C>0,∀ᶠ n : ℕ in atTop,∀ j : ℕ,alpha n<(j:ℝ)+1 →
      |Real.log (neutralModel F η n j/‖model F η n j‖)|≤C*(1+(j:ℝ)/(n:ℝ)^2) := by
  let B := fun t : ℂ=>F.chart t η
  let φ := phase F
  have hB := admissible_chart_analytic hF hη
  have hz : B 0≠0 := Complex.slitPlane_ne_zero (admissible_chart_slit hF hη)
  obtain ⟨g,h,t,⟨hg,hg₀⟩,⟨hh,hh₀⟩,⟨ht,ht₀⟩,he⟩ := WindingSeries.actual_correction_series B φ hB hz
  obtain ⟨A,hA,hg⟩ := WindingSeries.linear_bound_at_inverse_squares hg hg₀
  obtain ⟨H,hH,hh⟩ := WindingSeries.linear_bound_at_inverse_squares hh hh₀
  obtain ⟨T,hT,ht⟩ := WindingSeries.linear_bound_at_inverse_squares ht ht₀
  have hbn := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.eventually (hB.continuousAt.eventually_ne hz)
  have hhn := IsingBulk.Anisotropic.NegativeDominance.hessianFactor_eventually_nonzero B φ hB
  refine ⟨A+H+T,by positivity,?_⟩
  filter_upwards [he,hg,hh,ht,hbn,hhn,eventually_ge_atTop (2:ℕ)] with n he h₁ h₂ h₃ hbn hhn hn
  let N : ℝ := n
  have hN : 2≤N := by dsimp only [N];exact_mod_cast hn
  have hN' : 0<N := by linarith
  have hsq : 4≤N^2 := by nlinarith only [hN,sq_nonneg (N-2)]
  have ha : 1≤alpha n := by change 1≤(N^2-1)/2;linarith only [hsq]
  have ha' : alpha n≤N^2 := by change (N^2-1)/2≤N^2;linarith only [hsq]
  rw [he.1] at h₁
  rw [he.2.1] at h₂
  rw [he.2.2] at h₃
  have hτ : Real.log (neutralTau n)-Real.log (tau n)= -Real.log (2*N^2*tau n/Real.pi^2) := by
    rw [neutral_tau_log (by omega : 0<n)]
    exact WindingSeries.tau_normalization_log n (by omega)
  intro j hj
  let J : ℝ := j
  have hJ := (show 0≤J from Nat.cast_nonneg j)
  have h₄ : |(alpha n-1/2)*(Real.log ‖B (tau n:ℂ)‖-Real.log ‖B 0‖)|≤A := by
    rw [abs_mul,abs_of_nonneg (by linarith only [ha] : 0≤alpha n-1/2)]
    exact (mul_le_mul (by linarith only [ha'] : alpha n-1/2≤N^2) h₁ (abs_nonneg _) (sq_nonneg _)).trans_eq (by dsimp only [N];field_simp)
  have h₅ : |alpha n*Real.log ‖modelH F η n‖|≤H := by
    rw [abs_mul,abs_of_nonneg (by linarith only [ha] : 0≤alpha n)]
    exact (mul_le_mul ha' h₂ (abs_nonneg _) (sq_nonneg _)).trans_eq (by dsimp only [N];field_simp)
  have h₆ : |(alpha n-J-1)*(Real.log (neutralTau n)-Real.log (tau n))|≤T*(1+J/N^2) := by
    rw [abs_mul,abs_of_nonpos (by linarith only [hj] : alpha n-J-1≤0),hτ,abs_neg]
    have h := mul_le_mul (by linarith only [ha,hsq] : -(alpha n-J-1)≤N^2+J) h₃ (abs_nonneg _) (add_nonneg (sq_nonneg _) hJ)
    exact h.trans_eq (by field_simp;ring)
  rw [neutral_log_difference hF hη (by omega) j hj hbn hhn,neg_mul]
  have h₄' := (abs_add_le (-(alpha n-1/2)*(Real.log ‖B (tau n:ℂ)‖-Real.log ‖B 0‖)) (alpha n*Real.log ‖modelH F η n‖))
  rw [neg_mul,abs_neg] at h₄'
  have ho : 0≤(A+H)*(J/N^2) := mul_nonneg (add_nonneg hA.le hH.le) (div_nonneg hJ (sq_nonneg _))
  calc
    _≤_ := abs_add_le _ _
    _≤A+H+T*(1+J/N^2) := add_le_add (h₄'.trans (add_le_add h₄ h₅)) h₆
    _≤_ := by nlinarith only [ho]

end
end LinIsing.UISDC.Negative

/-! The logarithm of the literal positive model separates the sharp
factorial, actual Gamma quotient and all of the original constants. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex
open scoped BigOperators Topology

def logModelLeading (c N J : ℝ) :=
  2*J*Real.log N-N^2/2*Real.log J+c*N^2-J*Real.log (Real.pi^2/2)

def factorialError (n : ℕ) :=
  Real.log (factorialProduct n)-(n:ℝ)^2/2*Real.log n+(3/4+Real.log 2/2)*(n:ℝ)^2

def gammaError (n j : ℕ) :=
  Real.log (Real.Gamma ((j:ℝ)+1-alpha n)/Real.Gamma ((j:ℝ)+1))+alpha n*Real.log j

def neutralLogConstant (b u : ℝ) := 5/2*Real.log 2-Real.log b+Real.log u-3/2*Real.log (Real.pi^2/2)

theorem neutral_log_expansion {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) {n : ℕ} (hn : 0<n) (j : ℕ) (hj : alpha n<(j:ℝ)+1) :
    let N : ℝ := n
    let J : ℝ := j
    let u := Real.sin (phase F)
    let b := ‖F.chart 0 η‖
    Real.log (neutralModel F η n j)-logModelLeading (centerConstant F η) N J=
      factorialError n+gammaError n j+Real.log N+Real.log J/2-
        (N-1)/2*Real.log Real.pi+neutralLogConstant b u := by
  let b := ‖F.chart 0 η‖
  let u := Real.sin (phase F)
  let N : ℝ := n
  let J : ℝ := j
  let a := alpha n
  let G := Real.Gamma (J+1-a)/Real.Gamma (J+1)
  have hN : 0<N := by dsimp only [N];exact_mod_cast hn
  have hb : 0<b := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (admissible_chart_slit hF hη))
  have hu : 0<u := admissible_sine_pos hF
  have hg : 0<G := div_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hj)) (Real.Gamma_pos_of_pos (by positivity))
  have hP : 0<factorialProduct n := Finset.prod_pos (fun _ _=>div_pos (by positivity) (by positivity))
  have hT : 0<neutralTau n := by unfold neutralTau;positivity
  have hτ : Real.log (neutralTau n)=Real.log (Real.pi^2/2)-2*Real.log N := by
    exact neutral_tau_log hn
  have hS : 0<modelScale n u := by unfold modelScale;positivity
  have he : Real.log (neutralModel F η n j)=Real.log (modelScale n u)+(a-1/2)*Real.log b+
      (a-J-1)*Real.log (neutralTau n)+Real.log G := by
    change Real.log (modelScale n u*b^(a-1/2)*(1:ℝ)^(-a)*(neutralTau n)^(a-J-1)*G)=_
    rw [Real.one_rpow,mul_one,Real.log_mul (by positivity) hg.ne',Real.log_mul (by positivity) (by positivity),
      Real.log_mul hS.ne' (by positivity),Real.log_rpow hb,Real.log_rpow hT]
  have hs' : Real.log (modelScale n u)=(2-a)*Real.log 2+Real.log (factorialProduct n)+
      (a-3/2)*Real.log N-((N-1)/2*Real.log Real.pi+2*a*Real.log u) := by
    unfold modelScale
    simp (disch := positivity) only [Real.log_div,Real.log_mul,Real.log_rpow]
    rfl
  have hπ : Real.log (Real.pi^2/2)=2*Real.log Real.pi-Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num),Real.log_pow];norm_num
  rw [he,hs',hτ]
  dsimp only [factorialError,gammaError,logModelLeading,neutralLogConstant,centerConstant]
  change _ - (2*J*Real.log N-N^2/2*Real.log J+
    (-3/4-3/2*Real.log 2+Real.log Real.pi+Real.log b/2-Real.log u)*N^2-J*Real.log (Real.pi^2/2))=
    (Real.log (factorialProduct n)-N^2/2*Real.log N+(3/4+Real.log 2/2)*N^2)+
    (Real.log G+a*Real.log J)+Real.log N+Real.log J/2-(N-1)/2*Real.log Real.pi+
    (5/2*Real.log 2-Real.log b+Real.log u-3/2*Real.log (Real.pi^2/2))
  rw [hπ]
  have ha : a=(N^2-1)/2 := rfl
  rw [ha]
  ring

theorem neutral_expansion_cost {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) :
    ∃ C>0,∀ᶠ n : ℕ in atTop,Odd n → ∀ j : ℕ,0<j → 2*integerShape n≤j →
      let N : ℝ := n
      let J : ℝ := j
      |Real.log (neutralModel F η n j)-logModelLeading (centerConstant F η) N J|≤
        C*(N*Real.log N+N^4/J+J/N^2) := by
  obtain ⟨D,hD,hD'⟩ := factorial_product_stirling
  let a := neutralLogConstant ‖F.chart 0 η‖ (Real.sin (phase F))
  let C := 2*D+|Real.log Real.pi|+|a|+6
  have hC : 0<C := by dsimp only [C];positivity
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hL.eventually_ge_atTop 1] with n hn hln
  intro ho j hj haj
  let N : ℝ := n
  let J : ℝ := j
  have hN : 2≤N := by dsimp only [N];exact_mod_cast hn
  have hJ : 0<J := by dsimp only [J];exact_mod_cast hj
  have hN' : 0<N := by linarith
  have hlnN : 1≤Real.log N := hln
  have hJ₁ : 1≤J := by dsimp only [J];exact_mod_cast hj
  have hlnJ := Real.log_nonneg hJ₁
  have hin := odd_integer_shape ho
  have haJ : 2*alpha n≤J := by
    rw [←hin];dsimp only [J];exact_mod_cast haj
  have ha : 0≤alpha n := hin ▸ Nat.cast_nonneg (integerShape n)
  have hc : alpha n<J+1 := by linarith only [haJ,hJ,ha]
  have hf : |factorialError n|≤D*(N+2) := hD' n hn
  have hg := integer_gamma_cost hj haj
  rw [hin] at hg
  change |gammaError n j|≤2*(alpha n)^2/J at hg
  have hsq : 2*(alpha n)^2≤N^4 := by
    change 2*((N^2-1)/2)^2≤N^4
    nlinarith only [sq_nonneg (N^2),show 1≤N^2 by nlinarith only [hN,sq_nonneg (N-1)]]
  have hg' := hg.trans (div_le_div_of_nonneg_right hsq hJ.le)
  have hNl : N≤N*Real.log N := le_mul_of_one_le_right hN'.le hlnN
  have hLg : Real.log N≤N := (Real.log_le_sub_one_of_pos hN').trans (sub_le_self _ zero_le_one)
  have hJln : Real.log J≤2*Real.log N+J/N^2 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hJ (sq_pos_of_pos hN'))
    rw [Real.log_div hJ.ne' (pow_ne_zero _ hN'.ne'),Real.log_pow] at h
    push_cast at h
    linarith
  have hPi : |(N-1)/2*Real.log Real.pi|≤|Real.log Real.pi| *N := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0≤(N-1)/2)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right (by linarith : (N-1)/2≤N) (abs_nonneg (Real.log Real.pi))
  have he := neutral_log_expansion hF hη (by omega : 0<n) j hc
  dsimp only at he ⊢
  rw [he]
  have bb : |factorialError n+gammaError n j+Real.log N+Real.log J/2-(N-1)/2*Real.log Real.pi+a|≤
      D*(N+2)+N^4/J+Real.log N+Real.log J/2+|Real.log Real.pi| *N+|a| := by
    have h₁ := (abs_add_le (factorialError n) (gammaError n j)).trans (add_le_add hf hg')
    have h₂ := (abs_add_le _ (Real.log N)).trans (add_le_add h₁ (le_of_eq (abs_of_nonneg (zero_le_one.trans hlnN))))
    have h₃ := (abs_add_le _ (Real.log J/2)).trans (add_le_add h₂ (le_of_eq (abs_of_nonneg (div_nonneg hlnJ (by norm_num)))))
    have h₄ := (abs_add_le _ (-((N-1)/2*Real.log Real.pi))).trans (add_le_add h₃ ((abs_neg _).le.trans hPi))
    simpa only [sub_eq_add_neg] using (abs_add_le _ a).trans (add_le_add h₄ (le_refl |a|))
  apply bb.trans
  let Z := N*Real.log N+N^4/J+J/N^2
  have hpos₁ : 0≤N^4/J := div_nonneg (by positivity) hJ.le
  have hpos₂ : 0≤J/N^2 := div_nonneg hJ.le (sq_nonneg N)
  have hNZ : N≤Z := hNl.trans (by dsimp only [Z];linarith)
  have h1Z : 1≤Z := by linarith only [hNZ,hN]
  have hD2 := mul_le_mul_of_nonneg_left (by linarith only [hNZ,hN] : N+2≤2*Z) hD.le
  have hpZ := mul_le_mul_of_nonneg_left hNZ (abs_nonneg (Real.log Real.pi))
  have haZ := le_mul_of_one_le_right (abs_nonneg a) h1Z
  change _≤C*Z
  dsimp only [C,Z] at *
  nlinarith only [hD2,hpZ,haZ,hLg,hJln,hNl,hpos₁,hpos₂,hN]

end
end LinIsing.UISDC.Negative

/-! Equation (2529) for the actual complex M and the specified B branch. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex
open scoped Topology BigOperators

theorem physical_log_model {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) :
    ∃ C>0,∀ᶠ n : ℕ in atTop,Odd n → ∀ j : ℕ,0<j → 2*integerShape n≤j →
      let N : ℝ := n
      let J : ℝ := j
      |logModel F η n j-logModelLeading (centerConstant F η) N J|≤
        C*(N*Real.log N+N^4/J+J/N^2) := by
  obtain ⟨C,hC,h⟩ := neutral_expansion_cost hF hη
  obtain ⟨D,hD,h'⟩ := neutral_model_log_cost hF hη
  have hB := admissible_chart_analytic hF hη
  have hB₀ := Complex.slitPlane_ne_zero (admissible_chart_slit hF hη)
  have hbn := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.eventually (hB.continuousAt.eventually_ne hB₀)
  have hhn := IsingBulk.Anisotropic.NegativeDominance.hessianFactor_eventually_nonzero (fun t=>F.chart t η) (phase F) hB
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [h,h',hbn,hhn,eventually_ge_atTop (2:ℕ),hL.eventually_ge_atTop 1] with n he hc hbn hhn hn hln
  intro ho j hj ha
  let N : ℝ := n
  let J : ℝ := j
  let Z := N*Real.log N+N^4/J+J/N^2
  have hN : 1≤N := by dsimp only [N];exact_mod_cast (show 1≤n by omega)
  have hJ : 0<J := by dsimp only [J];exact_mod_cast hj
  have har : (integerShape n:ℝ)≤J := by dsimp only [J];exact_mod_cast (show integerShape n≤j by omega)
  have hA : alpha n<J+1 := by rw [←odd_integer_shape ho];linarith only [har]
  have ht : 0<tau n := IsingBulk.Anisotropic.NegativeDominance.tau_pos n (by omega)
  have hN' : 0<N := zero_lt_one.trans_le hN
  have hu := admissible_sine_pos hF
  have ht₀ : 0<neutralTau n := by unfold neutralTau;positivity
  have hM₀ : 0<neutralModel F η n j := model_amplitude_positive (by omega) hA hu (norm_pos_iff.mpr hB₀) zero_lt_one ht₀
  have hM : 0<‖model F η n j‖ := by
    rw [full_model_amplitude hF η (by omega) j hA hbn]
    exact model_amplitude_positive (by omega) hA hu (norm_pos_iff.mpr hbn) (norm_pos_iff.mpr hhn) ht
  have hc' := hc j hA
  rw [Real.log_div hM₀.ne' hM.ne'] at hc'
  have h₁ : 1≤N*Real.log N := one_le_mul_of_one_le_of_one_le hN hln
  have hD' := mul_le_mul_of_nonneg_left (by dsimp only [Z];linarith only [h₁,div_nonneg (by positivity : 0≤N^4) hJ.le] : 1+J/N^2≤Z) hD.le
  have hsum := (abs_add_le (Real.log (neutralModel F η n j)-logModelLeading (centerConstant F η) N J)
    (-(Real.log (neutralModel F η n j)-Real.log ‖model F η n j‖))).trans (add_le_add
      (he ho j hj ha) ((abs_neg _).le.trans (hc'.trans hD')))
  change |Real.log ‖model F η n j‖-logModelLeading (centerConstant F η) N J|≤(C+D)*Z
  convert hsum using 1 <;> ring

end
end LinIsing.UISDC.Negative

/-! The leading model is maximized at N²=2j/log j. Its normalized
Stirling error is small uniformly over the full two-sided middle window. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter
open scoped Topology BigOperators

theorem leading_model_envelope (c : ℝ) {j : ℕ} (hj : 1<j) {N : ℝ} (hN : 0<N) :
    logModelLeading c N j≤upperLogScale j+c*N^2 := by
  let J : ℝ := j
  let L := Real.log J
  let v := N^2*L/(2*J)
  have hJ₁ : (1:ℝ)<J := by dsimp only [J];exact_mod_cast hj
  have hJ : 0<J := zero_lt_one.trans hJ₁
  have hL : 0<L := Real.log_pos hJ₁
  have hv : 0<v := by dsimp only [v];positivity
  have h := Real.log_le_sub_one_of_pos hv
  have he : Real.log v=2*Real.log N+Real.log L-Real.log 2-Real.log J := by
    dsimp only [v]
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) hL.ne',Real.log_pow,
      Real.log_mul (by norm_num) hJ.ne']
    push_cast
    ring
  have hπ : Real.log (4/Real.pi^2)+Real.log (Real.pi^2/2)=Real.log 2 := by
    rw [←Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    norm_num
  have hv' : J*v=N^2*L/2 := by dsimp only [v];field_simp
  rw [he] at h
  change 2*J*Real.log N-N^2/2*L+c*N^2-J*Real.log (Real.pi^2/2)≤
    J*(L-Real.log L+Real.log (4/Real.pi^2)-1)+c*N^2
  change _≤J*(Real.log J-Real.log L+Real.log (4/Real.pi^2)-1)+c*N^2
  nlinarith only [mul_le_mul_of_nonneg_left h hJ.le,hv',congrArg (J*·) hπ]

theorem full_middle_cost {θ e : ℝ} (hθ : 0<θ) (he : 0<e) (M : ℕ) :
    ∀ᶠ j : ℕ in atTop,1<j ∧ ∀ n : ℕ,middle θ n j →
      M≤n ∧ 2*integerShape n≤j ∧
      ((n:ℝ)^2+(n:ℝ)*Real.log n+(n:ℝ)^4/(j:ℝ)+(j:ℝ)/(n:ℝ)^2)≤e*j := by
  let a := min (1/4) (e/4)
  have ha : 0<a := lt_min (by norm_num) (by linarith)
  have ha₁ : a≤1 := (min_le_left _ _).trans (by norm_num)
  have hε : 4*a≤e := by linarith only [show a≤e/4 from min_le_right _ _]
  have h := middle_winding_scales hθ (Real.sqrt_pos.mpr ha)
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,eventually_ge_atTop (2:ℕ),hL.eventually_ge_atTop (max (max 1 (M:ℝ)) a⁻¹)]
    with j hj hJ₂ hlarge
  refine ⟨by omega,?_⟩
  intro n hmid
  let N : ℝ := n
  let J : ℝ := j
  have hJ : 0<J := by dsimp only [J];exact_mod_cast hj.1
  have hs := Real.sqrt_pos.mpr hJ
  obtain ⟨hdiv,hln⟩ := hj.2 n hmid
  have hNr : 1≤N := ((le_max_left _ _).trans ((le_max_left _ _).trans hlarge)).trans hln.le
  have hNM : (M:ℝ)≤N := ((le_max_right _ _).trans ((le_max_left _ _).trans hlarge)).trans hln.le
  have hN := zero_lt_one.trans_le hNr
  have hA : N^2≤a*J := by
    have h' := pow_le_pow_left₀ (div_nonneg hN.le hs.le) hdiv 2
    rw [div_pow,Real.sq_sqrt hJ.le,Real.sq_sqrt ha.le] at h'
    exact (div_le_iff₀ hJ).mp h'
  have hNj : N^2≤J := hA.trans (mul_le_of_le_one_left hJ.le ha₁)
  have hNs : N≤N^2 := by nlinarith only [hNr,sq_nonneg (N-1)]
  have hAi : a⁻¹≤N^2 := ((le_max_right _ _).trans hlarge).trans (hln.le.trans hNs)
  have hi : (N^2)⁻¹≤a := (inv_le_comm₀ (sq_pos_of_pos hN) ha).mpr hAi
  have hf : N^4/J≤a*J := by
    apply (div_le_iff₀ hJ).mpr
    have hh := mul_le_mul hA hNj (sq_nonneg N) (mul_nonneg ha.le hJ.le)
    nlinarith only [hh]
  have hl : N*Real.log N≤a*J := (mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos hN).trans (sub_le_self _ zero_le_one)) hN.le).trans
      ((by ring : N*N=N^2).le.trans hA)
  have hin : J/N^2≤a*J := by simpa only [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_left hi hJ.le
  change (M:ℝ)≤(n:ℝ) at hNM
  exact ⟨Nat.cast_le.mp hNM,integer_shape_le_square hNj,by nlinarith only [hA,hl,hf,hin,mul_le_mul_of_nonneg_right hε hJ.le]⟩

end
end LinIsing.UISDC.Negative

/-! The leading exponent is attained at the same rounded saddle as the
adjacent-particle loss. No optimizing subsequence is introduced. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter
open scoped Topology BigOperators

theorem uniform_signed_model_cost {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) {θ e : ℝ} (hθ : 0<θ) (he : 0<e) :
    ∀ᶠ j : ℕ in atTop,1<j ∧ ∀ n : ℕ,Odd n → middle θ n j →
      let N : ℝ := n
      let J : ℝ := j
      |logModel F η n j-logModelLeading (centerConstant F η) N J|+
          |centerConstant F η| *N^2≤e*J := by
  obtain ⟨C,hC,h⟩ := physical_log_model hF hη
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  let c := centerConstant F η
  let D := C+|c|+1
  have hD : 0<D := by dsimp only [D];positivity
  filter_upwards [full_middle_cost hθ (div_pos he hD) (max 1 M)] with j hJ
  refine ⟨hJ.1,?_⟩
  intro n ho hm
  let N : ℝ := n
  let J : ℝ := j
  let S := N*Real.log N+N^4/J+J/N^2
  obtain ⟨hn,haj,hcost⟩ := hJ.2 n hm
  have hNr : 1≤N := by dsimp only [N];exact_mod_cast (le_max_left 1 M).trans hn
  have hJr : 0<J := by dsimp only [J];exact_mod_cast (show 0<j from lt_trans zero_lt_one hJ.1)
  have hS : 0≤S := add_nonneg (add_nonneg (mul_nonneg (zero_le_one.trans hNr) (Real.log_nonneg hNr))
    (div_nonneg (by positivity) hJr.le)) (div_nonneg hJr.le (sq_nonneg N))
  have hsumm : N^2+S≤e/D*J := by
    change N^2+N*Real.log N+N^4/J+J/N^2≤e/D*J at hcost
    dsimp only [S];linarith only [hcost]
  have hm₀ := hM n ((le_max_right _ _).trans hn) ho j (by omega) haj
  have h := mul_le_mul_of_nonneg_left hsumm hD.le
  rw [←mul_assoc,show D*(e/D)=e by field_simp] at h
  change |logModel F η n j-logModelLeading c N J|≤C*S at hm₀
  dsimp only [D] at h
  change |logModel F η n j-logModelLeading c N J|+|c| *N^2≤_
  nlinarith only [h,hm₀,mul_nonneg hC.le (sq_nonneg N),mul_nonneg (abs_nonneg c) hS,hS,sq_nonneg N]

theorem all_middle_models_upper {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) {θ e : ℝ} (hθ : 0<θ) (he : 0<e) :
    ∀ᶠ j : ℕ in atTop,∀ n : ℕ,Odd n → middle θ n j →
      ‖model F η n j‖≤Real.exp (upperLogScale j+e*(j:ℝ)) := by
  filter_upwards [uniform_signed_model_cost hF hη hθ he] with j h n ho hm
  have hn : 0<n := Nat.pos_of_ne_zero (by intro hh;subst n;simp at ho)
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  rcases eq_or_lt_of_le (norm_nonneg (model F η n j)) with hzero|hp
  · rw [←hzero];exact (Real.exp_pos _).le
  have h₁ := h.2 n ho hm
  have h₂ := leading_model_envelope (centerConstant F η) h.1 hN
  rw [←Real.exp_log hp]
  apply Real.exp_le_exp.mpr
  change logModel F η n j≤upperLogScale j+e*(j:ℝ)
  linarith only [h₁,h₂,le_abs_self (logModel F η n j-logModelLeading (centerConstant F η) (n:ℝ) j),
    mul_le_mul_of_nonneg_right (le_abs_self (centerConstant F η)) (sq_nonneg (n:ℝ))]

theorem leading_normalized_identity {c N : ℝ} {j : ℕ} (hN : 0<N) (hj : 1<j) :
    let J : ℝ := j
    let L := Real.log J
    let v := N^2/(J/L)
    (logModelLeading c N J-upperLogScale j)/J=
      Real.log (v/2)-v/2+1+c*(N^2/J) := by
  let J : ℝ := j
  let L := Real.log J
  have hJ₁ : 1<J := by dsimp only [J];exact_mod_cast hj
  have hJ := zero_lt_one.trans hJ₁
  have hL := Real.log_pos hJ₁
  let v := N^2/(J/L)
  have hv : 0<v := by dsimp only [v,L];positivity
  have hvlog : Real.log (v/2)=2*Real.log N-(Real.log J-Real.log L)-Real.log 2 := by
    dsimp only [v]
    rw [Real.log_div (by positivity) (by norm_num), Real.log_div (by positivity) (by positivity),
      Real.log_div hJ.ne' hL.ne',Real.log_pow]
    norm_num [L]
  have hπ : Real.log (4/Real.pi^2)+Real.log (Real.pi^2/2)=Real.log 2 := by
    rw [←Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    norm_num
  change (logModelLeading c N J-upperLogScale j)/J=Real.log (v/2)-v/2+1+c*(N^2/J)
  rw [hvlog]
  unfold logModelLeading upperLogScale
  change (2*J*Real.log N-N^2/2*L+c*N^2-J*Real.log (Real.pi^2/2)-
    J*(L-Real.log L+Real.log (4/Real.pi^2)-1))/J=
    2*Real.log N-(Real.log J-Real.log L)-Real.log 2-v/2+1+c*(N^2/J)
  rw [←hπ]
  dsimp only [v,L]
  field_simp
  ring

open BoundaryJets.NegativeEdge in
theorem selected_log_model_attains {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) :
    let n := resonantParticle F.denominator
    let J := fun k=>nearestSaddleOrder (centerConstant F η) (n k)
    Tendsto (fun k=>(logModel F η (n k) (J k)-upperLogScale (J k))/(J k:ℝ)) atTop (𝓝 0) := by
  let n := resonantParticle F.denominator
  let c := centerConstant F η
  let J := fun k=>nearestSaddleOrder c (n k)
  let N := fun k=>(n k:ℝ)
  let y := fun k=>(J k:ℝ)
  let L := fun k=>Real.log (y k)
  let v := fun k=>(N k)^2/(y k/L k)
  have hn := resonantParticle_tendsto (by have := hF.1;omega : 0<F.denominator)
  obtain ⟨hJ,hcen,_⟩ := prescribed_order_on_every_odd_multiple F hF η
  have hJr : Tendsto y atTop atTop := tendsto_natCast_atTop_atTop.comp hJ
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hJr
  have hv₀ := ((saddle_middle_ratio c).comp hn).inv₀ (by norm_num : (1/2:ℝ)≠0)
  have hv : Tendsto v atTop (𝓝 2) := by
    have h : Tendsto (fun k=>(((y k/L k)/(N k)^2))⁻¹) atTop (𝓝 2) := by simpa only [Function.comp_apply,show (1/2:ℝ)⁻¹=2 by norm_num] using hv₀
    exact h.congr' (Eventually.of_forall (fun k=>inv_div _ _))
  have hNx : Tendsto (fun k=>(N k)^2/y k) atTop (𝓝 0) := by
    apply (hv.div_atTop hL).congr'
    filter_upwards [hL.eventually_gt_atTop 0] with k hLk
    dsimp only [v]
    field_simp
  have hq : Tendsto (fun k=>v k/2) atTop (𝓝 1) := by simpa using hv.div_const 2
  have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
  have hlead : Tendsto (fun k=>(logModelLeading c (N k) (y k)-upperLogScale (J k))/y k) atTop (𝓝 0) := by
    have hh := (((hl.sub hq).add_const 1).add (hNx.const_mul c))
    apply (show Tendsto (fun k=>Real.log (v k/2)-v k/2+1+c*((N k)^2/y k)) atTop (𝓝 0) by simpa using hh).congr'
    filter_upwards [hn.eventually_ge_atTop 1,hJ.eventually_ge_atTop 2] with k hk hj
    change 1≤n k at hk
    change 2≤J k at hj
    have hnpos : 0<N k := Nat.cast_pos.mpr hk
    exact (leading_normalized_identity (c:=c) hnpos (by omega : 1<J k)).symm
  have herr : Tendsto (fun k=>(logModel F η (n k) (J k)-logModelLeading c (N k) (y k))/y k) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    have hscale := hJ.eventually (uniform_signed_model_cost hF hη (θ:=1/16) (by norm_num) (half_pos he))
    filter_upwards [hscale,hcen] with k hk hc
    have hpos : 0<y k := by dsimp only [y];exact_mod_cast (show 0<J k by linarith only [hk.1])
    have hs := hk.2 (n k) (resonant_odd hF.2.1 k) hc.2.2.2
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hpos]
    apply (div_lt_iff₀ hpos).mpr
    nlinarith only [hs,mul_nonneg (abs_nonneg c) (sq_nonneg (N k)),mul_pos he hpos]
  have H := herr.add hlead
  apply (show Tendsto (fun k=>
      (logModel F η (n k) (J k)-logModelLeading c (N k) (y k))/y k+
      (logModelLeading c (N k) (y k)-upperLogScale (J k))/y k) atTop (𝓝 0) by simpa using H).congr'
  exact Eventually.of_forall (fun k=>by ring)

end
end LinIsing.UISDC.Negative
