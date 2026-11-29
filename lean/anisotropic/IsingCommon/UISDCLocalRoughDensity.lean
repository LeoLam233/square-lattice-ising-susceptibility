import IsingCommon.UISDCLocalRoughModeLog
import IsingCommon.UISDCLocalAnisotropyLog

/-! The absolute prefactor and all Vandermonde zeros at a general small
winding are the ones in the original particle integral. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open IsingBulk.AnisoF002.Isotropic IsingBulk.AnisoF002.RegularTail
open scoped Topology BigOperators

def roughDensityConstant (n : ℕ) (B : ℂ) (u : ℝ) : ℝ :=
  ‖B‖^((n:ℝ)^2/2)/((n.factorial:ℝ)*(2*Real.pi)^(n-1)*2^(n*(n-1))*u^(n^2))

theorem normalization_norm {b : ℂ} (hb : b≠0) (sheet : ℤ) (n : ℕ) :
    ‖particleNormalization n (chosenLog sheet b)‖=
      ‖b‖^((n:ℝ)^2/2)/((n.factorial:ℝ)*(2*Real.pi)^(n-1)) := by
  let l := chosenLog sheet b
  have he : exp l=b := exp_chosenLog sheet hb
  have hl : l.re=Real.log ‖b‖ := by rw [←he,Complex.norm_exp,Real.log_exp]
  have hm : (((n:ℂ)^2*l)/2).re=(n:ℝ)^2*l.re/2 := by
    rw [Complex.div_ofNat_re,←Complex.ofReal_natCast,←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change ‖exp ((n:ℂ)^2*l/2)/((n.factorial:ℂ)*(2*(Real.pi:ℂ))^(n-1))‖=_
  rw [norm_div,Complex.norm_exp,hm,hl,Real.rpow_def_of_pos (norm_pos_iff.mpr hb),norm_mul,
    Complex.norm_natCast,norm_pow,norm_mul,Complex.norm_two,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  congr 2
  ring

theorem rough_divided_representation {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (q : Fin n→ℝ) (t : ℂ) :
    let γ := (phase F:ℂ)*I
    let v := fun i=>(q i:ℂ)
    let e := roughErrors F η t q
    let l := chosenLog F.logSheet (F.chart t η)
    edgeDividedWeight (phase F) (fun z=>F.chart z η) l t v=particleNormalization n l*angularProduct γ v e := by
  let γ := (phase F:ℂ)*I
  let e := roughErrors F η t q
  let g := fun i=>edgeDispersion (phase F) (fun z=>F.chart z η) t (q i:ℂ)
  have h1 (i : Fin n) : γ+e i=g i := by change γ+(g i-γ)=g i;ring
  have h2 (i k : Fin n) : γ+(e i+e k)/2=(g i+g k)/2 := by change γ+((g i-γ)+(g k-γ))/2=(g i+g k)/2;ring
  change particleNormalization n _*(∏ i,(sinh (g i))⁻¹)*(∏ p∈indexPairs n,_/(sinh ((g p.1+g p.2)/2))^2)=
    particleNormalization n _*((∏ i,(sinh (γ+e i))⁻¹)*(∏ p∈indexPairs n,_/(sinh (γ+(e p.1+e p.2)/2))^2))
  simp only [h1,h2,mul_assoc]

theorem rough_vandermonde_norm {n : ℕ} (q : Fin n→ℝ) :
    ‖edgeVandermonde (fun i=>(q i:ℂ))‖=vandermondeSquared q := by
  have he : edgeVandermonde (fun i=>(q i:ℂ))=(vandermondeSquared q:ℂ) := by
    unfold edgeVandermonde vandermondeSquared
    push_cast
    rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact Finset.prod_nonneg (fun _ _=>sq_nonneg _)

theorem rough_hyperbolic_norm {φ : ℝ} (hu : 0<Real.sin φ) (n : ℕ) :
    let γ := (φ:ℂ)*I
    ‖(sinh γ)⁻¹^n*(((1/2:ℂ)^2/(sinh γ)^2)^(n.choose 2))‖=
      1/((2:ℝ)^(n*(n-1))*(Real.sin φ)^(n^2)) := by
  dsimp only
  have hs : ‖sinh ((φ:ℂ)*I)‖=Real.sin φ := by
    rw [sinh_mul_I,←Complex.ofReal_sin,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu]
  have hp : 2*n.choose 2=n*(n-1) := by
    have h := twice_pairs_add n
    rw [Nat.mul_sub,Nat.mul_one,←pow_two]
    omega
  rw [hyperbolic_factors,twice_pairs_add,hp,norm_div,norm_one,norm_mul,norm_pow,norm_pow,Complex.norm_two,hs]

theorem rough_density_at_root {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) {K : ℝ} (hK : 0<K) :
    ∃ σ₀>0,∃ C>0,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,∀ t : ℂ,let S := ∑ i,q i^2
      S<σ₀ → ‖t‖≤K*S/(n:ℝ) → chartGamma F η q t=(n:ℂ)*((phase F:ℂ)*I) →
      ‖chartWeight F η q t‖≤roughDensityConstant n (F.chart 0 η) (Real.sin (phase F))*vandermondeSquared q*Real.exp (C*(n:ℝ)*S) := by
  let l := fun t : ℂ=>chosenLog F.logSheet (F.chart t η)
  have ha : AnalyticAt ℂ l 0 := ((admissible_chart_analytic hF hη).clog (admissible_chart_slit hF hη)).add analyticAt_const
  obtain ⟨R,L,hR,hL,_,hl⟩ := analytic_scalar_lipschitz_ball ha
  obtain ⟨σ,hσ,C,hC,h⟩ := rough_log_at_root hF hη hK
  refine ⟨min σ (R/K),lt_min hσ (div_pos hR hK),C+L*K/2,by positivity,?_⟩
  intro n hn q t
  let S := ∑ i,q i^2
  let γ := (phase F:ℂ)*I
  let Q := fun i=>(q i:ℂ)
  let e := roughErrors F η t q
  dsimp only
  intro hS ht hΓ
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  have hN' := zero_lt_one.trans_le hN
  have hS₀ : 0≤S := Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have htR : ‖t‖<R := ht.trans_lt ((div_le_self (mul_nonneg hK.le hS₀) hN).trans_lt (by
    rw [mul_comm];exact (lt_div_iff₀ hK).mp (hS.trans_le (min_le_right _ _))))
  have hlog : ‖l t-l 0‖≤L*(K*S/(n:ℝ)) :=
    (by simpa only [sub_zero] using hl 0 (mem_ball_self hR) t (mem_ball_zero_iff.mpr htR) : ‖l t-l 0‖≤L*‖t‖).trans (mul_le_mul_of_nonneg_left ht hL.le)
  have hani : ‖anisotropyLog n (l 0) (l t)‖≤(L*K/2)*(n:ℝ)*S := by
    change ‖(n:ℂ)^2*(l t-l 0)/2‖≤_
    rw [norm_div,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_two]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (sq_nonneg _)) (by norm_num : (0:ℝ)≤2)).trans_eq (by field_simp)
  obtain ⟨hrep,hsmall⟩ := h n hn q t (hS.trans_le (min_le_left _ _)) ht hΓ
  let L₁ := anisotropyLog n (l 0) (l t)
  let L₂ := angularLog γ Q e
  have hex : ‖exp L₁‖*‖exp L₂‖≤Real.exp ((C+L*K/2)*(n:ℝ)*S) := by
    rw [Complex.norm_exp,Complex.norm_exp,←Real.exp_add,Real.exp_le_exp]
    linarith only [(re_le_norm L₁).trans hani,(re_le_norm L₂).trans hsmall]
  have h0 := Complex.slitPlane_ne_zero (admissible_chart_slit hF hη)
  let bh := (sinh γ)⁻¹^n*(((1/2:ℂ)^2/(sinh γ)^2)^(n.choose 2))
  have hw : chartWeight F η q t=(edgeVandermonde Q*(particleNormalization n (l 0)*bh))*(exp L₁*exp L₂) := by
    change edgeWeight _ _ (l t) t Q=_
    rw [raw_weight_factor,rough_divided_representation F η q t,normalization_log n (l 0) (l t),hrep]
    change edgeVandermonde Q*((particleNormalization n (l 0)*exp L₁)*(bh*exp L₂))=_
    ring
  rw [hw,norm_mul (edgeVandermonde Q*(particleNormalization n (l 0)*bh)) _,norm_mul (edgeVandermonde Q) _,
    norm_mul (particleNormalization n (l 0)) bh,norm_mul (exp L₁) (exp L₂)]
  rw [rough_vandermonde_norm,normalization_norm h0 F.logSheet n,show ‖bh‖=1/((2:ℝ)^(n*(n-1))*(Real.sin (phase F))^(n^2)) from rough_hyperbolic_norm (admissible_sine_pos hF) n]
  have hd : 0≤vandermondeSquared q := Finset.prod_nonneg (fun _ _=>sq_nonneg _)
  have hsine := admissible_sine_pos hF
  unfold roughDensityConstant
  calc
    _ = (‖F.chart 0 η‖^((n:ℝ)^2/2)/((n.factorial:ℝ)*(2*Real.pi)^(n-1)*2^(n*(n-1))*(Real.sin (phase F))^(n^2))*vandermondeSquared q)*(‖exp L₁‖*‖exp L₂‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hex (by positivity)
end
end LinIsing.UISDC.Negative
