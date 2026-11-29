import IsingCommon.UISDCLocalUniformRoughScalar
import IsingCommon.UISDCLocalRoughDensity
import IsingCommon.UISDCLocalInwardDamping

/-! At the true moving root the rough angular logarithms and the
anisotropy logarithm have common constants on every compact parameter
set. The B(0) dependence is retained in the central normalization. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open IsingBulk.AnisoF002.RegularTail
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem uniform_rough_error_mass {s : ℕ} {F : Family s} (hF : Admissible F) {K : ℝ} (hK : 0<K) :
    ∃ σ₀>0,∃ L>0,∀ η∈parameterSet F,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,∀ t : ℂ,
      let S := ∑ i,q i^2
      S<σ₀ → ‖t‖≤K*S/(n:ℝ) →
      (∀ i,‖roughErrors F η t q i‖≤L*(‖t‖+(q i)^2)) ∧
      (∑ i,‖roughErrors F η t q i‖)≤L*(K+1)*S := by
  obtain ⟨r,hr,M,hM,a,ha,H⟩ := physical_uniform_rough_scalar hF
  let R := min r 1
  have hR : 0<R := lt_min hr zero_lt_one
  let σ₀ := min R (R/K)
  let L := 2*M
  have hL : 0<L := mul_pos (by norm_num) hM
  refine ⟨σ₀,lt_min hR (div_pos hR hK),L,hL,?_⟩
  intro η hη n hn q t
  let S := ∑ i,q i^2
  let g := roughScalar F η
  let D := fderiv ℂ g (0,0)
  obtain ⟨_,hD,_,_,hquad⟩ := H η hη
  change ‖D‖≤M at hD
  dsimp only
  intro hsmall ht
  have hN : 1≤(n:ℝ) := by exact_mod_cast hn
  have hN' := zero_lt_one.trans_le hN
  have hS : 0≤S := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have ht' : ‖t‖<R := ht.trans_lt ((div_le_self (mul_nonneg hK.le hS) hN).trans_lt (by
    rw [mul_comm];exact (lt_div_iff₀ hK).mp (hsmall.trans_le (min_le_right _ _))))
  have hi (i : Fin n) : ‖roughErrors F η t q i‖≤L*(‖t‖+(q i)^2) := by
    let ξ := angleLoss (q i)
    let X : ℂ × ℂ := (t,(ξ:ℂ))
    have hξ : 0≤ξ := (angle_loss_bounds _).1
    have hξ' : ξ≤(q i)^2/2 := (angle_loss_bounds _).2.1
    have hqi : (q i)^2≤S := Finset.single_le_sum (fun i (_:i∈Finset.univ)=>sq_nonneg (q i)) (Finset.mem_univ i)
    have hξ'' : ξ≤(q i)^2 := hξ'.trans (half_le_self (sq_nonneg _))
    have hX : ‖X‖=max ‖t‖ ξ := by
      change max ‖t‖ ‖(ξ:ℂ)‖=_
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hξ]
    have hXr : ‖X‖<R := by
      rw [hX];exact max_lt ht' ((hξ''.trans hqi).trans_lt (hsmall.trans_le (min_le_left _ _)))
    have hX₁ := hXr.le.trans (min_le_right _ _)
    have hbox : X∈ball (0:ℂ × ℂ) r := mem_ball_zero_iff.mpr (hXr.trans_le (min_le_left _ _))
    have hq := hquad 0 (mem_ball_self hr) X hbox
    change ‖g X-g 0-D (X-0)‖≤M*‖X-0‖^2 at hq
    simp only [sub_zero] at hq
    have hs := norm_add_le (g X-g 0-D X) (D X)
    rw [sub_add_cancel] at hs
    have hDx := (D.le_opNorm X).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    have hsq : ‖X‖^2≤‖X‖ := by nlinarith only [mul_nonneg (norm_nonneg X) (sub_nonneg.mpr hX₁)]
    have hbound : ‖X‖≤‖t‖+(q i)^2 := by
      rw [hX];exact max_le (le_add_of_nonneg_right (sq_nonneg _)) (hξ''.trans (le_add_of_nonneg_left (norm_nonneg _)))
    have he : roughErrors F η t q i=g X-g 0 := by
      rw [show g (0:ℂ × ℂ)=(phase F:ℂ)*I from rough_scalar_diagonal hF η 0]
      rw [show g X=physicalScalar F η (t,(q i:ℂ)) from rough_spectral_value F η t (q i)]
      rfl
    rw [he]
    exact (hs.trans (add_le_add hq hDx)).trans (by
      dsimp only [L];nlinarith only [mul_le_mul_of_nonneg_left hsq hM.le,mul_le_mul_of_nonneg_left hbound hM.le])
  refine ⟨hi,?_⟩
  have HH := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hi i)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at HH
  have ht'' := (le_div_iff₀ hN').mp ht
  exact HH.trans (by nlinarith only [mul_le_mul_of_nonneg_left ht'' hL.le,mul_comm (‖t‖) (n:ℝ)])

theorem uniform_chart_log_two_point {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) :
    ∃ r>0,∃ L>0,∀ η∈V,let l := fun z=>chosenLog F.logSheet (F.chart z η)
      AnalyticOnNhd ℂ l (ball 0 r) ∧ ∀ u∈ball 0 r,∀ t∈ball 0 r,‖l t-l u‖≤L*‖t-u‖ := by
  obtain ⟨b,hb,R,hR,hlim⟩ := compact_chart_imaginary_margin hF hV hsub
  have data := hF
  obtain ⟨_,_,_,_,_,hd,_,_,⟨C,hC⟩,_⟩ := data
  let a := F.radius/2
  have ha : 0<a := half_pos hd
  let r := min a R
  have hr : 0<r := lt_min ha hR
  let L := (2*max C 1/a)/b
  have hC' : 0<max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hL : 0<L := div_pos (div_pos (mul_pos (by norm_num) hC') ha) hb
  refine ⟨r,hr,L,hL,?_⟩
  intro η hη
  let B := fun z => F.chart z η
  let l := fun z=>chosenLog F.logSheet (B z)
  have hana : AnalyticOnNhd ℂ B (ball 0 F.radius) := by
    have d : DifferentiableOn ℂ B (ball 0 F.radius) := fun z hz=>(chart_slice_differentiable hF (hsub hη) hz).differentiableWithinAt
    exact d.analyticOnNhd isOpen_ball
  have htwo : 2*a=F.radius := by dsimp [a];ring
  have hdb := schwarz_inner_derivative ha (f:=B) (C:=max C 1) (by rw [htwo];exact hana) (by
    rw [htwo];intro z hz;exact (hC z hz η (hsub hη)).trans (le_max_left _ _))
  have hrb : ball (0:ℂ) r⊆ball 0 F.radius := ball_subset_ball ((min_le_left _ _).trans (half_le_self hd.le))
  have hg (t : ℂ) (ht : t∈ball 0 r) : AnalyticAt ℂ l t ∧ ‖fderiv ℂ l t‖≤L := by
    have hi := hlim η hη t (ball_subset_ball (min_le_right _ _) ht)
    have him : (B t).im<0 := hi.trans_lt (neg_lt_zero.mpr hb)
    have hsl : B t∈Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr him.ne)
    have haB := hana t (hrb ht)
    refine ⟨(haB.clog hsl).add analyticAt_const,?_⟩
    have hlow : b≤‖B t‖ := (by rw [abs_of_neg him];linarith only [hi] : b≤|(B t).im|).trans (Complex.abs_im_le_norm _)
    have hdz : deriv l t=(B t)⁻¹*deriv B t := ((Complex.hasDerivAt_log hsl).comp t haB.differentiableAt.hasDerivAt |>.add_const _).deriv
    rw [← norm_deriv_eq_norm_fderiv,hdz,norm_mul,norm_inv,norm_deriv_eq_norm_fderiv]
    calc
      _ ≤ b⁻¹*(2*max C 1/a) := mul_le_mul (inv_anti₀ hb hlow) (hdb t (ball_subset_ball (min_le_left _ _) ht))
        (norm_nonneg _) (inv_nonneg.mpr hb.le)
      _ = L := by dsimp only [L];ring
  refine ⟨fun z hz=>(hg z hz).1,?_⟩
  intro u hu t ht
  exact (convex_ball (0:ℂ) r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz=>(hg z hz).1.differentiableAt) (fun z hz=>(hg z hz).2) hu ht

theorem uniform_chart_log_lipschitz {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) :
    ∃ r>0,∃ L>0,∀ η∈V,let l := fun z=>chosenLog F.logSheet (F.chart z η)
      AnalyticOnNhd ℂ l (ball 0 r) ∧ ∀ t∈ball 0 r,‖l t-l 0‖≤L*‖t‖ := by
  obtain ⟨r,hr,L,hL,H⟩ := uniform_chart_log_two_point hF hV hsub
  refine ⟨r,hr,L,hL,?_⟩
  intro η hη
  refine ⟨(H η hη).1,?_⟩
  intro t ht
  simpa only [sub_zero] using (H η hη).2 0 (mem_ball_self hr) t ht

theorem uniform_rough_log_at_root {s : ℕ} {F : Family s} (hF : Admissible F) {K : ℝ} (hK : 0<K) :
    ∃ σ₀>0,∃ C>0,∀ η∈parameterSet F,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,∀ t : ℂ,let S := ∑ i,q i^2
      S<σ₀ → ‖t‖≤K*S/(n:ℝ) → chartGamma F η q t=(n:ℂ)*((phase F:ℂ)*I) →
      let γ := (phase F:ℂ)*I
      let v := fun i=>(q i:ℂ)
      let e := roughErrors F η t q
      angularProduct γ v e=(sinh γ)⁻¹^n*(((1/2:ℂ)^2/(sinh γ)^2)^(n.choose 2))*exp (angularLog γ v e) ∧
      ‖angularLog γ v e‖≤C*(n:ℝ)*S := by
  let γ := (phase F:ℂ)*I
  have hγ : sinh γ≠0 := by dsimp only [γ];rw [sinh_mul_I,←Complex.ofReal_sin];exact mul_ne_zero (ofReal_ne_zero.mpr (admissible_sine_pos hF).ne') I_ne_zero
  obtain ⟨r,hr,C,hC,hlog⟩ := scalar_factor_logs hγ
  obtain ⟨S₁,hS₁,L,hL,hm⟩ := uniform_rough_error_mass hF hK
  let D := L*(K+1)
  have hD : 0<D := mul_pos hL (by linarith)
  let σ₀ := min S₁ (min ((r/4)^2) ((min (r/4) 1)/D))
  have hσ₀ : 0<σ₀ := lt_min hS₁ (lt_min (by positivity) (div_pos (lt_min (by positivity) zero_lt_one) hD))
  refine ⟨σ₀,hσ₀,C*(3*D+4),by positivity,?_⟩
  intro η hη n hn q t
  let v := fun i=>(q i:ℂ)
  let e := roughErrors F η t q
  let S := ∑ i,q i^2
  dsimp only
  intro hS ht hroot
  have hN : 1≤(n:ℝ) := by exact_mod_cast hn
  obtain ⟨_,hsum⟩ := hm η hη n hn q t (hS.trans_le (min_le_left _ _)) ht
  have hz : (∑ i,e i)=0 := by
    dsimp only [e,roughErrors]
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact sub_eq_zero.mpr hroot
  have hDcut : D*S<min (r/4) 1 := by rw [mul_comm];exact (lt_div_iff₀ hD).mp (hS.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hi (i : Fin n) : ‖e i‖≤D*S := (Finset.single_le_sum (fun i (_:i∈Finset.univ)=>norm_nonneg (e i)) (Finset.mem_univ i)).trans hsum
  have hsq_i (i : Fin n) : ‖e i‖^2≤‖e i‖ := by
    have h₀ := (hi i).trans (hDcut.le.trans (min_le_right _ _))
    nlinarith only [mul_nonneg (norm_nonneg (e i)) (sub_nonneg.mpr h₀)]
  have hsq : (∑ i,‖e i‖^2)≤D*S := (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hsq_i i)).trans hsum
  have hvi (i : Fin n) : ‖v i‖<r/4 := by
    rw [show ‖v i‖=|q i| from by simp [v]]
    have hh := Finset.single_le_sum (f:=fun i=>q i^2) (fun i _=>sq_nonneg (q i)) (Finset.mem_univ i)
    exact (sq_lt_sq₀ (abs_nonneg _) (by positivity : (0:ℝ)≤r/4)).mp (by rw [sq_abs];exact hh.trans_lt (hS.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have hei (i : Fin n) : ‖e i‖<r/4 := (hi i).trans_lt (hDcut.trans_le (min_le_left _ _))
  have h₁ (i : Fin n) := hlog (e i) (mem_ball_zero_iff.mpr (show ‖e i‖<r by linarith only [hei i,hr]))
  have h₂ (p : Fin n×Fin n) := hlog (v p.1-v p.2) (mem_ball_zero_iff.mpr ((norm_sub_le _ _).trans_lt (by linarith only [hvi p.1,hvi p.2,hr])))
  have h₃ (p : Fin n×Fin n) := hlog ((e p.1+e p.2)/2) (mem_ball_zero_iff.mpr (by
    rw [norm_div,Complex.norm_two,div_lt_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (norm_add_le _ _).trans_lt (by linarith only [hei p.1,hei p.2,hr])))
  refine ⟨angular_product_logs γ v e hγ (fun i=>(h₁ i).1) (fun p _=>(h₂ p).2.2.1) (fun p _=>(h₃ p).1),?_⟩
  have h := angular_log_estimate γ v e hC.le hz (fun i=>(h₁ i).2.1) (fun p _=>(h₂ p).2.2.2) (fun p _=>(h₃ p).2.1)
  have hh : ∑ i,‖v i‖^2=S := by simp only [v,S,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [hh] at h
  have hS₀ : 0≤S := Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hND : D*S≤(n:ℝ)*(D*S) := by simpa using mul_le_mul_of_nonneg_right hN (mul_nonneg hD.le hS₀)
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left (hsq.trans hND) hC.le,
    mul_le_mul_of_nonneg_left hsq (show 0≤2*C*(n:ℝ) by positivity)])


theorem uniform_rough_density_at_root {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) {K : ℝ} (hK : 0<K) :
    ∃ σ₀>0,∃ C>0,∀ η∈V,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,∀ t : ℂ,let S := ∑ i,q i^2
      S<σ₀ → ‖t‖≤K*S/(n:ℝ) → chartGamma F η q t=(n:ℂ)*((phase F:ℂ)*I) →
      ‖chartWeight F η q t‖≤roughDensityConstant n (F.chart 0 η) (Real.sin (phase F))*vandermondeSquared q*Real.exp (C*(n:ℝ)*S) := by
  obtain ⟨R,hR,L,hL,hl⟩ := uniform_chart_log_lipschitz hF hV hsub
  obtain ⟨σ,hσ,C,hC,h⟩ := uniform_rough_log_at_root hF hK
  refine ⟨min σ (R/K),lt_min hσ (div_pos hR hK),C+L*K/2,by positivity,?_⟩
  intro η hη n hn q t
  let l := fun t : ℂ=>chosenLog F.logSheet (F.chart t η)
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
    ((hl η hη).2 t (mem_ball_zero_iff.mpr htR)).trans (mul_le_mul_of_nonneg_left ht hL.le)
  have hani : ‖anisotropyLog n (l 0) (l t)‖≤(L*K/2)*(n:ℝ)*S := by
    change ‖(n:ℂ)^2*(l t-l 0)/2‖≤_
    rw [norm_div,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_two]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (sq_nonneg _)) (by norm_num : (0:ℝ)≤2)).trans_eq (by field_simp)
  obtain ⟨hrep,hsmall⟩ := h η (hsub hη) n hn q t (hS.trans_le (min_le_left _ _)) ht hΓ
  let L₁ := anisotropyLog n (l 0) (l t)
  let L₂ := angularLog γ Q e
  have hex : ‖exp L₁‖*‖exp L₂‖≤Real.exp ((C+L*K/2)*(n:ℝ)*S) := by
    rw [Complex.norm_exp,Complex.norm_exp,←Real.exp_add,Real.exp_le_exp]
    linarith only [(re_le_norm L₁).trans hani,(re_le_norm L₂).trans hsmall]
  have h0 := Complex.slitPlane_ne_zero (admissible_chart_slit hF (hsub hη))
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
