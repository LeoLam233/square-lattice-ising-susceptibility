import IsingCommon.UISDCLocalMidpointIncrement
import IsingCommon.UISDCLocalSeriesCost

/-! Declaration-level support for the negative-edge model increment at 2571–2597. Each original mathematical claim, source range and license is recorded in midpoint-reuse-declarations.tsv. -/

namespace BoundaryJets.NegativeEdge
noncomputable section
open Set IsingBulk.Anisotropic.NegativeDominance
open scoped BigOperators
set_option maxHeartbeats 1600000

def sincLogReciprocal (c x : ℝ) : ℝ :=
  logSineReciprocal c x+Real.log x-Real.log c

def sincLogReciprocalD (c x : ℝ) : ℝ :=
  logSineReciprocalD c x+x⁻¹

theorem hasDerivAt_sincLogReciprocal {c x : ℝ} (hc : 0<c) (hx : 2*c≤x) :
    HasDerivAt (sincLogReciprocal c) (sincLogReciprocalD c x) x := by
  have hxp : 0<x := by linarith
  have hu : 0<c/x := div_pos hc hxp
  have hu1 : c/x≤1/2 := (div_le_iff₀ hxp).mpr (by linarith)
  exact ((hasDerivAt_logSineReciprocal c x hxp.ne'
    (sin_pos_of_pos_le_half hu hu1).ne').add (Real.hasDerivAt_log hxp.ne')).sub_const _

theorem sincLogReciprocalD_bound {c x : ℝ} (hc : 0<c) (hx : 2*c≤x) :
    |sincLogReciprocalD c x|≤2*c^2/x^3 := by
  have hxp : 0<x := by linarith
  let u := c/x
  have hu : 0<u := div_pos hc hxp
  have hu1 : u≤1/2 := (div_le_iff₀ hxp).mpr (by linarith)
  have hs : 0<Real.sin u := sin_pos_of_pos_le_half hu hu1
  have hsinL := Real.sin_ge_sub_cube hu.le
  have hsinU := Real.sin_le hu.le
  have hcosU := mul_le_mul_of_nonneg_left (Real.cos_le_one u) hu.le
  have hcosL := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := u)) hu.le
  have hnum : |Real.sin u-u*Real.cos u|≤u^3 := by
    rw [abs_le]
    constructor <;> nlinarith [pow_pos hu 3]
  have hsin : u/2≤Real.sin u := by
    have hu2 : u^2≤1/4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hu2 hu.le]
  have he : sincLogReciprocalD c x=(Real.sin u-u*Real.cos u)/(x*Real.sin u) := by
    unfold sincLogReciprocalD logSineReciprocalD
    dsimp only [u]
    field_simp [hxp.ne', show Real.sin (c/x)≠0 from hs.ne']
    ring
  rw [he, abs_div, abs_of_pos (mul_pos hxp hs)]
  calc
    _≤u^3/(x*Real.sin u) := div_le_div_of_nonneg_right hnum (mul_pos hxp hs).le
    _≤u^3/(x*(u/2)) := div_le_div_of_nonneg_left (by positivity)
      (by positivity) (mul_le_mul_of_nonneg_left hsin hxp.le)
    _=_ := by dsimp only [u]; field_simp

theorem sincLogReciprocal_step_bound {c x d : ℝ} (hc : 0<c) (hx : 2*c≤x) (hd : 0≤d) :
    |sincLogReciprocal c (x+d)-sincLogReciprocal c x|≤2*c^2*d/x^3 := by
  have hxp : 0<x := by linarith
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := sincLogReciprocal c) (f' := sincLogReciprocalD c) (C := 2*c^2/x^3)
    (fun y hy => (hasDerivAt_sincLogReciprocal hc (hx.trans hy.1)).hasDerivWithinAt)
    (fun y hy => by
      rw [Real.norm_eq_abs]
      exact (sincLogReciprocalD_bound hc (hx.trans hy.1)).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hxp 3)
          (pow_le_pow_left₀ hxp.le hy.1 3)))
    (x+d) (by constructor <;> linarith : x+d∈Icc x (x+d))
  rw [Real.norm_eq_abs, add_sub_cancel_left] at hh
  convert hh using 1
  ring

theorem sincLogReciprocal_eq_log_ratio {c x : ℝ} (hc : 0<c) (hx : 2*c≤x) :
    sincLogReciprocal c x=Real.log (Real.sin (c/x)/(c/x)) := by
  have hxp : 0<x := by linarith
  have hu : 0<c/x := div_pos hc hxp
  have hu1 : c/x≤1/2 := (div_le_iff₀ hxp).mpr (by linarith)
  rw [Real.log_div (sin_pos_of_pos_le_half hu hu1).ne' hu.ne', Real.log_div hc.ne' hxp.ne']
  unfold sincLogReciprocal logSineReciprocal
  ring

theorem log_tau_step_correction (n d : ℕ) (hn : 0<n) (hscale : Real.pi≤(n : ℝ)) :
    |Real.log (tau n)-Real.log (tau (n+d))-
      2*(Real.log ((n+d : ℕ) : ℝ)-Real.log n)|≤Real.pi^2*(d : ℝ)/(n : ℝ)^3 := by
  have hR := sincLogReciprocal_step_bound (c := Real.pi/2) (x := (n : ℝ))
    (d := (d : ℝ)) (by positivity) (by linarith) (by positivity)
  have he0 := sincLogReciprocal_eq_log_ratio (c := Real.pi/2) (x := (n : ℝ))
    (by positivity) (by linarith)
  have he1 := sincLogReciprocal_eq_log_ratio (c := Real.pi/2) (x := ((n+d : ℕ) : ℝ))
    (by positivity) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) d])
  simp only [div_div] at he0 he1
  have he : Real.log (tau n)-Real.log (tau (n+d))-
      2*(Real.log ((n+d : ℕ) : ℝ)-Real.log n)=
      -2*(sincLogReciprocal (Real.pi/2) ((n : ℝ)+d)-sincLogReciprocal (Real.pi/2) n) := by
    rw [log_tau_exact_sine_ratio n hn, log_tau_exact_sine_ratio (n+d) (by omega), ← he0, ← he1]
    push_cast
    ring
  rw [he, abs_mul]
  norm_num only [abs_neg, abs_of_pos (show (0 : ℝ)<2 by norm_num)]
  convert mul_le_mul_of_nonneg_left hR (by norm_num : (0 : ℝ)≤2) using 1
  ring

theorem log_step_midpoint_bound {x d : ℝ} (hx : 0<x) (hd : 0≤d) (hdx : d≤x) :
    |Real.log (x+d)-Real.log x-d/(x+d/2)|≤d^3/x^3 := by
  let m := x+d/2
  let u := d/(2*m)
  have hm : 0<m := by dsimp only [m]; linarith
  have hmx : x≤m := by dsimp only [m]; linarith
  have hu : 0≤u := by dsimp only [u]; positivity
  have hu2 : u≤1/2 := by
    dsimp only [u]
    apply (div_le_iff₀ (by positivity : 0<2*m)).mpr
    dsimp only [m]
    linarith
  have hu1 : |u|<1 := by rw [abs_of_nonneg hu]; linarith
  have hp := Real.abs_log_sub_add_sum_range_le (x := -u) (by simpa using hu1) 2
  have hn := Real.abs_log_sub_add_sum_range_le (x := u) hu1 2
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_one, div_one, neg_sq,
    sub_neg_eq_add, abs_neg, show (2 : ℕ)+1=3 by omega] at hp hn
  rw [abs_of_nonneg hu] at hp hn
  have hres : |Real.log (1+u)-Real.log (1-u)-2*u|≤4*u^3 := by
    have he : Real.log (1+u)-Real.log (1-u)-2*u=
        (-u+u^2/2+Real.log (1+u))-(u+u^2/2+Real.log (1-u)) := by ring
    rw [he]
    have hh := (abs_sub _ _).trans (add_le_add hp hn)
    have hr : u^3/(1-u)≤2*u^3 := by
      apply (div_le_iff₀ (by linarith : 0<1-u)).mpr
      nlinarith [mul_nonneg (pow_nonneg hu 3) (show 0≤1-2*u by linarith)]
    linarith
  have hplus : x+d=m*(1+u) := by dsimp only [m, u]; field_simp; ring
  have hminus : x=m*(1-u) := by dsimp only [m, u]; field_simp; ring
  have hlog : Real.log (x+d)-Real.log x=Real.log (1+u)-Real.log (1-u) := by
    rw [hplus, hminus, Real.log_mul hm.ne' (by linarith : 1+u≠0),
      Real.log_mul hm.ne' (by linarith : 1-u≠0)]
    ring
  have hfrac : d/(x+d/2)=2*u := by
    dsimp only [u, m]
    field_simp
  rw [hlog, hfrac]
  apply hres.trans
  have hpow : 4*u^3=d^3/(2*m^3) := by dsimp only [u]; ring
  rw [hpow]
  apply div_le_div_of_nonneg_left (by positivity) (pow_pos hx 3)
  have hh := pow_le_pow_left₀ hx.le hmx 3
  nlinarith [pow_nonneg hm.le 3]

theorem log_tau_step_midpoint (n d : ℕ) (hn : 0<n) (hscale : Real.pi≤(n : ℝ))
    (hd : d≤n) :
    |Real.log (tau n)-Real.log (tau (n+d))-2*(d : ℝ)/((n : ℝ)+d/2)|≤
      (Real.pi^2*(d : ℝ)+2*(d : ℝ)^3)/(n : ℝ)^3 := by
  have ht := log_tau_step_correction n d hn hscale
  have hl := log_step_midpoint_bound (x := (n : ℝ)) (d := (d : ℝ))
    (by positivity) (by positivity) (by exact_mod_cast hd)
  have he : Real.log (tau n)-Real.log (tau (n+d))-2*(d : ℝ)/((n : ℝ)+d/2)=
      (Real.log (tau n)-Real.log (tau (n+d))-
        2*(Real.log ((n+d : ℕ) : ℝ)-Real.log n))+
      2*(Real.log ((n : ℝ)+d)-Real.log n-(d : ℝ)/((n : ℝ)+d/2)) := by
    push_cast
    ring
  rw [he]
  have hl2 : |2*(Real.log ((n : ℝ)+d)-Real.log n-(d : ℝ)/((n : ℝ)+d/2))|≤
      2*((d : ℝ)^3/(n : ℝ)^3) := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ)<2 by norm_num)]
    exact mul_le_mul_of_nonneg_left hl (by norm_num)
  have hh := (abs_add_le _ _).trans (add_le_add ht hl2)
  convert hh using 1
  ring

end
end BoundaryJets.NegativeEdge

namespace BoundaryJets.NegativeEdge
noncomputable section
open IsingBulk.Anisotropic.NegativeDominance
set_option maxHeartbeats 2400000

theorem modelLogReal_finiteGamma_decomposition (B0 Bn rootBn hn : ℂ) (s : ℝ)
    (n : ℕ) (j : ℝ) (hnpos : 0<n) (hnodd : Odd n) (hj : (alpha n : ℝ)<j)
    (hB : Bn≠0) (hr : rootBn≠0) (hh : hn≠0) (hs : s≠0) (hsq : rootBn^2=Bn) :
    modelLogReal Bn rootBn hn s n j=entropyPart n+
      (alpha n : ℝ)*modelQuadraticConstant B0 s-j*Real.log (tau n)-
      (((n : ℝ)-1)/2)*Real.log Real.pi+modelAdditiveConstant B0+
      gammaLogRealOrder (alpha n) j+modelAnalyticError B0 Bn hn n := by
  rw [modelLogReal_decomposition B0 Bn rootBn hn s n j hnpos hnodd hj hB hr hh hs hsq,
    gammaLogRealOrder_eq_correction (alpha n) j hj]
  ring

theorem modelLogReal_midpoint_bounded (B0 : ℂ) (s C : ℝ) (hC : 0≤C)
    (p : ℕ) (hp : 0<p) :
    ∃ D : ℝ, 0<D ∧ ∀ (B R H : ℕ→ℂ) (n : ℕ) (j : ℝ),
      2≤n → 2*p≤n → Real.pi≤(n : ℝ) → Odd n → 1≤j →
      2*(alpha (n+2*p) : ℝ)≤j → j≤(n : ℝ)^3 → s≠0 →
      (∀ k≥n, Odd k → B k≠0 ∧ R k≠0 ∧ H k≠0 ∧ (R k)^2=B k) →
      (∀ k≥n, Odd k → |modelAnalyticError B0 (B k) (H k) k|≤C) →
      |(modelLogReal (B (n+2*p)) (R (n+2*p)) (H (n+2*p)) s (n+2*p) j-
          modelLogReal (B n) (R n) (H n) s n j)/(2*p)-
        manuscriptSaddle (manuscriptCstar B0 s) ((n : ℝ)+p) j|≤D := by
  let d : ℝ := 2*p
  let a : ℝ := 3/2+Real.log 2
  let D : ℝ := 2+4*d+(Real.pi^2+2*d^2)+2*C+|a-Real.log Real.pi|/2
  have hd1 : 1≤d := by dsimp only [d]; exact_mod_cast (show 1≤2*p by omega)
  have hd : 0<d := by linarith
  have hD : 0<D := by dsimp only [D]; positivity
  refine ⟨D,hD,?_⟩
  intro B R H n j hn hdn hpi ho hj1 hAj hjn hs hgood herr
  have hnr : (2 : ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0 : ℝ)<n := by positivity
  have hdnR : d≤n := by dsimp only [d]; exact_mod_cast hdn
  have hj0 : 0≤j := by linarith
  let x : ℝ := n+p
  let A : ℝ := alpha (n+2*p)
  have hAp : 0<A := by
    have hodd := ho.add_even (even_two_mul p)
    have hh : 2*A+1=((n : ℝ)+d)^2 := by
      dsimp only [A,d]
      exact_mod_cast (two_mul_alpha_add_one _ hodd).trans (pow_two _).symm
    nlinarith
  have hjA : A<j := by change 2*A≤j at hAj; linarith
  have hjnA : (alpha n : ℝ)<j :=
    (show (alpha n : ℝ)≤A by
      dsimp only [A]
      exact_mod_cast alpha_mono (by omega : n≤n+2*p)).trans_lt hjA
  have ho' := ho.add_even (even_two_mul p)
  have hdec (k : ℕ) (hk : n≤k) (hok : Odd k) (hkj : (alpha k : ℝ)<j) :=
    modelLogReal_finiteGamma_decomposition B0 (B k) (R k) (H k) s k j
      (by omega) hok hkj (hgood k hk hok).1 (hgood k hk hok).2.1
      (hgood k hk hok).2.2.1 hs (hgood k hk hok).2.2.2
  let eE := (entropyPart (n+2*p)-entropyPart n+
    a*(d*n+d*(d-1)/2))/d
  have heE : |eE|≤1 := by
    have hh := entropyPart_step_sharp n (2*p) hn
    push_cast at hh
    change |entropyPart (n+2*p)-entropyPart n+a*(d*n+d*(d-1)/2)|≤d at hh
    dsimp only [eE]
    rw [abs_div,abs_of_pos hd]
    exact (div_le_iff₀ hd).mpr (by simpa only [one_mul] using hh)
  let eG := (gammaLogRealOrder (alpha (n+2*p)) j-gammaLogRealOrder (alpha n) j)/d+
    x*Real.log (j-(x^2-1)/2)
  have heG : |eG|≤4*d := by
    have hh := gamma_particle_step_midpoint n p hp ho hjA
    change |eG|≤d*x^2/(j-A) at hh
    apply hh.trans
    apply (div_le_iff₀ (sub_pos.mpr hjA)).mpr
    have hAe : 2*A+1=((n : ℝ)+d)^2 := by
      dsimp only [A,d]
      exact_mod_cast (two_mul_alpha_add_one _ ho').trans (pow_two _).symm
    have hxp : 0≤x := by dsimp only [x]; positivity
    have hxd : x≤(n : ℝ)+d := by dsimp only [x,d]; linarith [Nat.cast_nonneg (α := ℝ) p]
    have hxA : x^2≤4*A := by nlinarith [sq_nonneg ((n : ℝ)+d-x)]
    have hmul := mul_le_mul_of_nonneg_left hxA hd.le
    change 2*A≤j at hAj
    nlinarith [mul_nonneg hd.le (show 0≤j-2*A by linarith)]
  let eT := j/d*(Real.log (tau n)-Real.log (tau (n+2*p))-2*d/x)
  have heT : |eT|≤Real.pi^2+2*d^2 := by
    have ht := log_tau_step_midpoint n (2*p) (by omega) hpi hdn
    push_cast at ht
    have hx : (n : ℝ)+2*(p : ℝ)/2=x := by dsimp only [x]; ring
    rw [hx] at ht
    change |Real.log (tau n)-Real.log (tau (n+2*p))-2*d/x|≤
      (Real.pi^2*d+2*d^3)/(n : ℝ)^3 at ht
    have hh := mul_le_mul_of_nonneg_left ht (show 0≤j/d by positivity)
    have ht0 : |eT|≤(Real.pi^2+2*d^2)*(j/(n : ℝ)^3) := by
      dsimp only [eT]
      rw [abs_mul,abs_of_nonneg (show 0≤j/d by positivity)]
      convert hh using 1
      field_simp
    apply ht0.trans
    have hh : j/(n : ℝ)^3≤1 := (div_le_iff₀ (pow_pos hn0 3)).mpr (by simpa using hjn)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (by positivity : 0≤Real.pi^2+2*d^2)
  let eH := (modelAnalyticError B0 (B (n+2*p)) (H (n+2*p)) (n+2*p)-
    modelAnalyticError B0 (B n) (H n) n)/d
  have heH : |eH|≤2*C := by
    have hh := (abs_sub _ _).trans (add_le_add (herr (n+2*p) (by omega) ho') (herr n le_rfl ho))
    dsimp only [eH]
    rw [abs_div,abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg hC (show 0≤d-1 by linarith)]
  have ha := alpha_even_step n p ho
  rw [Nat.add_assoc] at ha
  have har : (alpha (n+2*p) : ℝ)=alpha n+d*x := by
    rw [ha]
    dsimp only [d,x]
    push_cast
    ring
  have hform : (modelLogReal (B (n+2*p)) (R (n+2*p)) (H (n+2*p)) s (n+2*p) j-
      modelLogReal (B n) (R n) (H n) s n j)/d-
      manuscriptSaddle (manuscriptCstar B0 s) x j=
      eE+eG+eT+eH+(a-Real.log Real.pi)/2 := by
    rw [hdec (n+2*p) (by omega) ho' hjA,hdec n le_rfl ho hjnA,har,
      manuscriptSaddle,manuscriptCstar_eq]
    dsimp only [eE,eG,eT,eH,a,d,x]
    push_cast
    field_simp
    ring
  change |_ /d-manuscriptSaddle (manuscriptCstar B0 s) x j|≤D
  rw [hform]
  have hsum : |eE+eG+eT+eH+(a-Real.log Real.pi)/2|≤
      |eE|+|eG|+|eT|+|eH|+|a-Real.log Real.pi|/2 := by
    have h0 := abs_add_le (eE+eG+eT+eH) ((a-Real.log Real.pi)/2)
    have h1 := abs_add_le (eE+eG+eT) eH
    have h2 := abs_add_le (eE+eG) eT
    have h3 := abs_add_le eE eG
    rw [abs_div,abs_of_pos (show (0 : ℝ)<2 by norm_num)] at h0
    linarith
  dsimp only [D]
  linarith

end
end BoundaryJets.NegativeEdge

namespace BoundaryJets.NegativeEdge
noncomputable section
open Filter IsingBulk.Anisotropic.NegativeDominance
open scoped Topology
set_option maxHeartbeats 1400000

theorem physical_model_midpoint_bounded (B rootB : ℂ→ℂ) (phi : ℝ)
    (hB : AnalyticAt ℂ B 0) (hB0 : B 0≠0)
    (hr : ContinuousAt rootB 0) (hr0 : rootB 0≠0)
    (hsq : ∀ᶠ t in 𝓝 (0 : ℂ),rootB t^2=B t) (hphi : Real.sin phi≠0)
    (p : ℕ) (hp : 0<p) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ n : ℕ in atTop, Odd n → ∀ j : ℕ,
      1≤j → 2*alpha (n+2*p)≤j → (j : ℝ)≤(n : ℝ)^3 →
      |(Real.log ‖physicalModel B rootB phi (n+2*p) j‖-
          Real.log ‖physicalModel B rootB phi n j‖)/(2*p)-
        manuscriptSaddle (manuscriptCstar (B 0) (Real.sin phi)) ((n : ℝ)+p) j|≤D := by
  obtain ⟨C,hC,he⟩ := LinIsing.UISDC.Negative.WindingSeries.physical_model_error_from_series B phi hB hB0
  have hb := tau_complex_tendsto_zero.eventually (hB.continuousAt.eventually_ne hB0)
  have hroot := tau_complex_tendsto_zero.eventually (hr.eventually_ne hr0)
  have hh := hessianFactor_eventually_nonzero B phi hB
  have hsquare := tau_complex_tendsto_zero.eventually hsq
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.and (hroot.and (hh.and (hsquare.and he))))
  obtain ⟨D,hD,hstep⟩ := modelLogReal_midpoint_bounded (B 0) (Real.sin phi) C hC.le p hp
  refine ⟨D,hD,?_⟩
  have hpi : ∀ᶠ n : ℕ in atTop,Real.pi≤(n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop Real.pi)
  filter_upwards [eventually_ge_atTop (max N (max 2 (2*p))),hpi] with n hn hnp ho j hj1 hAj hjn
  have hnN : N≤n := (le_max_left _ _).trans hn
  have hn2 : 2≤n := by omega
  have hnd : 2*p≤n := by omega
  have hstep' := hstep (fun k => B (tau k)) (fun k => rootB (tau k))
    (fun k => hessianFactor (B (tau k)) (Real.cos phi) (Real.sin phi) k)
    n j hn2 hnd hnp ho (by exact_mod_cast hj1) (by exact_mod_cast hAj) hjn hphi
    (fun k hk _ => by
      have ht := hN k (hnN.trans hk)
      exact ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1⟩)
    (fun k hk hok => (hN k (hnN.trans hk)).2.2.2.2 hok)
  have hα : alpha (n+2*p)<j := by omega
  have hα0 : alpha n<j := (alpha_mono (by omega : n≤n+2*p)).trans_lt hα
  have h0 := hN n hnN
  have h1 := hN (n+2*p) (by omega)
  rw [modelLogReal_nat _ _ _ _ _ _ (by omega) hα h1.1 h1.2.1 h1.2.2.1 hphi,
    modelLogReal_nat _ _ _ _ _ _ (by omega) hα0 h0.1 h0.2.1 h0.2.2.1 hphi] at hstep'
  exact hstep'

end
end BoundaryJets.NegativeEdge
