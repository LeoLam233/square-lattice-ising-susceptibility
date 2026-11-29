import IsingCommon.UISDCLocalMidpointIncrement
import IsingCommon.UISDCLocalModelIntegerPowers
import IsingCommon.UISDCLocalUniformMiddle
import IsingCommon.UISDCLocalHalfJetGrowth

/-! The two factorials occurring in the actual winding measure.
The first estimate retains the quadratic constant needed for the model. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter
open scoped Topology BigOperators

theorem factorial_product_stirling :
    ∃ D>0,∀ n : ℕ,2≤n →
      |Real.log (factorialProduct n)-(n:ℝ)^2/2*Real.log n+
        (3/4+Real.log 2/2)*(n:ℝ)^2|≤D*((n:ℝ)+2) := by
  let k : ℝ := 3/2+Real.log 2
  let e := IsingBulk.Anisotropic.NegativeDominance.entropyPart 2
  let D := 3+|e|+|k|
  refine ⟨D,by dsimp only [D];positivity,?_⟩
  intro n hn
  let m := n-2
  have hnm : 2+m=n := by dsimp only [m];omega
  have hR : (2:ℝ)≤n := by exact_mod_cast hn
  have hm : (m:ℝ)=(n:ℝ)-2 := by dsimp only [m];rw [Nat.cast_sub hn];norm_num
  have h := BoundaryJets.NegativeEdge.entropyPart_step_sharp 2 m (by decide)
  rw [hnm] at h
  change |IsingBulk.Anisotropic.NegativeDominance.entropyPart n-e+
    k*((m:ℝ)*2+(m:ℝ)*((m:ℝ)-1)/2)|≤(m:ℝ) at h
  rw [hm] at h
  let A := IsingBulk.Anisotropic.NegativeDominance.entropyPart n-e+
    k*(((n:ℝ)-2)*2+((n:ℝ)-2)*((n:ℝ)-2-1)/2)
  have hA : |A|≤(n:ℝ)-2 := h
  have hlog : |Real.log (n:ℝ)|≤n := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (sub_le_self _ zero_le_one)
  have hid : Real.log (factorialProduct n)-(n:ℝ)^2/2*Real.log n+
      (3/4+Real.log 2/2)*(n:ℝ)^2=A-Real.log n+e+k*((n:ℝ)+2)/2 := by
    unfold A IsingBulk.Anisotropic.NegativeDominance.entropyPart IsingBulk.Anisotropic.NegativeDominance.particleLog
    change Real.log (factorialProduct n)-_+_=Real.log (factorialProduct n)-_-e+_-Real.log n+e+_
    dsimp only [k]
    ring
  have he' : |e|≤|e| *((n:ℝ)+2) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  have hk' : 0≤|k| *((n:ℝ)+2) := mul_nonneg (abs_nonneg _) (by linarith)
  rw [hid]
  calc
    _≤|A-Real.log n+e|+|k*((n:ℝ)+2)/2| := abs_add_le _ _
    _≤(|A|+|Real.log n|+|e|)+|k| *((n:ℝ)+2)/2 := by
      rw [abs_div,abs_mul,abs_of_nonneg (by linarith : 0≤(n:ℝ)+2),abs_of_pos (by norm_num : (0:ℝ)<2)]
      have hab : |A-Real.log (n:ℝ)|≤|A|+|Real.log n| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le A (-Real.log (n:ℝ))
      exact add_le_add ((abs_add_le _ _).trans (add_le_add hab le_rfl)) le_rfl
    _≤D*((n:ℝ)+2) := by dsimp only [D];nlinarith only [hA,hlog,he',hk',hR]

theorem shape_gamma_stirling :
    ∃ D>0,∀ n : ℕ,2≤n → Odd n →
      |Real.log (Real.Gamma (alpha n+1))-(n:ℝ)^2*Real.log n|≤D*(n:ℝ)^2 := by
  refine ⟨2+Real.log 4,by have := Real.log_nonneg (by norm_num : (1:ℝ)≤4);linarith,?_⟩
  intro n hn ho
  let a := integerShape n
  let N : ℝ := n
  have hN : 2≤N := by dsimp only [N];exact_mod_cast hn
  have hNpos : 0<N := by linarith
  have hNsq : 4≤N^2 := by nlinarith only [hN,sq_nonneg (N-2)]
  have ha : (a:ℝ)=alpha n := odd_integer_shape ho
  have he : 2*(a:ℝ)+1=N^2 := by rw [ha];unfold alpha;ring
  have ha₁ : 1≤a := by exact_mod_cast (show 1≤(a:ℝ) by linarith only [he,hNsq])
  have hap : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have hlog₁ := Real.log_le_log (div_pos (sq_pos_of_pos hNpos) (by norm_num: (0:ℝ)<4))
    (show N^2/4≤(a:ℝ) by linarith only [he,hNsq])
  have hlog₂ := Real.log_le_log hap (show (a:ℝ)≤N^2 by linarith only [he,hap])
  rw [Real.log_div (pow_ne_zero _ hNpos.ne') (by norm_num),Real.log_pow] at hlog₁
  rw [Real.log_pow] at hlog₂
  have hl := mul_le_mul_of_nonneg_left hlog₁ (sq_nonneg N)
  have hu := mul_le_mul_of_nonneg_left hlog₂ (sq_nonneg N)
  norm_num at hl hu
  obtain ⟨hs₁,hs₂⟩ := BoundaryJets.NegativeEdge.factorial_stirling_remainder_bounds a ha₁
  have hc : (a:ℝ)+1/2=N^2/2 := by linarith only [he]
  rw [hc] at hs₁ hs₂
  rw [←ha,Real.Gamma_nat_eq_factorial,abs_le]
  change -((2+Real.log 4)*N^2)≤Real.log (a.factorial:ℝ)-N^2*Real.log N ∧
         Real.log (a.factorial:ℝ)-N^2*Real.log N≤(2+Real.log 4)*N^2
  have hlog₄ : 0≤N^2*Real.log 4 := mul_nonneg (sq_nonneg N) (Real.log_nonneg (by norm_num))
  constructor <;> nlinarith only [hs₁,hs₂,hl,hu,he,hNsq,hap,hlog₄]

end
end LinIsing.UISDC.Negative

/-! Uniform cost of the growing integer shift in the model Gamma ratio. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter
open scoped Topology BigOperators

theorem integer_gamma_cost {a j : ℕ} (hj : 0<j) (haj : 2*a≤j) :
    |Real.log (Real.Gamma ((j:ℝ)+1-a)/Real.Gamma ((j:ℝ)+1))+(a:ℝ)*Real.log j|
      ≤2*(a:ℝ)^2/(j:ℝ) := by
  let J : ℝ := j
  let A : ℝ := a
  have hJ : 0<J := by dsimp only [J];exact_mod_cast hj
  have hA : 0≤A := Nat.cast_nonneg _
  have hAj : 2*A≤J := by dsimp only [A,J];exact_mod_cast haj
  have hratio := IsingBulk.Anisotropic.NegativeDominance.log_gamma_jet_ratio a j (by omega) hj
  rw [hratio,show -(a:ℝ)*Real.log j-(∑ m∈Finset.range a,Real.log (1-(m:ℝ)/j))+(a:ℝ)*Real.log j=
    -(∑ m∈Finset.range a,Real.log (1-(m:ℝ)/j)) by ring,abs_neg]
  have hlocal (m : ℕ) (hm : m∈Finset.range a) : |Real.log (1-(m:ℝ)/J)|≤2*A/J := by
    have hma : (m:ℝ)≤A := by dsimp only [A];exact_mod_cast (Finset.mem_range.mp hm).le
    have h₀ : (0:ℝ)≤m/J := div_nonneg (Nat.cast_nonneg _) hJ.le
    have h₁ : 1/2≤1-(m:ℝ)/J := by
      have h := (div_le_iff₀ hJ).mpr (by linarith only [hAj,hma] : (m:ℝ)≤1/2*J)
      linarith
    have H := BoundaryJets.NegativeEdge.log_difference_lower_bound (m:=1/2)
      (by norm_num) h₁ (by norm_num : (1/2:ℝ)≤1)
    rw [Real.log_one,sub_zero,show 1-(m:ℝ)/J-1= -((m:ℝ)/J) by ring,abs_neg,abs_of_nonneg h₀] at H
    exact H.trans (calc
      (m:ℝ)/J/(1/2)=2*((m:ℝ)/J) := by ring
      _≤2*(A/J) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hma hJ.le) (by norm_num)
      _=2*A/J := by ring)
  calc
    _≤∑ m∈Finset.range a,|Real.log (1-(m:ℝ)/J)| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ _m∈Finset.range a,2*A/J := Finset.sum_le_sum hlocal
    _=_ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul];dsimp only [A,J];ring

end
end LinIsing.UISDC.Negative

/-! Exact outer-window losses. The same threshold cuts the small and
large particle orders; the large side keeps a summable Gaussian factor. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter
open scoped Topology BigOperators

def envelopeExponent (C J x : ℝ) :=
  J*Real.log x-x*Real.log x/4+C*x+C*J+C

def envelopeConstant := Real.log (4/Real.pi^2)-1

theorem upper_scale_as_window {j : ℕ} (hj : 1<j) :
    upperLogScale j=(j:ℝ)*(Real.log ((j:ℝ)/Real.log j)+envelopeConstant) := by
  have hJ : (1:ℝ)<j := by exact_mod_cast hj
  rw [upperLogScale,Real.log_div (by linarith : (j:ℝ)≠0) (Real.log_pos hJ).ne']
  unfold envelopeConstant
  ring

theorem eventually_log_fraction {a : ℝ} (ha : 0<a) :
    ∀ᶠ t : ℝ in atTop,0<t ∧ Real.log t≤a*t := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.eventually_le_const ha
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t ht hp
  exact ⟨hp,(div_le_iff₀ hp).mp ht⟩

theorem discard_exponents {C : ℝ} (hC : 0<C) :
    ∃ θ>0,θ<1/8 ∧ ∀ᶠ j : ℕ in atTop,1<j ∧
      (∀ x : ℝ,1≤x → x≤θ*((j:ℝ)/Real.log j) →
        envelopeExponent C j x≤upperLogScale j-2*(j:ℝ)) ∧
      (∀ x : ℝ,((j:ℝ)/Real.log j)/θ≤x →
        envelopeExponent C j x≤upperLogScale j-2*(j:ℝ)-x*Real.log j/10) := by
  let t := envelopeConstant
  obtain ⟨V₀,hV₀⟩ := eventually_atTop.mp (eventually_log_fraction (by norm_num : (0:ℝ)<1/20))
  let V := max 1 (max V₀ (20*(2+2*C+|t|)))
  have hV₁ : 1≤V := le_max_left _ _
  have hV : 0<V := zero_lt_one.trans_le hV₁
  have hV₂ : V₀≤V := (le_max_left _ _).trans (le_max_right _ _)
  have hV₃ : 20*(2+2*C+|t|)≤V := (le_max_right _ _).trans (le_max_right _ _)
  let θ := min (1/16) (min (Real.exp (t-2-3*C)) V⁻¹)
  have hθ : 0<θ := lt_min (by norm_num) (lt_min (Real.exp_pos _) (inv_pos.mpr hV))
  have hθ₁ : θ≤1 := (min_le_left _ _).trans (by norm_num : (1/16:ℝ)≤1)
  have hθe : Real.log θ≤t-2-3*C := (Real.log_le_log hθ ((min_le_right _ _).trans (min_le_left _ _))).trans_eq (Real.log_exp _)
  have hθv : θ≤V⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨θ,hθ,(min_le_left _ _).trans_lt (by norm_num : (1/16:ℝ)<1/8),?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hL.eventually_ge_atTop (max 1 (40*C)),
    hL.eventually (eventually_log_fraction (by norm_num : (0:ℝ)<1/10))] with j hj hL' hloglog
  let J : ℝ := j
  let L := Real.log J
  let X := J/L
  have hJ₁ : 1≤J := by dsimp only [J];exact_mod_cast (show 1≤j by omega)
  have hJ : 0<J := zero_lt_one.trans_le hJ₁
  have hL₁ : 1≤L := (le_max_left _ _).trans hL'
  have hL₄ : 40*C≤L := (le_max_right _ _).trans hL'
  have hLpos : 0<L := zero_lt_one.trans_le hL₁
  have hX : 0<X := div_pos hJ hLpos
  have hXJ : X≤J := div_le_self hJ.le hL₁
  have hlogX : Real.log X=L-Real.log L := Real.log_div hJ.ne' hLpos.ne'
  have he : upperLogScale j=J*(Real.log X+t) := upper_scale_as_window (by omega)
  have hCJ : C≤C*J := le_mul_of_one_le_right hC.le hJ₁
  refine ⟨by omega,?_,?_⟩
  · intro x hx hcut
    have hxp : 0<x := zero_lt_one.trans_le hx
    have h₁ : Real.log x≤Real.log θ+Real.log X := (Real.log_le_log hxp hcut).trans_eq (Real.log_mul hθ.ne' hX.ne')
    have h₂ : x≤J := hcut.trans ((mul_le_of_le_one_left hX.le hθ₁).trans hXJ)
    have hln : 0≤x*Real.log x := mul_nonneg hxp.le (Real.log_nonneg hx)
    rw [he]
    change J*Real.log x-x*Real.log x/4+C*x+C*J+C≤_
    nlinarith only [mul_le_mul_of_nonneg_left (h₁.trans (add_le_add hθe (le_refl (Real.log X)))) hJ.le,
      mul_le_mul_of_nonneg_left h₂ hC.le,hln,hCJ]
  · intro x hcut
    change X/θ≤x at hcut
    have hXx : X≤x := (le_div_self hX.le hθ hθ₁).trans hcut
    have hxp := hX.trans_le hXx
    have hlnx := Real.log_le_log hX hXx
    rw [hlogX] at hlnx
    have hqx : L/5≤Real.log x/4-C := by
      have hll : Real.log L≤1/10*L := hloglog.2
      linarith only [hlnx,hL₄,hll]
    let v := x/X
    have hVp : V≤v := by
      have hθV := (le_inv_comm₀ hθ hV).mp hθv
      apply hθV.trans
      apply (le_div_iff₀ hX).mpr
      simpa only [div_eq_mul_inv,mul_comm] using hcut
    have hlogv := (hV₀ v (hV₂.trans hVp)).2
    have hlogx : Real.log x=Real.log X+Real.log v := by
      calc
      Real.log x=Real.log (X*v) := congrArg Real.log (by dsimp only [v];field_simp)
      _=_ := Real.log_mul hX.ne' (hV.trans_le hVp).ne'
    have hxL : x*L=J*v := by dsimp only [v,X];field_simp
    have hvt : Real.log v-v/10+2*C≤t-2 := by
      linarith only [hlogv,hV₃.trans hVp,neg_le_abs t]
    have hscale := mul_le_mul_of_nonneg_left hvt hJ.le
    have hxscale := mul_le_mul_of_nonneg_left hqx hxp.le
    rw [he]
    change J*Real.log x-x*Real.log x/4+C*x+C*J+C≤_
    nlinarith only [hscale,hxscale,hCJ,hxL,congrArg (J*·) hlogx]

theorem analytic_remainder_discard {D : ℝ} (hD : 0<D) :
    ∀ᶠ j : ℕ in atTop,
      (j:ℝ)/2*Real.log (j+2)+D*(j:ℝ)+D≤upperLogScale j-2*(j:ℝ) := by
  let h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  let t := envelopeConstant
  filter_upwards [eventually_ge_atTop (2:ℕ),
    h.eventually_ge_atTop (4*(2+2*D+|t|+Real.log 3/2)),
    h.eventually (eventually_log_fraction (by norm_num : (0:ℝ)<1/4))] with j hj hL hll
  let J : ℝ := j
  let L := Real.log J
  have hJ₁ : 1≤J := by dsimp only [J];exact_mod_cast (show 1≤j by omega)
  have hJ := zero_lt_one.trans_le hJ₁
  have hlog : Real.log (J+2)≤Real.log 3+L := (Real.log_le_log (by linarith only [hJ] : 0<J+2)
    (by linarith only [hJ₁] : J+2≤3*J)).trans_eq (Real.log_mul (by norm_num) hJ.ne')
  have ht : Real.log L≤1/4*L := hll.2
  have hD' := le_mul_of_one_le_right hD.le hJ₁
  have hb : (Real.log 3+L)/2+2*D≤L-Real.log L+t-2 := by
    change 4*(2+2*D+|t|+Real.log 3/2)≤L at hL
    linarith only [hL,ht,neg_le_abs t]
  change J/2*Real.log (J+2)+D*J+D≤J*(L-Real.log L+Real.log (4/Real.pi^2)-1)-2*J
  rw [show L-Real.log L+Real.log (4/Real.pi^2)-1=L-Real.log L+t by dsimp only [t,envelopeConstant];ring]
  nlinarith only [mul_le_mul_of_nonneg_left hb hJ.le,mul_le_mul_of_nonneg_left hlog hJ.le,hD']

end
end LinIsing.UISDC.Negative
