import IsingCommon.UISDCLocalPhysicalWindingBounds
import IsingCommon.UISDCLocalNeutralModel
import IsingCommon.UISDCLocalWindingRootCommon
import IsingCommon.UISDCLocalNonzeroModel

/-! Exact comparison of the upper beta integral with the neutral
manuscript model. The dependence on the odd winding is retained. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Real Complex
open scoped BigOperators Topology

theorem rough_constant_at_center {n : ℕ} (hn : 0<n) {B : ℂ} (hB : B≠0) {u : ℝ} (_hu : 0<u) :
    roughDensityConstant n B u/(n:ℝ)=
      (‖B‖/u)*(‖B‖^(alpha n-1/2))/centerDen n u := by
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  have hB' := norm_pos_iff.mpr hB
  have hsq : 1≤n^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hn.ne')
  have hU : u^(n^2)=u^(n^2-1)*u := by rw [←pow_succ,show n^2-1+1=n^2 by omega]
  have hBpow : ‖B‖^((n:ℝ)^2/2)=(‖B‖^(alpha n-1/2))*‖B‖ := by
    rw [show (n:ℝ)^2/2=alpha n-1/2+1 by unfold alpha;ring,Real.rpow_add hB',Real.rpow_one]
  unfold roughDensityConstant centerDen
  rw [hU,hBpow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem winding_power_identity {d : ℕ} (u : ℤ) (j : ℕ) {l : ℝ} (hl : 0<l) :
    let n := d+1
    let N : ℝ := n
    let w := |(oddLift u:ℝ)|
    let a := alpha n
    (2*N/l)^(j+1)*(windingMass d u)^(a-(j:ℝ)-1)=
      (2*N)^a*(neutralTau n)^(a-(j:ℝ)-1)*l⁻¹^(j+1)*w^(-2*((j:ℝ)+1-a)) := by
  dsimp only
  let n := d+1
  let N : ℝ := n
  let w := |(oddLift u:ℝ)|
  let a := alpha n
  have hN : 0<N := by dsimp [N,n];positivity
  have hw : 0<w := abs_pos.mpr (by
    exact_mod_cast (show oddLift u≠0 by unfold oddLift;omega))
  have ht : 0<neutralTau n := by unfold neutralTau;positivity
  have hm : windingMass d u=(2*N)*neutralTau n*w^2 := by
    dsimp only [windingMass,neutralTau,w]
    rw [sq_abs]
    change Real.pi^2*(oddLift u:ℝ)^2/N=2*N*(Real.pi^2/(2*N^2))*(oddLift u:ℝ)^2
    field_simp
  change (2*N/l)^(j+1)*(windingMass d u)^(a-(j:ℝ)-1)=
    (2*N)^a*(neutralTau n)^(a-(j:ℝ)-1)*l⁻¹^(j+1)*w^(-2*((j:ℝ)+1-a))
  rw [hm]
  apply Real.strictMonoOn_log.injOn
  · change 0<(2*N/l)^(j+1)*((2*N)*neutralTau n*w^2)^(a-(j:ℝ)-1)
    positivity
  · change 0<(2*N)^a*(neutralTau n)^(a-(j:ℝ)-1)*l⁻¹^(j+1)*w^(-2*((j:ℝ)+1-a))
    positivity
  simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_rpow,Real.log_pow,Real.log_inv]
  push_cast
  ring

theorem neutral_winding_comparison {s d : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) (σ K c C : ℝ) (hkσ : 0<1-K*σ) (j : ℕ) (u : ℤ) :
    let n := d+1
    let v := Real.sin (phase F)
    let w := |(oddLift u:ℝ)|
    roughWindingScale F η n j σ K c C*roughBetaValue n j (windingMass d u)=
      (‖F.chart 0 η‖/(2*c*v))*neutralModel F η n j*Real.exp (C*(n:ℝ)*σ)*
        (1-K*σ)⁻¹^(j+1)*w^(-2*((j:ℝ)+1-alpha n)) := by
  let n := d+1
  let N : ℝ := n
  let b := ‖F.chart 0 η‖
  let v := Real.sin (phase F)
  let w := |(oddLift u:ℝ)|
  let a := alpha n
  let P := (2*N/(1-K*σ))^(j+1)
  let Q := (windingMass d u)^(a-(j:ℝ)-1)
  let G := fullGaussian n
  let H := roughDensityConstant n (F.chart 0 η) v
  let L := Real.exp (C*N*σ)
  let T := (neutralTau n)^(a-(j:ℝ)-1)
  let W := w^(-2*((j:ℝ)+1-a))
  let γ := Real.Gamma ((j:ℝ)+1-a)/Real.Gamma ((j:ℝ)+1)
  have hN : 0<n := Nat.succ_pos d
  have hB := Complex.slitPlane_ne_zero (admissible_chart_slit hF hη)
  have hv := admissible_sine_pos hF
  have hconst : H/N=(b/v)*b^(a-1/2)/centerDen n v := rough_constant_at_center hN hB hv
  have hpow : P*Q=(2*N)^a*T*(1-K*σ)⁻¹^(j+1)*W := winding_power_identity u j hkσ
  have hdbl : 4*(G*(2*N)^a)/centerDen n v=modelScale n v := doubled_gaussian_scale hN hv
  have hM : neutralModel F η n j=modelScale n v*b^(a-1/2)*T*γ := by unfold neutralModel commonModelAmplitude;simp only [one_rpow,mul_one];rfl
  change roughWindingScale F η n j σ K c C*roughBetaValue n j (windingMass d u)=
    b/(2*c*v)*neutralModel F η n j*L*(1-K*σ)⁻¹^(j+1)*W
  have hR : roughWindingScale F η n j σ K c C*roughBetaValue n j (windingMass d u)=
      (2/c)*(H/N)*L*G*(P*Q)*γ := by
    dsimp only [roughWindingScale,roughBetaValue,H,N,v,P,Q,L,a,G,γ]
    ring
  rw [hR,hpow,hconst,hM,←hdbl]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end LinIsing.UISDC.Negative

/-! The loss for all |w|≥3, including the simultaneous cost of the
number of windings and the neutral-to-complex model ratio. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Real
open scoped BigOperators Topology

theorem small_cutoff_log {k σ : ℝ} (hk : 0<k) (_hσ : 0<σ) (hb : σ≤1/(4*k)) :
    0<1-k*σ ∧ Real.log (1-k*σ)⁻¹<Real.log 3/2 := by
  have h := (le_div_iff₀ (by positivity : 0<4*k)).mp hb
  have h₀ : 0<1-k*σ := by nlinarith only [h]
  have hi : (1-k*σ)⁻¹≤4/3 := (inv_le_iff_one_le_mul₀ h₀).mpr (by nlinarith only [h])
  have hlog := Real.log_le_log (inv_pos.mpr h₀) hi
  have hsq := Real.log_lt_log (sq_pos_of_pos (by norm_num : 0<(4/3:ℝ))) (show (4/3:ℝ)^2<3 by norm_num)
  rw [Real.log_pow] at hsq
  exact ⟨h₀,by linarith only [hlog,hsq]⟩

theorem higher_winding_log_margin {θ A σ C D l : ℝ} (hθ : 0<θ) (_ha : 0<A) (hσ : 0<σ)
    (hC : 0<C) (hD : 0<D) (hl : l≤Real.log 3/2) (m : ℕ) :
    ∀ᶠ j : ℕ in atTop, 1<j ∧ ∀ n : ℕ,middle θ n j → m≤n ∧ 2*integerShape n≤j ∧
      let N : ℝ := n
      let J : ℝ := j
      Real.log (2*N+3)+Real.log A + D*(1+J/N^2)+C*N*σ+(J+1)*l-
        2*(J+1-alpha n)*Real.log 3≤-J*Real.log 3 := by
  let l₃ := Real.log 3
  have h₃ : 0<l₃ := Real.log_pos (by norm_num)
  let K := |Real.log A|+2*D+C*σ+l₃+6
  have hK : 0<K := by dsimp only [K];positivity
  let e := l₃/(2*K)
  have he : 0<e := by dsimp only [e];positivity
  have hek : K*e=l₃/2 := by dsimp only [e];field_simp
  filter_upwards [full_middle_cost hθ he (max 2 m)] with j hj
  refine ⟨hj.1,?_⟩
  intro n hmid
  obtain ⟨hn,haj,hcost⟩ := hj.2 n hmid
  have hn₂ : 2≤n := (le_max_left _ _).trans hn
  let N : ℝ := n
  let J : ℝ := j
  have hN : 2≤N := by dsimp only [N];exact_mod_cast hn₂
  have hJ : 0<J := by dsimp only [J];exact_mod_cast (show 0<j by omega)
  have hJ₁ : 0≤J+1 := by linarith
  have hNs : N≤N^2 := by nlinarith only [hN,sq_nonneg (N-1)]
  have hs₁ : 1≤N^2 := by linarith only [hNs,hN]
  have hL : 0≤N*Real.log N := mul_nonneg (by linarith only [hN]) (Real.log_nonneg (by linarith only [hN]))
  have h₄ : 0≤N^4/J := div_nonneg (by positivity) hJ.le
  have hcost' : N^2+J/N^2≤e*J := by
    change N^2+N*Real.log N+N^4/J+J/N^2≤e*J at hcost
    linarith only [hcost,hL,h₄]
  have hmargin := mul_le_mul_of_nonneg_left hcost' hK.le
  rw [←mul_assoc,hek] at hmargin
  have hlogN : Real.log (2*N+3)≤2*N+3 := (Real.log_le_sub_one_of_pos (by linarith only [hN])).trans (sub_le_self _ zero_le_one)
  have hlA := (le_abs_self (Real.log A)).trans (le_mul_of_one_le_right (abs_nonneg _) hs₁)
  have hD1 := le_mul_of_one_le_right hD.le hs₁
  have hCN := mul_le_mul_of_nonneg_left hNs (mul_nonneg hC.le hσ.le)
  have hα : 2*alpha n≤N^2 := by change 2*((N^2-1)/2)≤N^2;linarith
  have hα₃ := mul_le_mul_of_nonneg_right hα h₃.le
  have hl' := mul_le_mul_of_nonneg_left hl hJ₁
  have hinv : 0≤J/N^2 := div_nonneg hJ.le (sq_nonneg _)
  have H : 0≤(|Real.log A|+D+C*σ+l₃+6)*(J/N^2) :=
    mul_nonneg (by positivity) hinv
  refine ⟨(le_max_right _ _).trans hn,haj,?_⟩
  change Real.log (2*N+3)+Real.log A+D*(1+J/N^2)+C*N*σ+(J+1)*l-
    2*(J+1-alpha n)*l₃≤-J*l₃
  dsimp only [K] at hmargin
  nlinarith only [hmargin,hlogN,hlA,hD1,hCN,hα₃,hl',hNs,hs₁,H,h₃.le,mul_nonneg hD.le (sq_nonneg N)]

end
end LinIsing.UISDC.Negative

/-! The sum of all remaining physical windings is exponentially small
relative to the full complex model on the whole middle window. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Real Complex BoundaryJets.Tails
open scoped BigOperators Topology

theorem higher_winding_count {d : ℕ} {σ : ℝ} (hσ : 0<σ) (h1 : σ≤1) :
    let V := (transferLiftIndices d).filter (fun k=>windingMass d k<σ ∧ k≠0 ∧ k≠-1)
    (V.card:ℝ)≤2*((d+1:ℕ):ℝ)+3 := by
  let N : ℝ := d+1
  have hN : 1≤N := by dsimp only [N];exact_mod_cast Nat.succ_pos d
  have hV := winding_count (d:=d) hσ
  have hsub := Finset.card_le_card (show ((transferLiftIndices d).filter (fun k=>windingMass d k<σ ∧ k≠0 ∧ k≠-1))⊆
      (transferLiftIndices d).filter (fun k=>windingMass d k<σ) from
    fun k hk=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2.1⟩)
  have hπ : 1≤Real.pi^2 := by nlinarith only [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  have hn' : 0≤N := zero_le_one.trans hN
  have hNsq : N≤N^2 := by nlinarith only [hN,sq_nonneg (N-1)]
  have hrad : Real.sqrt (N*σ/Real.pi^2)≤N := (Real.sqrt_le_iff).mpr ⟨hn',(div_le_self (mul_nonneg hn' hσ.le) hπ).trans
    ((mul_le_of_le_one_right hn' h1).trans hNsq)⟩
  have hc : ⌈Real.sqrt (((d+1:ℕ):ℝ)*σ/Real.pi^2)⌉₊≤d+1 := Nat.ceil_le.mpr (by simpa only [N,Nat.cast_add,Nat.cast_one] using hrad)
  dsimp only
  exact_mod_cast (show ((transferLiftIndices d).filter (fun k=>windingMass d k<σ ∧ k≠0 ∧ k≠-1)).card≤2*(d+1)+3 by omega)

theorem physical_higher_windings {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ}
    (hη : η∈parameterSet F) {K : ℝ} (hK : 0<K) :
    ∃ S>0,∀ σ∈Ioc (0:ℝ) S,∀ r : ℝ,selectedPoleOn F η r σ K → ∀ θ>0,
      ∀ᶠ j : ℕ in atTop,∀ d : ℕ,Odd (d+1) → F.denominator∣d+1 → middle θ (d+1) j →
        (∑ k∈(transferLiftIndices d).filter (fun k=>windingMass d k<σ ∧ k≠0 ∧ k≠-1),
          ‖physicalWindingPole F η r σ j d k‖)≤‖model F η (d+1) j‖*Real.exp (-(j:ℝ)*Real.log 3) := by
  obtain ⟨S₀,hS₀,c,hc,C,hC,H⟩ := physical_winding_bounds hF hη hK
  obtain ⟨D,hD,hM⟩ := neutral_model_log_cost hF hη
  have hz := Complex.slitPlane_ne_zero (admissible_chart_slit hF hη)
  have hs := admissible_sine_pos hF
  let v := Real.sin (phase F)
  let b := ‖F.chart 0 η‖
  let A := b/(2*c*v)
  have hb : 0<b := norm_pos_iff.mpr hz
  have hA : 0<A := by dsimp only [A,v];positivity
  let S := min (min S₀ 1) (1/(4*K))
  have hS : 0<S := lt_min (lt_min hS₀ zero_lt_one) (by positivity)
  refine ⟨S,hS,?_⟩
  intro σ hσ r hsel θ hθ
  obtain ⟨hkσ,hl⟩ := small_cutoff_log hK hσ.1 (hσ.2.trans (min_le_right _ _))
  have hσ₀ := hσ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσ₁ := hσ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp hM
  have hM' := physical_model_eventually_ne_zero hF hη
  obtain ⟨m₁,hm₁⟩ := eventually_atTop.mp hM'
  filter_upwards [higher_winding_log_margin hθ hA hσ.1 hC hD hl.le (max m₀ m₁)] with j hj
  intro d ho hd hmid
  let n := d+1
  let N : ℝ := n
  let J : ℝ := j
  let V := (transferLiftIndices d).filter (fun k=>windingMass d k<σ ∧ k≠0 ∧ k≠-1)
  let l := (1-K*σ)⁻¹
  let M₀ := neutralModel F η n j
  let M := ‖model F η n j‖
  let a := alpha n
  let P := A*M₀*Real.exp (C*N*σ)*l^(j+1)*(3:ℝ)^(-2*(J+1-a))
  obtain ⟨hm,haj,hdecay⟩ := hj.2 n hmid
  have hn : 0<n := Nat.succ_pos d
  have hN : 0<N := by dsimp only [N];exact_mod_cast hn
  have haj' : a≤J := by
    rw [show a=(integerShape n:ℝ) from (odd_integer_shape ho).symm]
    exact Nat.cast_le.mpr (show integerShape n≤j by omega)
  have hg : a<J+1 := by linarith
  have hMpos : 0<M := norm_pos_iff.mpr (hm₁ n ((le_max_right _ _).trans hm) ho j (by omega))
  have ht : 0<neutralTau n := by unfold neutralTau;positivity
  have hM₀ : 0<M₀ := model_amplitude_positive hn hg hs hb zero_lt_one ht
  have hlpos : 0<l := inv_pos.mpr hkσ
  have hP : 0<P := by dsimp only [P];positivity
  have hloc (k : ℤ) (hk : k∈V) : ‖physicalWindingPole F η r σ j d k‖≤P := by
    have hi := (Finset.mem_filter.mp hk).2
    have hwI : (3:ℤ)≤|oddLift k| := by
      unfold oddLift
      obtain ⟨_,hk₀,hk₁⟩ := hi
      rcases le_or_gt 0 k with hp|hn
      · rw [abs_of_nonneg (by omega)];omega
      · rw [abs_of_neg (by omega)];omega
    have hw : (3:ℝ)≤|(oddLift k:ℝ)| := by exact_mod_cast hwI
    have hp := (H σ ⟨hσ.1,hσ₀⟩ r hsel d ho hd j k).1 hg
    rw [neutral_winding_comparison hF hη σ K c C hkσ j k] at hp
    apply hp.trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<3) hw
      (by linarith only [hg] : -2*(J+1-a)≤0)) (by positivity)
  have hcV : (V.card:ℝ)≤2*N+3 := higher_winding_count hσ.1 hσ₁
  have hlogM := hm₀ n ((le_max_left _ _).trans hm) j hg
  change |Real.log (M₀/M)|≤D*(1+J/N^2) at hlogM
  rw [Real.log_div hM₀.ne' hMpos.ne'] at hlogM
  have hbnd : (2*N+3)*P≤M*Real.exp (-J*Real.log 3) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    dsimp only [P]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_rpow (by norm_num),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_mul (by positivity) (by positivity),
      Real.log_exp,Real.log_mul hA.ne' hM₀.ne',Real.log_mul hMpos.ne' (Real.exp_ne_zero _),Real.log_exp]
    push_cast
    change Real.log (2*N+3)+(Real.log A+Real.log M₀+C*N*σ+(J+1)*Real.log l+-2*(J+1-a)*Real.log 3)≤
      Real.log M+-J*Real.log 3
    change Real.log (2*N+3)+Real.log A+D*(1+J/N^2)+C*N*σ+(J+1)*Real.log l-2*(J+1-a)*Real.log 3≤-J*Real.log 3 at hdecay
    linarith only [hdecay,(abs_le.mp hlogM).2]
  calc
    _≤∑ _k∈V,P := Finset.sum_le_sum hloc
    _=(V.card:ℝ)*P := by simp only [Finset.sum_const,nsmul_eq_mul]
    _≤(2*N+3)*P := mul_le_mul_of_nonneg_right hcV hP.le
    _≤_ := hbnd

end
end LinIsing.UISDC.Negative
