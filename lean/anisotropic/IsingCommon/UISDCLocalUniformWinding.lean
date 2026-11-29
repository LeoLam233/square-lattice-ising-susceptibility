import IsingCommon.UISDCLocalUniformExtraction
import IsingCommon.UISDCLocalPhysicalAllIndices
import IsingCommon.UISDCLocalHigherWindings

/-! The compact-family upper estimate uses the same rough winding
integrals and hard-ball/positive beta moments as the individual proof.
The dependence of the central density on |B(0)| is kept explicit. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory Real BoundaryJets.Tails
open IsingBulk.AnisoF002.NegativeHT.Angular IsingBulk.AnisoF002.RegularTail
open scoped Topology BigOperators

theorem uniform_center_constants {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ U>0,∀ η∈parameterSet F,‖F.chart 0 η‖≤U ∧ |Real.log ‖F.chart 0 η‖|≤U ∧
      |centerConstant F η|≤U ∧ |neutralLogConstant ‖F.chart 0 η‖ (Real.sin (phase F))|≤U := by
  have data := hF
  obtain ⟨_,_,_,_,_,hr,_,_,⟨C,hC⟩,b,hb,hmargin⟩ := data
  let A := max C 1
  have hA : 0<A := zero_lt_one.trans_le (le_max_right _ _)
  let L := |Real.log b|+|Real.log A|+1
  let x := -3/4-3/2*Real.log 2+Real.log Real.pi-Real.log (Real.sin (phase F))
  let y := 5/2*Real.log 2+Real.log (Real.sin (phase F))-3/2*Real.log (Real.pi^2/2)
  let U := A+L+|x|+|y|+1
  have hL : 0<L := by dsimp only [L];positivity
  have hU : 0<U := by dsimp only [U];positivity
  refine ⟨U,hU,?_⟩
  intro η hη
  let B := F.chart 0 η
  have hB₁ : ‖B‖≤A := (hC 0 (mem_ball_self hr) η hη).trans (le_max_left _ _)
  have hi := hmargin η hη
  have hB₀ : b≤‖B‖ := (by rw [abs_of_neg (hi.trans_lt (neg_lt_zero.mpr hb))];linarith only [hi] :
    b≤|B.im|).trans (Complex.abs_im_le_norm B)
  have lo : Real.log b≤Real.log ‖B‖ := Real.log_le_log hb hB₀
  have up : Real.log ‖B‖≤Real.log A := Real.log_le_log (hb.trans_le hB₀) hB₁
  have hl : |Real.log ‖B‖|≤L := by
    rw [abs_le];dsimp only [L]
    exact ⟨by linarith only [lo,neg_abs_le (Real.log b),abs_nonneg (Real.log A)],
      by linarith only [up,le_abs_self (Real.log A),abs_nonneg (Real.log b)]⟩
  have hc : centerConstant F η=x+Real.log ‖B‖/2 := by dsimp only [centerConstant,x,B];ring
  have hd : neutralLogConstant ‖B‖ (Real.sin (phase F))=y-Real.log ‖B‖ := by dsimp only [neutralLogConstant,y];ring
  rw [hc,hd]
  have hhal : |Real.log ‖B‖/2|≤L := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith only [hl,hL]
  have hsub : |y-Real.log ‖B‖|≤|y|+|Real.log ‖B‖| := by
    simpa only [sub_eq_add_neg,abs_neg] using (abs_add_le y (-Real.log ‖B‖))
  refine ⟨hB₁.trans ?_,hl.trans ?_,(abs_add_le _ _).trans ?_,hsub.trans ?_⟩ <;>
    dsimp only [U] <;> linarith only [hA,hL,abs_nonneg x,abs_nonneg y,hhal,hl]

theorem all_index_majorant_mono {B B' : ℂ} (hB : ‖B‖≤‖B'‖) {u σ k c C : ℝ} (hu : 0<u)
    (hσ : 0<σ) (hk : 0<1-k*σ) (hc : 0<c) {n : ℕ} (hn : 0<n) (j : ℕ) :
    allIndexMajorant B u σ k c C n j≤allIndexMajorant B' u σ k c C n j := by
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have halpha : 0≤alpha n := by change 0≤((n:ℝ)^2-1)/2;nlinarith only [hn',sq_nonneg ((n:ℝ)-1)]
  have hΓ := Real.Gamma_pos_of_pos (by linarith : 0<alpha n+1)
  have hG := gaussian_constant_positive hn
  have h₀ : roughDensityConstant n B u≤roughDensityConstant n B' u := by
    unfold roughDensityConstant
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hB (by positivity)) (by positivity)
  unfold allIndexMajorant
  gcongr


theorem uniform_rough_slope_size {s : ℕ} {F : Family s} (hF : Admissible F) {K : ℝ} (hK : 0<K) :
    ∃ σ₀>0,∃ c>0,∀ η∈parameterSet F,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,∀ z : ℂ,let S := ∑ i,q i^2
      S<σ₀ → ‖z‖≤K*S/(n:ℝ) → c*(n:ℝ)≤‖deriv (chartGamma F η q) z‖ := by
  obtain ⟨r,hr,σ,hσ,_,_,a₀,ha₀,G⟩ := uniform_rough_field_tube hF
  refine ⟨min σ (r/K),lt_min hσ (div_pos hr hK),a₀/2,half_pos ha₀,?_⟩
  intro η hη n hn q z
  let a := fderiv ℂ (roughScalar F η) (0,0) (1,0)
  obtain ⟨hla,H⟩ := G η hη
  change a₀≤‖a‖ at hla
  let S := ∑ i,q i^2
  let f := smallAngleField F η q
  dsimp only
  intro hs hz
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hs₀ : 0≤S := Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hzr : z∈closedBall (0:ℂ) r := mem_closedBall_zero_iff.mpr (hz.trans ((div_le_self (mul_nonneg hK.le hs₀) hn').trans (by
    rw [mul_comm];exact ((lt_div_iff₀ hK).mp (hs.trans_le (min_le_right _ _))).le)))
  obtain ⟨hf,hb,_⟩ := H n hn q (hs.trans_le (min_le_left _ _))
  have hc : a₀/2≤‖deriv f z‖ := by
    have ht := norm_sub_norm_le a (deriv f z)
    rw [norm_sub_rev a] at ht
    linarith only [ht,hb z hzr,hla]
  have he : chartGamma F η q=fun w=>(n:ℂ)*f w+(n:ℂ)*((phase F:ℂ)*I) := small_angle_gamma F η q hn
  have hder := (((hf z hzr).differentiableAt.hasDerivAt.const_mul (n:ℂ)).add_const ((n:ℂ)*((phase F:ℂ)*I))).deriv
  rw [he,hder,norm_mul,Complex.norm_natCast,mul_comm]
  exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)

theorem uniform_rough_residue {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) {K : ℝ} (hK : 0<K) :
    ∃ σ₀>0,∃ c>0,∃ C>0,∀ η∈V,∀ σ∈Ioc (0:ℝ) σ₀,∀ r : ℝ,selectedPoleOn F η r σ K →
      ∀ n : ℕ,Odd n → F.denominator∣n → ∀ q∈smallConfigurations n σ,∀ j : ℕ,
        ‖poleTaylorDensity F η r j q‖ ≤ roughWindingScale F η n j σ K c C*
          (vandermondeSquared q/(∑ i,q i^2)^(j+1)) := by
  obtain ⟨S₁,hS₁,C,hC,hW⟩ := uniform_rough_density_at_root hF hV hsub hK
  obtain ⟨S₂,hS₂,c,hc,hD⟩ := uniform_rough_slope_size hF hK
  let S₀ := min (min S₁ S₂) (1/(2*K))
  have hS₀ : 0<S₀ := lt_min (lt_min hS₁ hS₂) (by positivity)
  refine ⟨S₀,hS₀,c,hc,C,hC,?_⟩
  intro η hη σ hσ r hsel n ho hd q hq j
  let N : ℝ := n
  let S := ∑ i,q i^2
  let T := selectedPole F η r q
  let H₀ := roughDensityConstant n (F.chart 0 η) (Real.sin (phase F))
  have hn : 0<n := Nat.pos_of_ne_zero (by intro hh;subst n;simp at ho)
  have hN : 0<N := by dsimp only [N];exact_mod_cast hn
  have hS : 0<S := hq.1
  have hlim : 0<1-K*σ := by
    have hu := (le_div_iff₀ (by positivity : 0<2*K)).mp (hσ.2.trans (min_le_right _ _))
    nlinarith only [hu]
  have hH₀ : 0≤H₀ := by dsimp only [H₀,roughDensityConstant];have hsine := admissible_sine_pos hF;positivity
  have hΔ : 0≤vandermondeSquared q := Finset.prod_nonneg (fun _ _=>sq_nonneg _)
  obtain ⟨hz,hlo,hup,_⟩ := (hsel n ho hd).2 q hq
  have hA := hW η hη n hn q T (hq.2.trans_le (hσ.2.trans ((min_le_left _ _).trans (min_le_left _ _)))) hup hz
  have hB := hD η (hsub hη) n hn q T (hq.2.trans_le (hσ.2.trans ((min_le_left _ _).trans (min_le_right _ _)))) hup
  let A := H₀*vandermondeSquared q*Real.exp (C*N*σ)
  have hA' : ‖chartWeight F η q T‖≤A := hA.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq.2.le (mul_nonneg hC.le hN.le))) (mul_nonneg hH₀ hΔ))
  have hpos := div_pos (mul_pos hlim hS) (by positivity : 0<2*N)
  have hden : 0<c*N := mul_pos hc hN
  change ‖(-2)*chartWeight F η q T/deriv (chartGamma F η q) T/T^(j+1)‖≤_
  rw [norm_div,norm_div,norm_mul,norm_neg,Complex.norm_two,norm_pow]
  have hfirst : 2*‖chartWeight F η q T‖/‖deriv (chartGamma F η q) T‖≤2*A/(c*N) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hA' (by norm_num)) hden hB
  have hpo := pow_le_pow_left₀ hpos.le hlo (j+1)
  calc
    _ ≤ (2*A/(c*N))/(((1-K*σ)*S/(2*N))^(j+1)) :=
      div_le_div₀ (by dsimp only [A];positivity) hfirst (pow_pos hpos _) hpo
    _ = _ := by
      have hpow : (((1-K*σ)*S/(2*N))^(j+1))⁻¹ = (2*N/(1-K*σ))^(j+1)/S^(j+1) := by
        rw [←inv_pow,inv_div,div_mul_eq_div_div,div_pow]
      rw [div_eq_mul_inv _ (((1-K*σ)*S/(2*N))^(j+1)),hpow]
      dsimp only [roughWindingScale,A,H₀,N,S]
      ring

theorem uniform_winding_bounds {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) {K : ℝ} (hK : 0<K) :
    ∃ σ₀>0,∃ c>0,∃ C>0,∀ η∈V,∀ σ∈Ioc (0:ℝ) σ₀,∀ r : ℝ,selectedPoleOn F η r σ K →
      ∀ d : ℕ,Odd (d+1) → F.denominator∣d+1 → ∀ j : ℕ,∀ k : ℤ,
      let n := d+1
      let N : ℝ := n
      let H := roughWindingScale F η n j σ K c C
      let M := windingMass d k
      (alpha n<(j:ℝ)+1 → ‖physicalWindingPole F η r σ j d k‖≤H*roughBetaValue n j M) ∧
        ‖physicalWindingPole F η r σ j d k‖≤H*(N/π^2)^(j+1)*(fullGaussian n*σ^(alpha n)/Real.Gamma (alpha n+1)) := by
  obtain ⟨S,hS,c,hc,C,hC,hrough⟩ := uniform_rough_residue hF hV hsub hK
  let S₀ := min S (1/(2*K))
  refine ⟨S₀,lt_min hS (by positivity),c,hc,C,hC,?_⟩
  intro η hη σ hσ r hsel d ho hd j k
  let n := d+1
  let N : ℝ := n
  let H := roughWindingScale F η n j σ K c C
  let M := windingMass d k
  let V := realWindingRegion d σ k
  let ν := independentMeasure d
  let P := fun v : constrainedPlane d=>poleTaylorDensity F η r j (realWindingAngles k v)
  have hMin := hF.1
  have hn : F.denominator≤d+1 := Nat.le_of_dvd (Nat.succ_pos d) hd
  have hdpos : 0<d := by omega
  have hM : 0<M := winding_mass_pos d k
  have hsine := admissible_sine_pos hF
  have hN : 0<N := by dsimp [N,n];positivity
  have hMinc := (le_div_iff₀ (by positivity : 0<2*K)).mp (hσ.2.trans (min_le_right _ _))
  have hkσ : 0<1-K*σ := by nlinarith only [hMinc]
  have hσpos := hσ.1
  have hH : 0≤H := by dsimp only [H,roughWindingScale,roughDensityConstant];positivity
  have hV : MeasurableSet V := measurableSet_lt (continuous_norm.pow 2).measurable measurable_const
  have hW (v : constrainedPlane d) (hv : v∈V) : ‖P v‖≤H*roughBetaWeight j M v := by
    have hq := (small_real_winding k v σ).mpr hv
    have h := hrough η hη σ ⟨hσ.1,hσ.2.trans (min_le_left _ _)⟩ r hsel n ho hd (realWindingAngles k v) hq j
    have henergy : (∑ i : Fin n,realWindingAngles k v i^2)=M+‖v‖^2 :=
      (real_winding_energy k v).trans (add_comm _ _)
    change ‖P v‖≤H*(vandermondeSquared (realWindingAngles k v)/(∑ i : Fin n,realWindingAngles k v i^2)^(j+1)) at h
    rw [henergy,winding_vandermonde] at h
    exact h
  have hvand (v : constrainedPlane d) : 0≤planeVandermonde v := Finset.prod_nonneg (fun _ _=>sq_nonneg _)
  constructor
  · intro hj
    obtain ⟨hI,hE⟩ := winding_beta_moment hdpos j hj hM
    change ‖∫ v in V,P v ∂ν‖≤H*roughBetaValue n j M
    calc
      _ ≤ ∫ v in V,H*roughBetaWeight j M v ∂ν := norm_integral_le_of_norm_le (hI.const_mul H).integrableOn ((ae_restrict_mem hV).mono hW)
      _ ≤ ∫ v,H*roughBetaWeight j M v ∂ν := setIntegral_le_integral (hI.const_mul H) (Eventually.of_forall (fun v=>mul_nonneg hH (div_nonneg (hvand v) (pow_nonneg (add_nonneg hM.le (sq_nonneg _)) _))))
      _ = _ := by rw [integral_const_mul,hE]
  · let B := {v : constrainedPlane d|‖v‖^2<σ}
    let L := H*(N/π^2)^(j+1)
    have hL : 0≤L := by dsimp only [L];positivity
    have hB := winding_ball_moment hdpos hσ.1
    have ha : 0<alpha n := by
      change 0<(((d+1:ℕ):ℝ)^2-1)/2
      push_cast
      have hh : (0:ℝ)<d := Nat.cast_pos.mpr hdpos
      nlinarith only [hh,sq_nonneg (d:ℝ)]
    have hα := Real.Gamma_pos_of_pos (by linarith : 0<alpha n+1)
    have hG := gaussian_constant_positive (Nat.succ_pos d)
    have hI : IntegrableOn planeVandermonde B ν := Integrable.of_integral_ne_zero (hB ▸ (by positivity : fullGaussian n*σ^(alpha n)/Real.Gamma (alpha n+1)≠0))
    have hsub : V⊆B := fun v hv=>hv.trans_le (sub_le_self σ hM.le)
    have hb (v : constrainedPlane d) (hv : v∈V) : ‖P v‖≤L*planeVandermonde v := by
      apply (hW v hv).trans
      have hsmall : π^2/N≤M+‖v‖^2 := (least_winding_mass d k).trans (le_add_of_nonneg_right (sq_nonneg _))
      have hinv := inv_anti₀ (div_pos (sq_pos_of_pos pi_pos) hN) hsmall
      rw [inv_div] at hinv
      have hh := pow_le_pow_left₀ (inv_nonneg.mpr (add_nonneg hM.le (sq_nonneg _))) hinv (j+1)
      change H*(planeVandermonde v/(M+‖v‖^2)^(j+1))≤_
      rw [div_eq_mul_inv,←inv_pow]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (hvand v)) hH).trans_eq (by dsimp only [L];ring)
    change ‖∫ v in V,P v ∂ν‖≤L*_
    calc
      _ ≤ ∫ v in V,L*planeVandermonde v ∂ν := norm_integral_le_of_norm_le (IntegrableOn.mono_set (show IntegrableOn (fun v=>L*planeVandermonde v) B ν from hI.const_mul L) hsub) ((ae_restrict_mem hV).mono hb)
      _ ≤ ∫ v in B,L*planeVandermonde v ∂ν := setIntegral_mono_set (hI.const_mul L) (Eventually.of_forall (fun v=>mul_nonneg hL (hvand v))) (Eventually.of_forall hsub)
      _ = _ := by rw [integral_const_mul,hB]

theorem uniform_all_index_bound {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) {K : ℝ} (hK : 0<K) :
    ∃ S>0,∀ σ∈Ioc (0:ℝ) S,∃ D>0,∀ η∈V,∀ r : ℝ,selectedPoleOn F η r σ K →
      ∀ d : ℕ,Odd (d+1) → F.denominator∣d+1 → ∀ j : ℕ,let N : ℝ := d+1
      windingModuli F η r σ j d≤Real.exp (2*(j:ℝ)*Real.log N-N^2*Real.log N/2+
        D*N^2+D*(j:ℝ)+D) := by
  obtain ⟨S₀,hS₀,c,hc,C,hC,hb⟩ := uniform_winding_bounds hF hV hsub hK
  let S := min S₀ (1/(2*K))
  refine ⟨S,lt_min hS₀ (by positivity),?_⟩
  intro σ hσ
  have hkσ : 0<1-K*σ := by
    have h := (le_div_iff₀ (by positivity : 0<2*K)).mp (hσ.2.trans (min_le_right _ _))
    nlinarith only [h]
  obtain ⟨U,hU,hBds⟩ := uniform_center_constants hF
  let u := Real.sin (phase F)
  have hu : 0<u := admissible_sine_pos hF
  have hU₀ : (U:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hU.ne'
  obtain ⟨D,hD,hL⟩ := all_index_majorant_log hU₀ hu hσ.1 hkσ hc hC
  refine ⟨D,hD,?_⟩
  intro η hη r hsel d ho hd j
  let B := F.chart 0 η
  have hB : B≠0 := Complex.slitPlane_ne_zero (admissible_chart_slit hF (hsub hη))
  have hBU : ‖B‖≤‖(U:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hU];exact (hBds η (hsub hη)).1
  let n := d+1
  let N : ℝ := n
  let H := roughWindingScale F η n j σ K c C
  let P := H*(N/Real.pi^2)^(j+1)*(fullGaussian n*σ^(alpha n)/Real.Gamma (alpha n+1))
  let V := (transferLiftIndices d).filter (fun k=>windingMass d k<σ)
  have hnmin : F.denominator≤n := Nat.le_of_dvd (Nat.succ_pos d) hd
  have hn : 2≤n := by have := hF.1;omega
  have hN : 0<N := by dsimp only [N,n];exact_mod_cast Nat.succ_pos d
  have ha : 0<alpha n := by
    have hh : (2:ℝ)≤n := by exact_mod_cast hn
    change 0<((n:ℝ)^2-1)/2
    nlinarith only [hh,sq_nonneg ((n:ℝ)-2)]
  have hΓ := Real.Gamma_pos_of_pos (by linarith only [ha] : 0<alpha n+1)
  have hG := gaussian_constant_positive (Nat.succ_pos d)
  have hσp := hσ.1
  have hBN := norm_pos_iff.mpr hB
  have hH₀ : 0<roughDensityConstant n B u := by unfold roughDensityConstant;positivity
  have hP : 0<P := by
    dsimp only [P,H,roughWindingScale]
    change 0<(2/c*roughDensityConstant n B u/(n:ℝ)*Real.exp (C*(n:ℝ)*σ)*(2*(n:ℝ)/(1-K*σ))^(j+1))*
      (N/Real.pi^2)^(j+1)*(fullGaussian n*σ^(alpha n)/Real.Gamma (alpha n+1))
    positivity
  have hcV : (V.card:ℝ)≤2*N+3 := by
    have hsub := Finset.card_le_card (Finset.filter_subset (fun k=>windingMass d k<σ) (transferLiftIndices d))
    have hcard : (transferLiftIndices d).card=2*d+5 := by rw [transferLiftIndices,Int.card_Icc];omega
    rw [hcard] at hsub
    have he : ((2*d+5:ℕ):ℝ)=2*N+3 := by dsimp only [N,n];push_cast;ring
    exact (Nat.cast_le.mpr hsub).trans_eq he
  have hcst : (2*N+3)*P=allIndexMajorant B u σ K c C n j := by
    dsimp only [P,H,roughWindingScale,allIndexMajorant,B,u,N]
    simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,inv_pow]
    ring
  have hmaj : 0<allIndexMajorant B u σ K c C n j := hcst ▸ mul_pos (by linarith only [hN]) hP
  have hupp (k : ℤ) : ‖physicalWindingPole F η r σ j d k‖≤P :=
    (hb η hη σ ⟨hσ.1,hσ.2.trans (min_le_left _ _)⟩ r hsel d ho hd j k).2
  change (∑ k∈V,‖physicalWindingPole F η r σ j d k‖)≤_
  calc
    _≤∑ _k∈V,P := Finset.sum_le_sum (fun k _=>hupp k)
    _=V.card*P := by simp only [Finset.sum_const,nsmul_eq_mul]
    _≤(2*N+3)*P := mul_le_mul_of_nonneg_right hcV hP.le
    _=allIndexMajorant B u σ K c C n j := hcst
    _≤allIndexMajorant (U:ℂ) u σ K c C n j := all_index_majorant_mono hBU hu hσ.1 hkσ hc (by omega) j
    _≤_ := by
      have hpos := hmaj.trans_le (all_index_majorant_mono hBU hu hσ.1 hkσ hc (by omega : 0<n) j)
      rw [←Real.exp_log hpos]
      exact Real.exp_le_exp.mpr (by simpa only [N,n,Nat.cast_add,Nat.cast_one] using hL n hn ho j)


end
end LinIsing.UISDC.Negative
