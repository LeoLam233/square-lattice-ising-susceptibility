import IsingCommon.UISDCPhysicalPositiveChart
import IsingCommon.UISDCManuscriptTransferCollar
import IsingCommon.UISDCLocalModelIntegerPowers
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import IsingCommon.UISDCLocalPhysicalBeta
import IsingCommon.UISDCLocalBetaModelCoefficient

/-! Constrained physical periods on a regular noncollinear face.
The energy germ, independent angular measure and compatible branches are fixed throughout. -/

/- UISDCPositivePeriodDensity -/

/-! Pointwise identification of the positive-edge cutoff with the actual
zero-momentum particle integral in its original independent coordinates.
The squared Vandermonde is retained on the angular diagonals. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Metric Complex MeasureTheory Negative
open IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.NegativeHT.Angular
open IsingBulk.AnisoF002.Isotropic BoundaryJets.Appendix
open scoped Topology BigOperators

theorem physical_chart_coordinates (m : ℕ) (x : Fin m→ℝ) :
    (fun i=>(complexPlaneEmbedding (independentChart m x)).1 i)=
      fun i=>(Angular.constrainedAngles 0 x i:ℂ) := by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [complexPlaneEmbedding,Angular.constrainedAngles]
  · simp [complexPlaneEmbedding,Angular.constrainedAngles]

theorem resonant_phase_product {n : ℕ} {φ : ℝ} (hφ : exp ((n:ℂ)*(φ:ℂ)*I)=1)
    (B : ℂ→ℂ) (p : CollisionVariables n) :
    (∏ i,exp (-collisionGamma φ B i p))=exp (-phaseIncrement φ B p) := by
  rw [←Complex.exp_sum,Finset.sum_neg_distrib,phaseIncrement,
    show -(∑ i,collisionGamma φ B i p-(n:ℂ)*((φ:ℂ)*I))=
        -(∑ i,collisionGamma φ B i p)+(n:ℂ)*(φ:ℂ)*I by ring,
    Complex.exp_add,hφ,mul_one]

theorem normalized_numerator_factor {n : ℕ} (φ : ℝ) (B logB : ℂ→ℂ) (p : CollisionVariables n) :
    numerator false ((Real.cos φ:ℂ)+p.1) (B ((Real.cos φ:ℂ)+p.1)) (logB ((Real.cos φ:ℂ)+p.1)) p.2.1 /
      ((n.factorial:ℂ)*(2*(Real.pi:ℂ))^(n-1))=
      edgeVandermonde p.2.1*dividedAngular φ B logB p := by
  unfold numerator dividedAngular edgeVandermonde particleNormalization
  rw [←InteriorSite.pair_order,original_pair_order]
  simp only [collisionGamma]
  simp_rw [←sineHalfDiv_mul (p.2.1 _-p.2.1 _),mul_div_assoc,mul_pow,Finset.prod_mul_distrib]
  ring

theorem physical_positive_density {m : ℕ} {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi)
    (hp : exp (((m+1:ℕ):ℂ)*(φ:ℂ)*I)=1) (B logB : ℂ→ℂ) {u : ℂ}
    (hu : 0<u.im) (hB : 0<(B ((Real.cos φ:ℂ)+u)).im) (x : Fin m→ℝ) :
    let z := (Real.cos φ:ℂ)+u
    let p : CollisionVariables (m+1) := (u,complexPlaneEmbedding (independentChart m x))
    particleNormalization (m+1) (logB z)*Angular.coefficientIntegrand m false (fun s=>W false z (B z) s) x =
      (LocalPeriod.literalVandermonde m x:ℂ)*positiveAmplitude φ B logB p/positiveDenominator φ B p := by
  let z := (Real.cos φ:ℂ)+u
  let p : CollisionVariables (m+1) := (u,complexPlaneEmbedding (independentChart m x))
  let den := (((m+1).factorial:ℂ)*(2*(Real.pi:ℂ))^m)
  let a := I*(Real.sin φ:ℂ)
  have hₐ : a≠0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi h₀ hπ).ne')
  have hz : 0<z.im := by simpa [z,Complex.add_im] using hu
  have ht : 0<endpoint false*(B z).im := by simpa [endpoint,z] using hB
  have hq := physical_chart_coordinates m x
  have hγ (i) : gamma false z (B z) ((Angular.constrainedAngles 0 x i:ℝ):ℂ)=collisionGamma φ B i p := by
    rw [←congrFun hq i]
    rfl
  have he := original_particle_density m false z (B z) (logB z) hz ht x
  dsimp only at he
  simp_rw [hγ] at he
  rw [resonant_phase_product hp B p,←hq] at he
  have hn := normalized_numerator_factor φ B logB p
  have hv : edgeVandermonde p.2.1=(LocalPeriod.literalVandermonde m x:ℂ) := by
    rw [←LocalPeriod.independent_vandermonde]
    change edgeVandermonde (fun i=>((((independentChart m x:Ambient m) i:ℝ):ℂ)))=_
    simpa only [zero_add] using physical_vandermonde (independentChart m x) 0
  have h : particleNormalization (m+1) (logB z)*Angular.coefficientIntegrand m false
      (fun s=>W false z (B z) s) x =
      ((1+exp (-phaseIncrement φ B p))/(1-exp (-phaseIncrement φ B p)))*
        (edgeVandermonde p.2.1*dividedAngular φ B logB p) := by
    unfold particleNormalization
    rw [Nat.add_sub_cancel]
    rw [div_mul_eq_mul_div,he,mul_div_assoc]
    exact congrArg (_*·) hn
  dsimp only
  rw [h,hv,←phaseUnit_ratio,positiveAmplitude,positiveDenominator]
  change (_/_)*(_*_) = _*(a*_*_)/(a*_)
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  field_simp [hₐ]
  ring

theorem small_plane_support_in_cube {m : ℕ} {R : ℝ} (hR : R<Real.pi)
    (x : Fin m→ℝ) (hx : independentChart m x∈closedBall (0:constrainedPlane m) R) :
    x∈BoundaryJets.Tails.fundamentalCube m := by
  rw [mem_closedBall,dist_zero_right] at hx
  intro i _
  have hq := PiLp.norm_apply_le (independentChart m x:Ambient m) i.castSucc
  rw [independentChart_castSucc,Real.norm_eq_abs] at hq
  have hlt : |x i|<Real.pi := hq.trans_lt (hx.trans_lt hR)
  exact ⟨(abs_lt.mp hlt).1,(abs_lt.mp hlt).2.le⟩

theorem physical_positive_cutoff {m : ℕ} {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi)
    (hp : exp (((m+1:ℕ):ℂ)*(φ:ℂ)*I)=1) (B logB : ℂ→ℂ) {u : ℂ}
    (hu : 0<u.im) (hB : 0<(B ((Real.cos φ:ℂ)+u)).im)
    {R : ℝ} (hR : R<Real.pi) (chi : constrainedPlane m→ℂ)
    (hsupp : ∀ v∉closedBall (0:constrainedPlane m) R,chi v=0) :
    let z := (Real.cos φ:ℂ)+u
    (∫ x in BoundaryJets.Tails.fundamentalCube m,chi (independentChart m x)*
      (particleNormalization (m+1) (logB z)*Angular.coefficientIntegrand m false (fun s=>W false z (B z) s) x)) =
      LocalPeriod.literalPeriod m (positiveAmplitude φ B logB) (positiveDenominator φ B) chi u := by
  unfold LocalPeriod.literalPeriod
  simp_rw [physical_positive_density h₀ hπ hp B logB hu hB]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [hsupp _ (fun hv=>hx (small_plane_support_in_cube hR x hv)),zero_mul]

end
end LinIsing.UISDC.Noncollinear

/- UISDCPositiveLogPowers -/

/-! The branch computation in the positive-edge beta period. Both initial
coefficients are in the upper half-plane. A common integral logarithmic
shift of the two compatible branches contributes the integer k+1. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Complex Negative
open scoped Topology

theorem upper_arg_range {z : ℂ} (h : 0<z.im) : 0<z.arg ∧ z.arg<Real.pi := by
  apply And.intro _ (arg_lt_pi_iff.mpr (Or.inr h.ne'))
  by_contra! hz
  have he : z.arg=0 := le_antisymm hz (arg_nonneg_iff.mpr h.le)
  have him := congrArg im (Complex.norm_mul_exp_arg_mul_I z)
  rw [he] at him
  simp at him
  linarith

theorem compatible_principal_exponential {t h Lt Lh : ℂ} (ht : 0<t.im) (hh : 0<h.im)
    (het : exp Lt=t) (heh : exp Lh=h) (hlo : -Real.pi<(Lt-Lh).im) (hhi : (Lt-Lh).im<Real.pi)
    (a v : ℝ) (k : ℕ) (hv : a+v=(k:ℝ)+1) :
    exp (-(a:ℂ)*Lh-(v:ℂ)*Lt)=exp (-(a:ℂ)*log h-(v:ℂ)*log t) := by
  have ht₀ : t≠0 := fun e=>ht.ne' (congrArg Complex.im e)
  have hh₀ : h≠0 := fun e=>hh.ne' (congrArg Complex.im e)
  obtain ⟨htp,htπ⟩ := upper_arg_range ht
  obtain ⟨hhp,hhπ⟩ := upper_arg_range hh
  have hdiff : Lt-Lh=log t-log h := by
    apply exp_inj_of_neg_pi_lt_of_le_pi hlo hhi.le
    · rw [sub_im,log_im,log_im];linarith
    · rw [sub_im,log_im,log_im];linarith
    · rw [exp_sub,het,heh,exp_sub,exp_log ht₀,exp_log hh₀]
  let δ := Lh-log h
  have hδ : exp δ=1 := by rw [show δ=Lh-log h from rfl,exp_sub,heh,exp_log hh₀,div_self hh₀]
  have htδ : Lt=log t+δ := by dsimp [δ];linear_combination hdiff
  have hhδ : Lh=log h+δ := by dsimp [δ];ring
  have hva : (a:ℂ)+(v:ℂ)=((k+1:ℕ):ℂ) := by exact_mod_cast hv
  have he : -(a:ℂ)*Lh-(v:ℂ)*Lt=(-(a:ℂ)*log h-(v:ℂ)*log t)-((k+1:ℕ):ℂ)*δ := by
    rw [htδ,hhδ]
    linear_combination -δ*hva
  rw [he,exp_sub,exp_nat_mul,hδ,one_pow,div_one]

theorem positive_radial_log_scale {n : ℕ} (hn : 0<n) {B Lt Lh : ℂ} (hB : 0<B.im)
    (ht : exp Lt=(n:ℂ)*I) (hh : exp Lh=B/2)
    (hlo : -Real.pi<(Lt-Lh).im) (hhi : (Lt-Lh).im<Real.pi)
    (a v : ℝ) (k : ℕ) (hv : a+v=(k:ℝ)+1) :
    I^(v:ℂ)*exp (-(a:ℂ)*Lh-(v:ℂ)*Lt)=
      (((2:ℝ)^a*(n:ℝ)^(-v):ℝ):ℂ)*exp (-(a:ℂ)*log B) := by
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn
  have hB0 : B≠0 := fun e=>hB.ne' (congrArg Complex.im e)
  have hni : 0<((n:ℂ)*I).im := by simpa using hnr
  have hb : 0<(B/2).im := by rw [div_ofNat_im];exact half_pos hB
  have logh : log (B/2)=-(Real.log 2:ℂ)+log B := by
    rw [show B/2=(((2:ℝ)⁻¹:ℝ):ℂ)*B by push_cast;ring,log_ofReal_mul (by norm_num) hB0,Real.log_inv,ofReal_neg]
  have logt : log ((n:ℂ)*I)=(Real.log n:ℂ)+log I := by
    simpa only [ofReal_natCast] using log_ofReal_mul hnr I_ne_zero
  rw [compatible_principal_exponential hni hb ht hh hlo hhi a v k hv,logh,logt,
    cpow_def_of_ne_zero I_ne_zero,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.rpow_def_of_pos hnr]
  push_cast
  simp only [←exp_add]
  congr 1
  ring

/-- The physical root can change sign precisely on the odd-order phase.
An even order loses its sheet before multiplication by the beta factor. -/
theorem anisotropy_square_root (n : ℕ) {B L : ℂ} (hB : B≠0) (hL : exp L=B) :
    exp ((n:ℂ)^2*L/2)*exp (-(alpha n:ℂ)*log B)=
      if Odd n then exp (L/2) else exp (log B/2) := by
  have hδ : exp (L-log B)=1 := by rw [exp_sub,hL,exp_log hB,div_self hB]
  have integral (r : ℕ) : exp ((r:ℂ)*(L-log B))=1 := by rw [exp_nat_mul,hδ,one_pow]
  have ha : (alpha n:ℂ)=((n:ℂ)^2-1)/2 := by unfold alpha;push_cast;rfl
  rw [←exp_add]
  by_cases hn : Odd n
  · rw [ite_eq_left hn]
    have he : ((integerShape n:ℕ):ℂ)=(alpha n:ℂ) := by exact_mod_cast odd_integer_shape hn
    have ex : (n:ℂ)^2*L/2+ -(alpha n:ℂ)*log B=((integerShape n:ℕ):ℂ)*(L-log B)+L/2 := by rw [he,ha];ring
    rw [ex,exp_add,integral,one_mul]
  · rw [ite_eq_right hn]
    obtain ⟨m,hm⟩ := Nat.not_odd_iff_even.mp hn
    have he : ((2*m^2:ℕ):ℂ)=(n:ℂ)^2/2 := by rw [hm];push_cast;ring
    have ex : (n:ℂ)^2*L/2+ -(alpha n:ℂ)*log B=((2*m^2:ℕ):ℂ)*(L-log B)+log B/2 := by rw [he,ha];ring
    rw [ex,exp_add,integral,one_mul]

theorem radial_cpow_factor {ε v : ℝ} (hε : 0<ε) :
    ((ε:ℂ)*I)^(v:ℂ)=((ε^v:ℝ):ℂ)*I^(v:ℂ) := by
  rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hε.ne') I_ne_zero),
    log_ofReal_mul hε I_ne_zero,add_mul,exp_add,cpow_def_of_ne_zero I_ne_zero,
    Real.rpow_def_of_pos hε,ofReal_exp,ofReal_mul]

end
end LinIsing.UISDC.Noncollinear

/- UISDCPositiveRayPeriod -/

/-! The ray version of the physical local-period computation. The top
error on the ray includes the original logarithmic error in odd parity.
The first coefficient is still integrated in d independent real angles. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Complex MeasureTheory Metric Asymptotics Negative
open BoundaryJets.Appendix IsingBulk.AnisoF002.NegativeHT
open IsingBulk.AnisoF002.NegativeHT.Angular IsingBulk.AnisoF002.RegularTail
open scoped BigOperators Topology

theorem literal_gaussian_exact {d : ℕ} (hd : 0<d) :
    LocalPeriod.literalGaussian d=fullGaussian (d+1) := by
  have h := Periods.manuscript_gaussian_period hd (d+1) le_rfl (t:=1) zero_lt_one 0
  rw [←full_gaussian_from_period d]
  simpa [LocalPeriod.literalGaussian,LocalPeriod.literalVandermonde,retainedVandermonde,
    vandermondeSquared] using h

theorem ray_log_bound_vanish {v : ℝ} (hv : 0<v) :
    Tendsto (fun e : ℝ=>e^v*(if v=1 then 1+|Real.log e| else 1)) (𝓝[>] 0) (𝓝 0) := by
  have hp : Tendsto (fun e : ℝ=>e^v) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hv
  by_cases h : v=1
  · have hl := (tendsto_log_mul_rpow_nhdsGT_zero hv).abs
    simp only [abs_zero] at hl
    have he : (fun e : ℝ=>e^v*|Real.log e|)=ᶠ[𝓝[>] 0] (fun e=>|Real.log e*e^v|) := by
      filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with e he
      rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg he.le _),mul_comm]
    simpa only [h,ite_true,mul_add,mul_one,add_zero] using hp.add (hl.congr' he.symm)
  · simpa only [h,ite_false,mul_one] using hp

theorem sharp_ray_limit {f : ℂ→ℂ} (k : ℕ) {v : ℝ} (hv : 0<v) (C : ℂ)
    (h : (fun e : ℝ=>iteratedDeriv k f (I*(e:ℂ))-C/(e^v:ℝ))
      =O[𝓝[>] 0] (fun e : ℝ=>if v=1 then 1+|Real.log e| else (1:ℝ))) :
    Tendsto (fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)*iteratedDeriv k f ((e:ℂ)*I)) (𝓝[>] 0) (𝓝 (I^(v:ℂ)*C)) := by
  let err := fun e : ℝ=>iteratedDeriv k f (I*(e:ℂ))-C/(e^v:ℝ)
  let w := fun e : ℝ=>if v=1 then 1+|Real.log e| else (1:ℝ)
  have hscale : (fun e : ℝ=>((e^v:ℝ):ℂ))=O[𝓝[>] 0] (fun e : ℝ=>e^v) :=
    isBigO_of_le _ (fun e=>by rw [Complex.norm_real])
  have e₀ : Tendsto (fun e : ℝ=>((e^v:ℝ):ℂ)*err e) (𝓝[>] 0) (𝓝 0) :=
    (hscale.mul h).trans_tendsto (ray_log_bound_vanish hv)
  have combined := (e₀.const_mul (I^(v:ℂ))).add (tendsto_const_nhds (x:=I^(v:ℂ)*C))
  simp only [mul_zero,zero_add] at combined
  apply combined.congr'
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with e he
  have he₀ : ((e^v:ℝ):ℂ)≠0 := ofReal_ne_zero.mpr (Real.rpow_pos_of_pos he _).ne'
  rw [radial_cpow_factor he,mul_comm (e:ℂ) I]
  dsimp only [err]
  field_simp [he₀]
  ring

def positiveCutoffCoefficient (m : ℕ) (φ : ℝ) (B logB : ℂ→ℂ) (chi : constrainedPlane m→ℂ) (u : ℂ) : ℂ :=
  let z := (Real.cos φ:ℂ)+u
  ∫ x in BoundaryJets.Tails.fundamentalCube m,chi (independentChart m x)*
    (particleNormalization (m+1) (logB z)*Angular.coefficientIntegrand m false (fun s=>W false z (B z) s) x)

theorem physical_positive_cutoff_jets {m : ℕ} {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi)
    (hp : exp (((m+1:ℕ):ℂ)*(φ:ℂ)*I)=1) {B : ℂ→ℂ} (logB : ℂ→ℂ) {u : ℂ}
    (hu : 0<u.im) (hc : ContinuousAt B ((Real.cos φ:ℂ)+u)) (hb : 0<(B ((Real.cos φ:ℂ)+u)).im)
    {R : ℝ} (hR : R<Real.pi) (chi : constrainedPlane m→ℂ) (hχ : ∀ v∉closedBall (0:constrainedPlane m) R,chi v=0) (j : ℕ) :
    iteratedDeriv j (positiveCutoffCoefficient m φ B logB chi) u=
      iteratedDeriv j (LocalPeriod.literalPeriod m (positiveAmplitude φ B logB) (positiveDenominator φ B) chi) u := by
  have hsign : ∀ᶠ z in 𝓝 u,0<(B ((Real.cos φ:ℂ)+z)).im :=
    (continuous_im.continuousAt.comp (hc.comp (continuous_const.add continuous_id).continuousAt)).eventually (Ioi_mem_nhds hb)
  have eq : positiveCutoffCoefficient m φ B logB chi =ᶠ[𝓝 u]
      LocalPeriod.literalPeriod m (positiveAmplitude φ B logB) (positiveDenominator φ B) chi := by
    filter_upwards [continuous_im.continuousAt.eventually (Ioi_mem_nhds hu),hsign] with z hz hbz
    exact physical_positive_cutoff h₀ hπ hp B logB hz hbz hR chi hχ
  exact (eq.iteratedDeriv j).eq_of_nhds

end
end LinIsing.UISDC.Noncollinear

/- UISDCPositiveCutoffLimit -/

/-! The sharp top derivative of the actual positive-edge angular integral
with a spatial cutoff. The cutoff radius is chosen before the cutoff. The
nonzero complex phase is computed from its compatible holomorphic logarithms
and the literal Vandermonde Gaussian integral. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Complex MeasureTheory Metric Asymptotics Negative
open BoundaryJets.Appendix IsingBulk.AnisoF002.NegativeHT
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped BigOperators Topology

def positiveLeading (n : ℕ) (s : ℝ) (B L : ℂ) : ℂ :=
  let a := alpha n
  let k := ⌊a⌋₊
  let v := (k:ℝ)+1-a
  let sq := if Odd n then exp (L/2) else exp (log B/2)
  ((modelScale n s/2:ℝ):ℂ)*I^(1-(n:ℤ)^2)*(-1:ℂ)^k*sq*(Real.Gamma v:ℂ)

theorem gaussian_center_phase {n : ℕ} (hn : 0<n) {s : ℝ} (hs : 0<s) (L : ℂ) :
    2*(I*(s:ℂ))*particleNormalization n L/((2:ℂ)^(2*n.choose 2)*(I*(s:ℂ))^(n^2))=
    I^(1-(n:ℤ)^2)*exp ((n:ℂ)^2*L/2)*((2*(n:ℝ)/centerDen n s:ℝ):ℂ) := by
  have h₀ : (s:ℂ)≠0 := ofReal_ne_zero.mpr hs.ne'
  have hN : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hF : (n.factorial:ℂ)≠0 := by exact_mod_cast n.factorial_ne_zero
  have hπ : (Real.pi:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn₂ : 1≤n^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hn.ne')
  have hpair : 2*n.choose 2=n*(n-1) := by
    have h := twice_pairs_add n
    have he : n*(n-1)+n=n^2 := by
      rw [←Nat.mul_add_one,Nat.sub_add_cancel hn,pow_two]
    omega
  have hsq : ((s:ℂ)^(n^2-1))*(s:ℂ)=(s:ℂ)^(n^2) := by
    rw [←pow_succ,Nat.sub_add_cancel hn₂]
  have hi : I^(1-(n:ℤ)^2)=I/I^(n^2) := by
    rw [zpow_sub₀ I_ne_zero,zpow_one]
    norm_cast
  unfold particleNormalization centerDen
  push_cast
  rw [hpair]
  rw [hi,mul_pow I (s:ℂ) (n^2),←hsq]
  field_simp [hF,hπ,hN,h₀,I_ne_zero]

theorem gaussian_radial_scalar {n : ℕ} (hn : 0<n) {s : ℝ} (hs : 0<s) :
    let a:=alpha n
    let k:=⌊a⌋₊
    let v:=(k:ℝ)+1-a
    (2*(n:ℝ)/centerDen n s)*(n:ℝ)^k*fullGaussian n*
      ((2:ℝ)^a*(n:ℝ)^(-v))=modelScale n s/2 := by
  dsimp only
  let a:=alpha n
  let k:=⌊a⌋₊
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  have hp : (n:ℝ)^k*(n:ℝ)^(-((k:ℝ)+1-a))*(n:ℝ)=(n:ℝ)^a := by
    calc
      _=(n:ℝ)^((k:ℝ)+(-((k:ℝ)+1-a)))*(n:ℝ)^(1:ℝ) := by
        rw [Real.rpow_one,Real.rpow_add hN,Real.rpow_natCast]
      _=(n:ℝ)^a := by rw [←Real.rpow_add hN];congr 1;ring
  have cp := doubled_gaussian_scale hn hs
  rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hN.le] at cp
  rw [←cp,←hp]
  ring

theorem positive_center_coefficient {m : ℕ} (hm : 0<m) {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi)
    {B logB : ℂ→ℂ} (hb : 0<(B (Real.cos φ)).im) (hl : exp (logB (Real.cos φ))=B (Real.cos φ))
    {Lt Lh : ℂ} (ht : exp Lt=((m+1:ℕ):ℂ)*I) (hh : exp Lh=B (Real.cos φ)/2)
    (hlo : -Real.pi<(Lt-Lh).im) (hhi : (Lt-Lh).im<Real.pi) :
    let n:=m+1
    let a:=alpha n
    let k:=⌊a⌋₊
    let v:=(k:ℝ)+1-a
    I^(v:ℂ)*((-1:ℂ)^k*positiveAmplitude (n:=n) φ B logB (0,0)*(n:ℂ)^k*
      (LocalPeriod.literalGaussian m:ℂ)*(Real.Gamma v:ℂ)*exp (-(a:ℂ)*Lh-(v:ℂ)*Lt))=
      positiveLeading n (Real.sin φ) (B (Real.cos φ)) (logB (Real.cos φ)) := by
  let n:=m+1
  let a:=alpha n
  let k:=⌊a⌋₊
  let v:=(k:ℝ)+1-a
  let s:=Real.sin φ
  let b:ℂ:=Real.cos φ
  have hN : 0<n := Nat.succ_pos _
  have hs : 0<s := Real.sin_pos_of_pos_of_lt_pi h₀ hπ
  have hB₀ : B b≠0 := fun e=>hb.ne' (congrArg Complex.im e)
  have hsqrt:=anisotropy_square_root n hB₀ hl
  have hphase:=positive_radial_log_scale hN hb ht hh hlo hhi a v k (by dsimp only [v];ring)
  have hscale:=congrArg Complex.ofReal (gaussian_radial_scalar hN hs)
  have hcast : ((2*(n:ℝ)/centerDen n s:ℝ):ℂ)*(n:ℂ)^k*(fullGaussian n:ℂ)*
      (((2:ℝ)^a*(n:ℝ)^(-v):ℝ):ℂ)=(modelScale n s/2:ℝ) := by
    simpa only [ofReal_mul,ofReal_pow,ofReal_natCast] using hscale
  change I^(v:ℂ)*((-1:ℂ)^k*positiveAmplitude (n:=n) φ B logB 0*(n:ℂ)^k*
    (LocalPeriod.literalGaussian m:ℂ)*(Real.Gamma v:ℂ)*exp (-(a:ℂ)*Lh-(v:ℂ)*Lt))=_
  rw [positive_center_raw n h₀ hπ,gaussian_center_phase hN hs,literal_gaussian_exact hm]
  change _=((modelScale n s/2:ℝ):ℂ)*I^(1-(n:ℤ)^2)*(-1:ℂ)^k*
    (if Odd n then exp (logB b/2) else exp (log (B b)/2))*(Real.Gamma v:ℂ)
  rw [←hcast,←hsqrt]
  calc
    _ = (I^(v:ℂ)*exp (-(a:ℂ)*Lh-(v:ℂ)*Lt))*
        (((2*(n:ℝ)/centerDen n s:ℝ):ℂ)*(n:ℂ)^k*(fullGaussian n:ℂ))*
        (I^(1-(n:ℤ)^2)*(-1:ℂ)^k*exp ((n:ℂ)^2*logB b/2)*(Real.Gamma v:ℂ)) := by ring
    _ = _ := by rw [hphase];ring

theorem physical_positive_cutoff_limit {m : ℕ} (hm : 0<m) {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi)
    (hp : exp (((m+1:ℕ):ℂ)*(φ:ℂ)*I)=1) {B logB : ℂ→ℂ}
    (hB : AnalyticAt ℂ B (Real.cos φ:ℂ)) (hL : AnalyticAt ℂ logB (Real.cos φ:ℂ))
    (hb : 0<(B (Real.cos φ)).im) (hl : exp (logB (Real.cos φ))=B (Real.cos φ)) :
    let n:=m+1
    let k:=⌊alpha n⌋₊
    let v:=(k:ℝ)+1-alpha n
    ∃ r>0,r<Real.pi ∧ ∀ chi : constrainedPlane m→ℂ,Measurable chi →
      (∃ M : ℝ,∀ x,‖chi x‖≤M) → (∀ᶠ x in 𝓝 0,chi x=1) →
      (∀ x∉closedBall (0:constrainedPlane m) r,chi x=0) →
      Tendsto (fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)*
        iteratedDeriv k (positiveCutoffCoefficient m φ B logB chi) ((e:ℂ)*I))
        (𝓝[>] 0) (𝓝 (positiveLeading n (Real.sin φ) (B (Real.cos φ)) (logB (Real.cos φ)))) := by
  let n:=m+1
  let a:=alpha n
  let k:=⌊a⌋₊
  let v:=(k:ℝ)+1-a
  let b:ℂ:=Real.cos φ
  have hN : 0<n := Nat.succ_pos _
  have hn : (n:ℂ)≠0 := by exact_mod_cast hN.ne'
  have hnB : B b/2≠0 := div_ne_zero (fun e=>hb.ne' (congrArg Complex.im e)) (by norm_num)
  have hD : AnalyticAt ℂ (positiveDenominator (n:=n) φ B) (0,0) :=
    analyticAt_const.mul (phase_analytic_center h₀ hπ hB)
  obtain ⟨Lt,Lh,ht,hh,_,hlo,hhi,R,hR,H⟩:=LocalPeriod.manuscript_local_period hm
    (positiveAmplitude_analytic h₀ hπ hB hL) hD hn hnB (positiveDenominator_remainder m h₀ hπ hB)
    (positive_common_half_plane hN hb)
  let r:=min R (Real.pi/2)
  have hr:r>0 := lt_min hR (half_pos Real.pi_pos)
  have hrπ:r<Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  refine ⟨r,hr,hrπ,?_⟩
  intro chi hchi hbound hone hsupport
  obtain ⟨P,Q,u,δ,hP,hQ,hQ0,hδ,hu,hu',hdec,htop,hlow⟩:=H chi hchi hbound hone
    (fun x hx=>hsupport x (fun h=>hx (closedBall_subset_closedBall (min_le_left _ _) h)))
  have hv:0<v := sub_pos.mpr (Nat.lt_floor_add_one a)
  have hlim:=sharp_ray_limit k hv _ htop
  change Tendsto _ _ (𝓝 (I^(v:ℂ)*((-1:ℂ)^k*positiveAmplitude (n:=n) φ B logB (0,0)*(n:ℂ)^k*
    (LocalPeriod.literalGaussian m:ℂ)*(Real.Gamma v:ℂ)*exp (-(a:ℂ)*Lh-(v:ℂ)*Lt)))) at hlim
  have hcenter := positive_center_coefficient hm h₀ hπ hb hl ht hh hlo hhi
  change I^(v:ℂ)*((-1:ℂ)^k*positiveAmplitude (n:=n) φ B logB (0,0)*(n:ℂ)^k*
    (LocalPeriod.literalGaussian m:ℂ)*(Real.Gamma v:ℂ)*exp (-(a:ℂ)*Lh-(v:ℂ)*Lt))=_ at hcenter
  rw [hcenter] at hlim
  apply hlim.congr'
  have hparam : Tendsto (fun e : ℝ=>b+(e:ℂ)*I) (𝓝[>] 0) (𝓝 b) :=
    by simpa using ((show ContinuousAt (fun e : ℝ=>b+(e:ℂ)*I) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
    hparam.eventually hB.eventually_analyticAt,
    hparam.eventually ((continuous_im.continuousAt.comp hB.continuousAt).eventually (Ioi_mem_nhds hb))] with e he ha hbe
  rw [physical_positive_cutoff_jets h₀ hπ hp logB (by simpa using he) ha.continuousAt hbe hrπ chi hsupport k]

end
end LinIsing.UISDC.Noncollinear

