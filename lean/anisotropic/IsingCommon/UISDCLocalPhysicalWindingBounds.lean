import IsingCommon.UISDCLocalRoughDensity
import IsingCommon.UISDCLocalPointExtraction
import IsingCommon.UISDCLocalWindingRootCommon
import IsingCommon.UISDCLocalWindingPairRelative
import IsingCommon.UISDCLocalPrescribedLoss

/-! Every selected physical pole, on every allowed winding, has the
same uniform nonzero slope and the explicit Vandermonde majorant. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open IsingBulk.AnisoF002.RegularTail
open scoped Topology BigOperators

theorem rough_slope_size {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) {K : ℝ} (hK : 0<K) :
    ∃ σ₀>0,∃ c>0,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,∀ z : ℂ,let S := ∑ i,q i^2
      S<σ₀ → ‖z‖≤K*S/(n:ℝ) → c*(n:ℝ)≤‖deriv (chartGamma F η q) z‖ := by
  let a := fderiv ℂ (roughScalar F η) (0,0) (1,0)
  obtain ⟨ha,r,hr,σ,hσ,C,hC,H⟩ := rough_field_tube hF hη
  have ha' : 0<‖a‖ := norm_pos_iff.mpr ha
  refine ⟨min σ (r/K),lt_min hσ (div_pos hr hK),‖a‖/2,half_pos ha',?_⟩
  intro n hn q z
  let S := ∑ i,q i^2
  let f := smallAngleField F η q
  dsimp only
  intro hs hz
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hs₀ : 0≤S := Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hzr : z∈closedBall (0:ℂ) r := mem_closedBall_zero_iff.mpr (hz.trans ((div_le_self (mul_nonneg hK.le hs₀) hn').trans (by
    rw [mul_comm];exact ((lt_div_iff₀ hK).mp (hs.trans_le (min_le_right _ _))).le)))
  obtain ⟨hf,hb,_⟩ := H n hn q (hs.trans_le (min_le_left _ _))
  have hc : ‖a‖/2≤‖deriv f z‖ := by
    have ht := norm_sub_norm_le a (deriv f z)
    rw [norm_sub_rev a] at ht
    linarith only [ht,hb z hzr]
  have he : chartGamma F η q=fun w=>(n:ℂ)*f w+(n:ℂ)*((phase F:ℂ)*I) := small_angle_gamma F η q hn
  have hder := (((hf z hzr).differentiableAt.hasDerivAt.const_mul (n:ℂ)).add_const ((n:ℂ)*((phase F:ℂ)*I))).deriv
  rw [he,hder,norm_mul,Complex.norm_natCast,mul_comm]
  exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)

def roughWindingScale {s : ℕ} (F : Family s) (η : Fin s→ℂ) (n j : ℕ) (σ K c C : ℝ) :=
  (2/c)*roughDensityConstant n (F.chart 0 η) (Real.sin (phase F))/(n:ℝ)*
    Real.exp (C*(n:ℝ)*σ)*(2*(n:ℝ)/(1-K*σ))^(j+1)

theorem physical_rough_residue {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) {K : ℝ} (hK : 0<K) :
    ∃ σ₀>0,∃ c>0,∃ C>0,∀ σ∈Ioc (0:ℝ) σ₀,∀ r : ℝ,selectedPoleOn F η r σ K →
      ∀ n : ℕ,Odd n → F.denominator∣n → ∀ q∈smallConfigurations n σ,∀ j : ℕ,
        ‖poleTaylorDensity F η r j q‖ ≤ roughWindingScale F η n j σ K c C*
          (vandermondeSquared q/(∑ i,q i^2)^(j+1)) := by
  obtain ⟨S₁,hS₁,C,hC,hW⟩ := rough_density_at_root hF hη hK
  obtain ⟨S₂,hS₂,c,hc,hD⟩ := rough_slope_size hF hη hK
  let S₀ := min (min S₁ S₂) (1/(2*K))
  have hS₀ : 0<S₀ := lt_min (lt_min hS₁ hS₂) (by positivity)
  refine ⟨S₀,hS₀,c,hc,C,hC,?_⟩
  intro σ hσ r hsel n ho hd q hq j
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
  have hA := hW n hn q T (hq.2.trans_le (hσ.2.trans ((min_le_left _ _).trans (min_le_left _ _)))) hup hz
  have hB := hD n hn q T (hq.2.trans_le (hσ.2.trans ((min_le_left _ _).trans (min_le_right _ _)))) hup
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

end
end LinIsing.UISDC.Negative

/-! The positive beta period bounds each true Laurent winding. The
hard-ball version covers every j, including the divergent beta regime. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory Real
open IsingBulk.AnisoF002.NegativeHT.Angular IsingBulk.AnisoF002.RegularTail
open scoped Topology BigOperators

theorem winding_vandermonde {d : ℕ} (k : ℤ) (v : constrainedPlane d) :
    vandermondeSquared (realWindingAngles k v)=planeVandermonde v := by
  unfold planeVandermonde
  simp [vandermondeSquared,realWindingAngles]

theorem least_winding_mass (d : ℕ) (k : ℤ) : π^2/((d+1:ℕ):ℝ)≤windingMass d k := by
  have hk : oddLift k≠0 := by unfold oddLift;omega
  have hi : 1≤|(oddLift k:ℝ)| := by exact_mod_cast (show (1:ℤ)≤|oddLift k| by have := abs_pos.mpr hk;omega)
  have hsq : 1≤(oddLift k:ℝ)^2 := by simpa only [one_pow,sq_abs] using pow_le_pow_left₀ zero_le_one hi 2
  unfold windingMass
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq (sq_nonneg π)

theorem physical_winding_bounds {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) {K : ℝ} (hK : 0<K) :
    ∃ σ₀>0,∃ c>0,∃ C>0,∀ σ∈Ioc (0:ℝ) σ₀,∀ r : ℝ,selectedPoleOn F η r σ K →
      ∀ d : ℕ,Odd (d+1) → F.denominator∣d+1 → ∀ j : ℕ,∀ k : ℤ,
      let n := d+1
      let N : ℝ := n
      let H := roughWindingScale F η n j σ K c C
      let M := windingMass d k
      (alpha n<(j:ℝ)+1 → ‖physicalWindingPole F η r σ j d k‖≤H*roughBetaValue n j M) ∧
        ‖physicalWindingPole F η r σ j d k‖≤H*(N/π^2)^(j+1)*(fullGaussian n*σ^(alpha n)/Real.Gamma (alpha n+1)) := by
  obtain ⟨S,hS,c,hc,C,hC,hrough⟩ := physical_rough_residue hF hη hK
  let S₀ := min S (1/(2*K))
  refine ⟨S₀,lt_min hS (by positivity),c,hc,C,hC,?_⟩
  intro σ hσ r hsel d ho hd j k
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
    have h := hrough σ ⟨hσ.1,hσ.2.trans (min_le_left _ _)⟩ r hsel n ho hd (realWindingAngles k v) hq j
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

end
end LinIsing.UISDC.Negative

/-! The positive and negative unit winding terms in the actual angular
coefficient decomposition are the two computed beta periods. All
comparisons use one radius, one cutoff and the same selected physical pole. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators

theorem matched_winding_densities {s d : ℕ} (F : Family s) (η : Fin s→ℂ) {r σ K : ℝ}
    (hsel : selectedPoleOn F η r σ K) (ho : Odd (d+1)) (hd : F.denominator∣d+1)
    {T : complexPlane (d+1)→ℂ}
    (hroot : ∀ v∈windingRegion d σ,windingField F η (complexify v:Fin (d+1)→ℂ) (T (complexify v))=0)
    (hball : ∀ v∈windingRegion d σ,T (complexify v)∈ball 0 r) (j : ℕ) :
    physicalWindingPole F η r σ j d 0=∫ v in windingRegion d σ,windingDensity F η j (windingCenter (d+1)) T v ∂independentMeasure d ∧
      physicalWindingPole F η r σ j d (-1)=∫ v in windingRegion d σ,windingDensity F η j (-windingCenter (d+1)) (fun z=>T (-z)) v ∂independentMeasure d := by
  let n := d+1
  let c := windingCenter n
  let U := windingRegion d σ
  have hm : MeasurableSet U := measurableSet_lt (continuous_norm.pow 2).measurable measurable_const
  have hab (v : constrainedPlane d) (hv : v∈U) : -v∈U := by simpa only [U,windingRegion,mem_ofPred_eq,norm_neg] using hv
  have hplus (v : constrainedPlane d) (hv : v∈U) :
      selectedPole F η r (realWindingAngles 0 v)=T (complexify v) := by
    have hv' : v∈realWindingRegion d σ 0 := (winding_radius_first d σ).1.symm ▸ hv
    have hq := (small_real_winding 0 v σ).mpr hv'
    apply Eq.symm
    apply ((hsel n ho hd).2 _ hq).2.2.2 _ (ball_subset_closedBall (hball _ hv))
    change edgeGamma _ _ _ _=_
    rw [positive_winding_angles]
    exact (windingField_zero_iff F η _ _ (Nat.succ_pos d)).mp (hroot v hv)
  have hminus (v : constrainedPlane d) (hv : v∈U) :
      selectedPole F η r (realWindingAngles (-1) v)=T (complexify (-v)) := by
    have hv' : v∈realWindingRegion d σ (-1) := (winding_radius_first d σ).2.symm ▸ hv
    have hq := (small_real_winding (-1) v σ).mpr hv'
    have huniq := ((hsel n ho hd).2 _ hq).2.2.2 (T (complexify (-v))) (ball_subset_closedBall (hball _ (hab v hv)))
    apply Eq.symm
    apply huniq
    change edgeGamma _ _ _ _=_
    rw [negative_winding_angles,reflected_phase_sum]
    exact (windingField_zero_iff F η _ _ (Nat.succ_pos d)).mp (hroot (-v) (hab v hv))
  constructor
  · unfold physicalWindingPole
    rw [(winding_radius_first d σ).1]
    apply setIntegral_congr_fun hm
    intro v hv
    simp only [poleTaylorDensity,windingDensity,positive_winding_angles,hplus v hv]
  · unfold physicalWindingPole
    rw [(winding_radius_first d σ).2]
    apply setIntegral_congr_fun hm
    intro v hv
    change poleTaylorDensity F η r j (realWindingAngles (-1) v) = windingDensity F η j (-c) (fun z=>T (-z)) v
    have hang : (fun i=>(realWindingAngles (-1) v i:ℂ)) = shapeAngles (-c) v := by
      rw [negative_winding_angles]
      simpa only [neg_neg] using (reflected_shape_angles c (-v)).symm
    simp only [poleTaylorDensity,windingDensity,hminus v hv,hang,complexify_neg]

theorem unit_windings_of_true_coefficient {s : ℕ} {F : Family s} (hF : Admissible F)
    {η : Fin s→ℂ} (hη : η∈parameterSet F) {r : ℝ} (hr : 0<r) :
    ∃ σ₀>0,∃ κ>0,∃ C>0,∀ σ∈Ioc (0:ℝ) σ₀,∀ K : ℝ,selectedPoleOn F η r σ K →
      ∀ᶠ d : ℕ in atTop,Odd (d+1) → F.denominator∣d+1 → ∀ j : ℕ,1≤j →
        let n := d+1
        let N : ℝ := n
        let δ := N/Real.sqrt j
        δ≤κ → model F η n j≠0 ∧ ∃ E : ℂ,
          physicalWindingPole F η r σ j d 0+physicalWindingPole F η r σ j d (-1)=model F η n j*(1+E) ∧
            ‖E‖≤C*(δ+Real.exp (-N^2)) ∧ (Real.log j<N → ‖E‖≤C*δ) := by
  obtain ⟨S,hS,κ,hκ,C,hC,D,hD,h⟩ := physical_winding_pair_relative_cutoff hF hη
  refine ⟨min 1 S,lt_min zero_lt_one hS,κ,hκ,C,hC,?_⟩
  intro σ hσ K hsel
  filter_upwards [h σ ⟨hσ.1,hσ.2.trans (min_le_right _ _)⟩,sharp_winding_in_any_disk hF hη hr hD] with d H hnear
  intro ho hd j hj
  dsimp only
  intro hδ
  obtain ⟨T,_,hT,hM⟩ := H ho
  have hin (v : constrainedPlane d) (hv : v∈windingRegion d σ) : T (complexify v)∈ball 0 r := by
    have hb : ‖v‖^2<1 := hv.trans_le ((sub_le_self σ (by positivity)).trans (hσ.2.trans (min_le_left _ _)))
    exact hnear v hb _ (hT v hv).2.2
  obtain ⟨hp,hm⟩ := matched_winding_densities F η hsel ho hd (fun v hv=>(hT v hv).1) hin j
  obtain ⟨_,_,hne,E,he,hr,hr'⟩ := hM j hj hδ
  exact ⟨hne,E,by rw [hp,hm];exact he,hr,hr'⟩

end
end LinIsing.UISDC.Negative

/-! The physical odd-order sum with its original support and its finite
winding decomposition, for the same radius, cutoff and derivative index. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory BoundaryJets.Tails
open scoped Topology BigOperators

def resonantHalfIndex (p k : ℕ) := (resonantParticle p k-1)/2

theorem resonant_half_index {p : ℕ} (ho : Odd p) (k : ℕ) :
    2*resonantHalfIndex p k+1=resonantParticle p k := by
  obtain ⟨m,hm⟩ := resonant_odd ho k
  unfold resonantHalfIndex
  rw [hm]
  omega

theorem resonant_half_injective {p : ℕ} (ho : Odd p) : Function.Injective (resonantHalfIndex p) := by
  have hp : 0<p := Nat.pos_of_ne_zero (by intro h;subst p;simp at ho)
  intro a b hab
  have he := congrArg (fun k : ℕ=>2*k+1) hab
  change 2*resonantHalfIndex p a+1=2*resonantHalfIndex p b+1 at he
  rw [resonant_half_index ho,resonant_half_index ho] at he
  have hh := Nat.eq_of_mul_eq_mul_left hp he
  omega

theorem physical_resonant_reindex {s : ℕ} {F : Family s} (hF : Admissible F) (η : Fin s→ℂ)
    (r σ : ℝ) (j : ℕ) :
    (∑' m : ℕ,truePoleCoefficient F η r σ j (2*m))=
      ∑' k : ℕ,truePoleCoefficient F η r σ j (resonantParticle F.denominator k-1) := by
  let p := F.denominator
  have hodd : Odd p := hF.2.1
  have he (k : ℕ) : 2*resonantHalfIndex p k=resonantParticle p k-1 := by
    have h := resonant_half_index hodd k
    omega
  symm
  calc
    _=∑' k,truePoleCoefficient F η r σ j (2*resonantHalfIndex p k) :=
      tsum_congr (fun k=>congrArg (truePoleCoefficient F η r σ j) (he k).symm)
    _= _ := by
      apply (resonant_half_injective hodd).tsum_eq (f:=fun m : ℕ=>truePoleCoefficient F η r σ j (2*m))
      intro m hm
      have hd : p∣2*m+1 := by
        by_contra h
        exact hm (true_pole_nonmultiple_zero F η r σ j h)
      obtain ⟨k,hk⟩ := all_odd_multiples (show Odd (2*m+1) from ⟨m,rfl⟩) hd
      exact ⟨k,by have hh := resonant_half_index hodd k;omega⟩

theorem physical_resonant_winding_formula {s : ℕ} {F : Family s} (hF : Admissible F)
    {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ σ₀>0,∃ r>0,∃ K>0,∀ σ∈Ioc (0:ℝ) σ₀,selectedPoleOn F η r σ K ∧ ∃ D>0,∀ j : ℕ,
      let A := fun k : ℕ=>truePoleCoefficient F η r σ j (resonantParticle F.denominator k-1)
      let R := trueAnalyticRemainder F η r σ j
      Summable (fun k=>‖A k‖) ∧ boundaryJet F η j=(∑' k,A k)+R ∧
      ‖R‖≤Real.exp (((j:ℝ)/2)*Real.log (j+2)+D*(j:ℝ)+D) ∧
      ∀ k : ℕ,let d := resonantParticle F.denominator k-1
        A k=∑ u∈(transferLiftIndices d).filter (fun u=>windingMass d u<σ),physicalWindingPole F η r σ j d u := by
  obtain ⟨S,hS,r,hr,K,hK,H⟩ := physical_full_pole_expansion hF hη
  refine ⟨min S (Real.pi^2),lt_min hS (sq_pos_of_pos Real.pi_pos),r,hr,K,hK,?_⟩
  intro σ hσ
  obtain ⟨hsel,a,ha,A,hA,κ,hκ,C,hC,D,hD,h⟩ := H σ ⟨hσ.1,hσ.2.trans (min_le_left _ _)⟩
  have hπ := hσ.2.trans (min_le_right _ _)
  refine ⟨hsel,D,hD,?_⟩
  intro j
  obtain ⟨hint,hp,_,hdecomp,hh,he⟩ := h j
  let p := F.denominator
  let index := resonantHalfIndex p
  have hodd : Odd p := hF.2.1
  have hdim (k : ℕ) : 2*index k=resonantParticle p k-1 := by
    have H := resonant_half_index hodd k
    change 2*resonantHalfIndex p k=resonantParticle p k-1
    omega
  have hs := hp.comp_injective (resonant_half_injective hodd)
  have hs' : Summable (fun k=>‖truePoleCoefficient F η r σ j (resonantParticle p k-1)‖) := by
    change Summable (fun k=>‖truePoleCoefficient F η r σ j (2*index k)‖) at hs
    simpa only [hdim] using hs
  refine ⟨hs',hdecomp.trans (congrArg (·+_) (physical_resonant_reindex hF η r σ j)),hh.trans he,?_⟩
  intro k
  let n := resonantParticle p k
  let d := n-1
  have hn : 2*index k+1=n := resonant_half_index hodd k
  have hdn : d+1=n := by dsimp only [d];omega
  have hdo : Odd (d+1) := by rw [hdn];exact resonant_odd hodd k
  have hdv : F.denominator∣d+1 := by rw [hdn];exact dvd_mul_right _ _
  have hi := (hint (index k)).1
  rw [hdim k] at hi
  change truePoleCoefficient F η r σ j d=∑ u∈(transferLiftIndices d).filter (fun u=>windingMass d u<σ),physicalWindingPole F η r σ j d u
  rw [original_pole_windings F η hsel hπ hdo hdv j hi]
  apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro u hu hnu
  exact winding_value_eq_zero F η r σ j u (le_of_not_gt (fun hu' => hnu (Finset.mem_filter.mpr ⟨hu,hu'⟩)))

end
end LinIsing.UISDC.Negative
