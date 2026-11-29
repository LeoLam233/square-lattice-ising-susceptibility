import IsingCommon.UISDCLocalBorelPoleKernel
import IsingCommon.UISDCLocalPoleJet
import IsingCommon.UISDCLocalFarConfigurations
import IsingCommon.UISDCLocalHalfJetGrowth
import IsingCommon.UISDCLocalPhysicalJetSum
import IsingCommon.UISDCLocalWindingIntegrals

/-! The complete physical boundary coefficient, its angular residue and the finite odd winding decomposition. Each section carries its original manuscript dependency. -/

/-! The three original configuration regions on the true constrained Haar
torus give a single c/n coefficient bound after removing the moving pole. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory BoundaryJets.Tails
open scoped Topology BigOperators

def selectedPoleOn {s : ℕ} (F : Family s) (η : Fin s→ℂ) (r σ K : ℝ) : Prop :=
  ∀ n : ℕ,Odd n → F.denominator∣n →
    let T := selectedPole (n:=n) F η r
    let U := smallConfigurations n σ
    (∀ j : ℕ,ContinuousOn (poleTaylorDensity F η r j) U) ∧
    ∀ q∈U,let S := ∑ i,q i^2
      let G := chartGamma F η q
      G (T q)=(n:ℂ)*((phase F:ℂ)*I) ∧
        (1-K*σ)*S/(2*(n:ℝ))≤‖T q‖ ∧ ‖T q‖≤K*S/(n:ℝ) ∧
        ∀ z∈closedBall (0:ℂ) r,G z=(n:ℂ)*((phase F:ℂ)*I) → z=T q

def angularPolePart {s n : ℕ} (F : Family s) (η : Fin s→ℂ) (r σ : ℝ) (j : ℕ) (q : Fin n→ℝ) : ℂ :=
  if F.denominator∣n then (smallConfigurations n σ).indicator (poleTaylorDensity F η r j) q else 0

def fullDiskBound {n : ℕ} (G H : ℂ→ℂ) (a A κ C : ℝ) :=
  AnalyticOnNhd ℂ (cothWeight G H) (closedBall 0 (a/(n:ℝ))) ∧
  ∀ z∈closedBall 0 (a/(n:ℝ)),‖cothWeight G H z‖≤C*(A^n*Real.exp (-κ*(n:ℝ)^2))

def pointRemainderBound (a A κ C : ℝ) (n j : ℕ) :=
  (a⁻¹*(n:ℝ))^j*(C*(A^n*Real.exp (-κ*(n:ℝ)^2)))

theorem pointRemainderBound_mono {a a' A A' κ κ' C C' : ℝ} {n j : ℕ}
    (ha : 0<a') (hA : 0<A) (hC : 0<C) (hr : a'≤a) (hA' : A≤A') (hk : κ'≤κ) (hC' : C≤C') :
    pointRemainderBound a A κ C n j≤pointRemainderBound a' A' κ' C' n j := by
  unfold pointRemainderBound
  have hp : 0<a := ha.trans_le hr
  have hi := mul_le_mul_of_nonneg_right (inv_anti₀ ha hr) (Nat.cast_nonneg n : 0≤(n:ℝ))
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hk) (sq_nonneg (n:ℝ)))
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hi j)
    (mul_le_mul hC' (mul_le_mul (pow_le_pow_left₀ hA.le hA' n) he (Real.exp_nonneg _) (pow_nonneg (hA.le.trans hA') _))
      (by positivity) (hC.le.trans hC')) (by positivity) (by positivity)

theorem bound_full_disk_jet {n : ℕ} {G H : ℂ→ℂ} {a A κ C : ℝ} (hn : 0<n) (ha : 0<a)
    (h : fullDiskBound (n:=n) G H a A κ C) (j : ℕ) : ‖scalarJet (cothWeight G H) j‖≤pointRemainderBound a A κ C n j := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  have hscale : (a/(n:ℝ))⁻¹=a⁻¹*(n:ℝ) := by rw [inv_div,div_eq_mul_inv,mul_comm]
  simpa only [pointRemainderBound,hscale] using bounded_disk_coefficient (div_pos ha hp) h.1 h.2 j

theorem physical_pointwise_extraction {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ σ₀>0,∃ r>0,∃ K>0,∀ σ∈Ioc (0:ℝ) σ₀,selectedPoleOn F η r σ K ∧ ∃ a>0,∃ A>0,∃ κ>0,∃ C>0,∀ d : ℕ,Odd (d+1) → ∀ j : ℕ,
      let P := angularPolePart F η r σ j (n:=d+1)
      Measurable (fun x : Fin d→ℝ=>P (physicalShortDisplacements x)) ∧
        ∀ x : Fin d→ℝ,‖scalarJet (fun t=>oddTorusDensity F η t x) j-P (physicalShortDisplacements x)‖≤
          pointRemainderBound a A κ C (d+1) j := by
  classical
  have index_of_multiple {n : ℕ} (ho : Odd n) (hd : F.denominator∣n) :
      ∃ k,n=resonantParticle F.denominator k := by
    obtain ⟨q,rfl⟩ := hd
    obtain ⟨k,hk⟩ := (Nat.odd_mul.mp ho).2
    exact ⟨k,congrArg (F.denominator*·) hk⟩
  obtain ⟨S₁,hS₁,a₁,ha₁,r,hr,K,hK,A₁,hA₁,k₁,hk₁,C₁,hC₁,hP⟩ := physical_borel_pole_kernel hF hη
  obtain ⟨S₂,hS₂,a₂,ha₂,A₂,hA₂,k₂,hk₂,C₂,hC₂,hN⟩ := actual_nonresonant_kernel hF hη
  let S := min S₁ S₂
  refine ⟨S,lt_min hS₁ hS₂,r,hr,K,hK,?_⟩
  intro σ hσ
  constructor
  · intro n ho hd
    obtain ⟨k,he⟩ := index_of_multiple ho hd
    obtain ⟨_,hcont,hpoint⟩ := hP σ ⟨hσ.1,hσ.2.trans (min_le_left _ _)⟩ k
    rw [←he] at hcont hpoint
    refine ⟨fun j=>(hcont j).1,?_⟩
    intro q hq
    obtain ⟨_,hr,_,_,hl,hu,huniq,_⟩ := hpoint q hq
    exact ⟨hr,hl,hu,huniq⟩
  obtain ⟨a₃,ha₃,A₃,hA₃,k₃,hk₃,C₃,hC₃,hFar⟩ := physical_far_kernel hF (K:={η}) isCompact_singleton (singleton_subset_iff.mpr hη) hσ.1
  let a := min a₁ (min a₂ a₃)
  let A := max A₁ (max A₂ A₃)
  let κ := min k₁ (min k₂ k₃)
  let C := max C₁ (max C₂ C₃)
  have ha : 0<a := lt_min ha₁ (lt_min ha₂ ha₃)
  have hA : 0<A := hA₁.trans_le (le_max_left _ _)
  have hk : 0<κ := lt_min hk₁ (lt_min hk₂ hk₃)
  have hC : 0<C := hC₁.trans_le (le_max_left _ _)
  refine ⟨a,ha,A,hA,κ,hk,C,hC,?_⟩
  intro d ho j
  let n := d+1
  let P := angularPolePart (n:=n) F η r σ j
  let U := smallConfigurations n σ
  let Q := physicalShortDisplacements (d:=d)
  let B := pointRemainderBound a A κ C n j
  have hp : 0<(n:ℝ) := by dsimp [n];positivity
  have hm₁ : pointRemainderBound a₁ A₁ k₁ C₁ n j≤B := pointRemainderBound_mono ha hA₁ hC₁ (min_le_left _ _) (le_max_left _ _) (min_le_left _ _) (le_max_left _ _)
  have hm₂ : pointRemainderBound a₂ A₂ k₂ C₂ n j≤B := pointRemainderBound_mono ha hA₂ hC₂ ((min_le_right _ _).trans (min_le_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) ((min_le_right _ _).trans (min_le_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))
  have hm₃ : pointRemainderBound a₃ A₃ k₃ C₃ n j≤B := pointRemainderBound_mono ha hA₃ hC₃ ((min_le_right _ _).trans (min_le_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) ((min_le_right _ _).trans (min_le_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  have hq (x : Fin d→ℝ) (i : Fin n) : |Q x i|≤Real.pi := transferShortAngle_abs_le _
  have hsum (x : Fin d→ℝ) : 0<∑ i,(Q x i)^2 := (div_pos (sq_pos_of_pos Real.pi_pos) hp).trans_le (physical_winding_shape ho x).2.2.2.1
  have hfar (x : Fin d→ℝ) (hx : Q x∉U) : ‖scalarJet (fun t=>oddTorusDensity F η t x) j‖≤B := by
    have hs : σ≤∑ i,(Q x i)^2 := le_of_not_gt (fun he=>hx ⟨hsum x,he⟩)
    exact (bound_full_disk_jet (Nat.succ_pos d) ha₃ (G:=chartGamma F η (Q x)) (H:=chartWeight F η (Q x)) (hFar η (mem_singleton _) n (Nat.succ_pos d) _ (hq x) hs) j).trans hm₃
  by_cases hd : F.denominator∣n
  · obtain ⟨k,he⟩ := index_of_multiple ho hd
    obtain ⟨hT,hcont,hPT⟩ := hP σ ⟨hσ.1,hσ.2.trans (min_le_left _ _)⟩ k
    rw [←he] at hT hcont hPT
    have hPQ (q : Fin n→ℝ) : P q=U.indicator (poleTaylorDensity F η r j) q := by
      change (if F.denominator∣n then U.indicator (poleTaylorDensity F η r j) q else 0)=_
      exact ite_eq_left hd
    refine ⟨?_,?_⟩
    · change Measurable (fun x=>P (Q x))
      simp_rw [hPQ]
      exact chart_pole_torus_measurable F η r σ j (hcont j).1
    · intro x
      by_cases hx : Q x∈U
      · obtain ⟨_,_,hnz,_,_,_,_,hs⟩ := hPT (Q x) hx
        have hb := (moving_pole_taylor_bound (div_pos ha₁ hp) hnz hs j).1
        have hpval : P (Q x)= (-(2*chartWeight F η (Q x) (selectedPole F η r (Q x))/deriv (chartGamma F η (Q x)) (selectedPole F η r (Q x))))/(selectedPole F η r (Q x))^(j+1) := by
          rw [hPQ,Set.indicator_of_mem hx]
          change (-2)*chartWeight F η (Q x) _ / deriv (chartGamma F η (Q x)) _ / _=_
          ring
        change ‖scalarJet (fun t=>oddTorusDensity F η t x) j-P (Q x)‖≤B
        rw [hpval]
        apply le_trans _ hm₁
        have hscale : (a₁/(n:ℝ))⁻¹=a₁⁻¹*(n:ℝ) := by rw [inv_div,div_eq_mul_inv,mul_comm]
        change ‖scalarJet (cothWeight (chartGamma F η (Q x)) (chartWeight F η (Q x))) j - _‖≤_
        rw [pointRemainderBound,←hscale]
        exact hb
      · have hpval : P (Q x)=0 := by rw [hPQ,Set.indicator_of_notMem hx]
        change ‖scalarJet (fun t=>oddTorusDensity F η t x) j-P (Q x)‖≤B
        rw [hpval,sub_zero];exact hfar x hx
  · have hpval : ∀ q,P q=0 := fun _=>ite_eq_right hd
    refine ⟨?_,?_⟩
    · change Measurable (fun x=>P (Q x))
      simp_rw [hpval]
      exact measurable_const
    intro x
    change ‖scalarJet (fun t=>oddTorusDensity F η t x) j-P (Q x)‖≤B
    rw [hpval,sub_zero]
    by_cases hx : Q x∈U
    · exact (bound_full_disk_jet (Nat.succ_pos d) ha₂ (G:=chartGamma F η (Q x)) (H:=chartWeight F η (Q x))
        (hN n (Nat.succ_pos d) hd _ (hq x) (hx.2.trans_le (hσ.2.trans (min_le_right _ _)))) j).trans hm₂
    · exact hfar x hx

end
end LinIsing.UISDC.Negative

/-! Integrate over the actual constrained Haar cube. The dispersive pole
coefficient and the Gaussian analytic remainder are both absolutely
integrable at each particle order, including every angular seam. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory BoundaryJets.Tails
open scoped Topology BigOperators

def truePoleCoefficient {s : ℕ} (F : Family s) (η : Fin s→ℂ) (r σ : ℝ) (j d : ℕ) :=
  ∫ x in fundamentalCube d,angularPolePart F η r σ j (physicalShortDisplacements x)

theorem true_pole_nonmultiple_zero {s d : ℕ} (F : Family s) (η : Fin s→ℂ) (r σ : ℝ) (j : ℕ)
    (h : ¬F.denominator∣d+1) : truePoleCoefficient F η r σ j d=0 := by
  simp only [truePoleCoefficient,angularPolePart,ite_eq_right h,integral_zero]

theorem physical_integrated_pole {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ σ₀>0,∃ r>0,∃ K>0,∀ σ∈Ioc (0:ℝ) σ₀,selectedPoleOn F η r σ K ∧ ∃ a>0,∃ A>0,∃ κ>0,∃ C>0,
      ∀ d : ℕ,Odd (d+1) → ∀ j : ℕ,
      IntegrableOn (fun x : Fin d→ℝ=>angularPolePart F η r σ j (physicalShortDisplacements x)) (fundamentalCube d) ∧
        ‖scalarJet (oddTorusTerm F η d) j-truePoleCoefficient F η r σ j d‖≤pointRemainderBound a A κ C (d+1) j := by
  obtain ⟨S,hS,r,hr,K,hK,h⟩ := physical_pointwise_extraction hF hη
  refine ⟨S,hS,r,hr,K,hK,?_⟩
  intro σ hσ
  obtain ⟨hsel,a,ha,A,hA,κ,hκ,C,hC,h⟩ := h σ hσ
  let V := 2*Real.pi
  have hV : 1≤V := by dsimp only [V];linarith only [Real.pi_gt_three]
  refine ⟨hsel,a,ha,A*V,mul_pos hA (zero_lt_one.trans_le hV),κ,hκ,C,hC,?_⟩
  intro d ho j
  let n := d+1
  let μ := volume.restrict (fundamentalCube d)
  let : IsFiniteMeasure μ := fundamentalCube_finite d
  let p := fun x : Fin d→ℝ=>angularPolePart F η r σ j (physicalShortDisplacements x)
  let b := fun x : Fin d→ℝ=>scalarJet (fun t=>oddTorusDensity F η t x) j
  let E := pointRemainderBound a A κ C n j
  have hE : 0≤E := by dsimp only [E,pointRemainderBound];positivity
  obtain ⟨hb,he⟩ := physical_particle_angular_coefficients hF hη d ho j
  obtain ⟨hm,hbnd⟩ := h d ho j
  have hrem : Integrable (fun x=>b x-p x) μ := (integrable_const E).mono'
    (hb.aestronglyMeasurable.sub hm.aestronglyMeasurable) (Eventually.of_forall hbnd)
  have hp : Integrable p μ := (hb.sub hrem).congr (Eventually.of_forall (fun x=>by change b x-(b x-p x)=p x;abel))
  refine ⟨hp,?_⟩
  have Hid : scalarJet (oddTorusTerm F η d) j-truePoleCoefficient F η r σ j d=∫ x,(b x-p x)∂μ := by
    change scalarJet (oddTorusTerm F η d) j-(∫ x,p x∂μ)=_
    exact (congrArg (fun z=>z-∫ x,p x∂μ) he).trans
      (integral_sub (show Integrable b μ from hb) hp).symm
  have hh := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun x=>b x-p x) (C:=E) (Eventually.of_forall hbnd)
  rw [Hid]
  change ‖∫ x,b x-p x∂μ‖≤E*(volume.restrict (fundamentalCube d)).real univ at hh
  rw [angular_cube_volume] at hh
  calc _≤E*V^d := hh
       _≤E*V^n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hV (Nat.le_succ d)) hE
       _=_ := by dsimp only [E,pointRemainderBound,n];rw [mul_pow];ring

end
end LinIsing.UISDC.Negative

/-! Manuscript 2247–2257. The genuine boundary Taylor jet of the full
physical odd series is the absolutely convergent sum of the moving
pole angular integrals and a half-logarithmic Gaussian remainder. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory BoundaryJets.Tails
open scoped Topology BigOperators

def trueAnalyticRemainder {s : ℕ} (F : Family s) (η : Fin s→ℂ) (r σ : ℝ) (j : ℕ) :=
  ∑' m : ℕ,(normalizedParticleJet F η m j 0-truePoleCoefficient F η r σ j (2*m))

theorem physical_full_pole_expansion {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ σ₀>0,∃ r>0,∃ K>0,∀ σ∈Ioc (0:ℝ) σ₀,selectedPoleOn F η r σ K ∧ ∃ a>0,∃ A>0,∃ κ>0,∃ C>0,∃ D>0,∀ j : ℕ,
      let p := fun m : ℕ=>truePoleCoefficient F η r σ j (2*m)
      let R := trueAnalyticRemainder F η r σ j
      (∀ m : ℕ,IntegrableOn (fun x : Fin (2*m)→ℝ=>angularPolePart F η r σ j (physicalShortDisplacements x))
        (fundamentalCube (2*m)) ∧ (¬F.denominator∣2*m+1 → p m=0)) ∧
      Summable (fun m=>‖p m‖) ∧ Summable (fun m=>‖normalizedParticleJet F η m j 0-p m‖) ∧
      boundaryJet F η j=(∑' m,p m)+R ∧
      ‖R‖≤∑' n : ℕ,pointRemainderBound a A κ C n j ∧
      (∑' n : ℕ,pointRemainderBound a A κ C n j)≤Real.exp (((j:ℝ)/2)*Real.log (j+2)+D*(j:ℝ)+D) := by
  obtain ⟨S,hS,r,hr,K,hK,hp⟩ := physical_integrated_pole hF hη
  obtain ⟨e,he,hbe⟩ := physical_boundary_jet_series hF (K:={η}) isCompact_singleton (singleton_subset_iff.mpr hη)
  refine ⟨S,hS,r,hr,K,hK,?_⟩
  intro σ hσ
  obtain ⟨hsel,a,ha,A,hA,κ,hκ,C,hC,hI⟩ := hp σ hσ
  obtain ⟨D,hD,hGauss⟩ := summable_gaussian_half_growth hA (inv_pos.mpr ha) hκ hC
  refine ⟨hsel,a,ha,A,hA,κ,hκ,C,hC,D,hD,?_⟩
  intro j
  let b := fun m : ℕ=>normalizedParticleJet F η m j 0
  let p := fun m : ℕ=>truePoleCoefficient F η r σ j (2*m)
  let u := fun n : ℕ=>pointRemainderBound a A κ C n j
  let w := fun m : ℕ=>2*m+1
  let v := fun m : ℕ=>b m-p m
  obtain ⟨hsum,hgrowth⟩ := hGauss j
  change Summable u at hsum
  have hu₀ (n : ℕ) : 0≤u n := by dsimp only [u,pointRemainderBound];positivity
  have hw : Function.Injective w := fun _ _ h=>by dsimp [w] at h;omega
  have hodd (m : ℕ) : Odd (2*m+1) := ⟨m,rfl⟩
  have hvb (m : ℕ) : ‖v m‖≤u (w m) := by
    simpa only [v,b,p,normalizedParticleJet,Complex.ofReal_zero,neg_zero,scalarJet,u,w] using (hI (2*m) (hodd m) j).2
  have hsu : Summable (u ∘ w) := hsum.comp_injective hw
  have hsnv := hsu.of_nonneg_of_le (fun m=>norm_nonneg (v m)) hvb
  have hsv : Summable v := hsnv.of_norm
  have hbound : ‖∑' m,v m‖≤∑' n,u n := (norm_tsum_le_tsum_norm hsnv).trans
    ((hsnv.tsum_le_tsum hvb hsu).trans (tsum_comp_le_tsum_of_inj hsum hu₀ hw))
  obtain ⟨hs,_,_,heq⟩ := hbe η (mem_singleton _) j
  have hb : Summable (fun m=>‖b m‖) := hs 0 ⟨le_rfl,he.le⟩
  have hpNorm : Summable (fun m=>‖p m‖) := (hb.add hsnv).of_nonneg_of_le (fun _=>norm_nonneg _) (fun m=>by
    have h := norm_sub_le (b m) (v m)
    rwa [show b m-v m=p m by dsimp only [v];abel] at h)
  refine ⟨fun m=>⟨(hI (2*m) (hodd m) j).1,true_pole_nonmultiple_zero F η r σ j⟩,hpNorm,hsnv,?_,hbound,hgrowth⟩
  change boundaryJet F η j=(∑' m,p m)+∑' m,v m
  rw [heq,←hpNorm.of_norm.tsum_add hsv]
  exact tsum_congr (fun m=>by change b m=p m+(b m-p m);abel)

end
end LinIsing.UISDC.Negative

/-! Literal restricted-domain form of the integrated Laurent coefficient
with the original d=n−1 independent angular measure. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory BoundaryJets.Tails
open scoped Topology BigOperators

def physicalPoleRegion (d : ℕ) (σ : ℝ) :=
  fundamentalCube d ∩ physicalShortDisplacements ⁻¹' smallConfigurations (d+1) σ

theorem actual_pole_region_formula {s d : ℕ} (F : Family s) (η : Fin s→ℂ) (r σ : ℝ) (j : ℕ)
    (hd : F.denominator∣d+1) :
    truePoleCoefficient F η r σ j d=
      ∫ x in physicalPoleRegion d σ,let q := physicalShortDisplacements x
        let t := selectedPole F η r q
        (-2)*chartWeight F η q t/deriv (chartGamma F η q) t/t^(j+1) := by
  classical
  let U := physicalShortDisplacements (d:=d) ⁻¹' smallConfigurations (d+1) σ
  let P := fun x : Fin d→ℝ => poleTaylorDensity F η r j (physicalShortDisplacements x)
  have hm : MeasurableSet U := (physical_displacements_measurable d) (smallConfigurations_open _ _).measurableSet
  have he (x : Fin d→ℝ) : angularPolePart F η r σ j (physicalShortDisplacements x)=U.indicator P x := by
    by_cases h : x∈U
    · simp only [angularPolePart,ite_eq_left hd,Set.indicator_of_mem (show physicalShortDisplacements x∈smallConfigurations (d+1) σ from h),Set.indicator_of_mem h];rfl
    · simp only [angularPolePart,ite_eq_left hd,Set.indicator_of_notMem (show physicalShortDisplacements x∉smallConfigurations (d+1) σ from h),Set.indicator_of_notMem h]
  unfold truePoleCoefficient
  simp_rw [he]
  rw [integral_indicator hm,Measure.restrict_restrict hm,Set.inter_comm]
  rfl

end
end LinIsing.UISDC.Negative

/-! The affine winding integral here contains the very same angular
pole appearing in the original physical Taylor coefficient. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set MeasureTheory Real Filter BoundaryJets.Tails
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped BigOperators Topology

def physicalWindingPole {s : ℕ} (F : Family s) (η : Fin s→ℂ) (r σ : ℝ) (j d : ℕ) (k : ℤ) :=
  ∫ v in realWindingRegion d σ k,poleTaylorDensity F η r j (realWindingAngles k v) ∂independentMeasure d

theorem original_pole_windings {s d : ℕ} (F : Family s) (η : Fin s→ℂ) {r σ K : ℝ}
    (hsel : selectedPoleOn F η r σ K) (hσ : σ≤π^2) (ho : Odd (d+1)) (hd : F.denominator∣d+1) (j : ℕ)
    (hint : IntegrableOn (fun x : Fin d→ℝ=>angularPolePart F η r σ j (physicalShortDisplacements x)) (fundamentalCube d)) :
    truePoleCoefficient F η r σ j d=∑ k∈transferLiftIndices d,physicalWindingPole F η r σ j d k := by
  let P := poleTaylorDensity (n:=d+1) F η r j
  have hq : angularPolePart F η r σ j=(smallConfigurations (d+1) σ).indicator P := by
    funext q
    exact ite_eq_left hd
  have hm := torus_pole_measurable F η r σ j ((hsel (d+1) ho hd).1 j)
  rw [hq] at hint
  simpa only [truePoleCoefficient,hq,physicalWindingPole] using torus_winding_integrals ho hσ P hm hint

theorem winding_value_eq_zero {s d : ℕ} (F : Family s) (η : Fin s→ℂ) (r σ : ℝ) (j : ℕ) (k : ℤ)
    (h : σ≤windingMass d k) : physicalWindingPole F η r σ j d k=0 := by
  have hv : realWindingRegion d σ k=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    change ‖v‖^2<σ-windingMass d k at hv
    linarith only [sq_nonneg ‖v‖,h,hv]
  simp only [physicalWindingPole,hv,Measure.restrict_empty,integral_zero_measure]

theorem physical_winding_sum {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ σ₀>0,∃ r>0,∃ K>0,∀ σ∈Ioc (0:ℝ) σ₀,selectedPoleOn F η r σ K ∧
      ∀ d : ℕ,Odd (d+1) → F.denominator∣d+1 → ∀ j : ℕ,
        truePoleCoefficient F η r σ j d=
          ∑ k∈(transferLiftIndices d).filter (fun k=>windingMass d k<σ),physicalWindingPole F η r σ j d k := by
  obtain ⟨S,hS,r,hr,K,hK,H⟩ := physical_integrated_pole hF hη
  refine ⟨min S (π^2),lt_min hS (sq_pos_of_pos pi_pos),r,hr,K,hK,?_⟩
  intro σ hσ
  obtain ⟨hsel,a,ha,A,hA,κ,hκ,C,hC,hp⟩ := H σ ⟨hσ.1,hσ.2.trans (min_le_left _ _)⟩
  refine ⟨hsel,?_⟩
  intro d ho hd j
  rw [original_pole_windings F η hsel (hσ.2.trans (min_le_right _ _)) ho hd j (hp d ho j).1]
  apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro k hk hnot
  apply winding_value_eq_zero
  exact le_of_not_gt (fun h=>hnot (Finset.mem_filter.mpr ⟨hk,h⟩))

end
end LinIsing.UISDC.Negative
