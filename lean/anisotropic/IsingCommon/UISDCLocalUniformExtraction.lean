import IsingCommon.UISDCLocalUniformKernelGeometry
import IsingCommon.UISDCLocalPointExtraction

/-! Every angular configuration and the actual odd physical coefficient
with constants uniform on the specified compact parameter family. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory BoundaryJets.Tails
open scoped Topology BigOperators

theorem uniform_oriented_density_box {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) :
    ∃ e>0,∀ η∈V,∀ n : ℕ,∀ q : Fin n→ℝ,∀ t : ℂ,‖t‖<e → (∀ i,|q i|<e) →
    let B := fun w=>F.chart w η
    let l := fun w=>chosenLog F.logSheet (B w)
    let Q := fun i=>(q i:ℂ)
    ContinuousAt l t ∧ (∀ i,AnalyticAt ℂ (physicalScalar F η) (t,Q i)) ∧
      edgeDividedWeight (phase F) B (l t) t Q≠0 := by
  let φ := phase F
  let z₀ := (φ:ℂ)*I
  have hsz : sinh z₀≠0 := by
    change sinh ((φ:ℂ)*I)≠0
    rw [sinh_mul_I,←ofReal_sin]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (admissible_sine_pos hF).ne') I_ne_zero
  obtain ⟨r₁,hr₁,L,hL,hl₁⟩ := uniform_chart_log_lipschitz hF hV hsub
  obtain ⟨r₂,hr₂,hpair⟩ := Metric.mem_nhds_iff.mp ((Complex.continuous_sinh.continuousAt (x:=z₀)).eventually_ne hsz)
  obtain ⟨r₃,hr₃,hsine⟩ := Metric.mem_nhds_iff.mp ((sineHalfDiv_analytic 0 trivial).continuousAt.eventually_ne (sineHalfDiv_zero ▸ (by norm_num : (1/2:ℂ)≠0)))
  obtain ⟨r,hr,hg⟩ := uniform_small_angle_germ hF hr₂
  let e := min (min r r₁) (r₃/2)
  have he : 0<e := lt_min (lt_min hr hr₁) (half_pos hr₃)
  refine ⟨e,he,?_⟩
  intro η hη n q t ht hq
  let Q := fun i=>(q i:ℂ)
  let g := physicalScalar F η
  let l := fun t:ℂ=>chosenLog F.logSheet (F.chart t η)
  have hty : ‖t‖<r₁ := ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hqn (i : Fin n) : ‖Q i‖<e := by simpa only [Q,Complex.norm_real,Real.norm_eq_abs] using hq i
  have box (i : Fin n) : (t,Q i)∈ball (0:ℂ × ℂ) r := by
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)),(hqn i).trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hgi (i : Fin n) : AnalyticAt ℂ g (t,Q i) := (hg η (hsub hη) _ (box i)).1
  have hgnear (i : Fin n) : g (t,Q i)∈ball z₀ r₂ := (hg η (hsub hη) _ (box i)).2
  have hhalf (i k) : (g (t,Q i)+g (t,Q k))/2∈ball z₀ r₂ := by
    rw [mem_ball,dist_eq_norm,show (g (t,Q i)+g (t,Q k))/2-z₀=((g (t,Q i)-z₀)+(g (t,Q k)-z₀))/2 by ring,norm_div,Complex.norm_two]
    exact (div_lt_iff₀ (by norm_num)).mpr ((norm_add_le _ _).trans_lt (by linarith only [mem_ball_iff_norm.mp (hgnear i),mem_ball_iff_norm.mp (hgnear k)]))
  have hsin (i k) : sineHalfDiv (Q i-Q k)≠0 := by
    apply hsine
    rw [mem_ball,dist_zero_right]
    have hrad : e≤r₃/2 := min_le_right _ _
    exact (norm_sub_le _ _).trans_lt (by linarith only [hqn i,hqn k,hrad])
  have hnorm : particleNormalization n (l t)≠0 := div_ne_zero (exp_ne_zero _) (mul_ne_zero (by exact_mod_cast n.factorial_ne_zero) (pow_ne_zero _ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))))
  refine ⟨((hl₁ η hη).1 _ (mem_ball_zero_iff.mpr hty)).continuousAt,hgi,?_⟩
  unfold edgeDividedWeight
  apply mul_ne_zero (mul_ne_zero hnorm (Finset.prod_ne_zero_iff.mpr (fun i _=>inv_ne_zero (hpair (hgnear i)))))
  exact Finset.prod_ne_zero_iff.mpr (fun p _=>div_ne_zero (pow_ne_zero 2 (hsin p.1 p.2)) (pow_ne_zero 2 (hpair (hhalf p.1 p.2))))

theorem uniform_borel_pole_kernel {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) :
    ∃ σ₀>0,∃ a>0,∃ r>0,∃ K>0,∃ A>0,∃ κ>0,∃ C>0,∀ η∈V,∀ σ∈Ioc (0:ℝ) σ₀,∀ k : ℕ,
      let n := resonantParticle F.denominator k
      let T := selectedPole (n:=n) F η r
      let U := smallConfigurations n σ
      ContinuousOn T U ∧ (∀ j : ℕ,ContinuousOn (poleTaylorDensity F η r j) U ∧
        Measurable (U.indicator (poleTaylorDensity F η r j))) ∧
      ∀ q∈U,let G := chartGamma F η q
        let H := chartWeight F η q
        let S := ∑ i,q i^2
        T q∈ball (0:ℂ) r ∧ G (T q)=(n:ℂ)*((phase F:ℂ)*I) ∧ T q≠0 ∧ deriv G (T q)≠0 ∧
          (1-K*σ)*S/(2*(n:ℝ))≤‖T q‖ ∧ ‖T q‖≤K*S/(n:ℝ) ∧
          (∀ z∈closedBall (0:ℂ) r,G z=(n:ℂ)*((phase F:ℂ)*I) → z=T q) ∧
          kernelSplitAt G H (T q) (a/(n:ℝ)) (C*(A^n*Real.exp (-κ*(n:ℝ)^2))) := by
  obtain ⟨S,hS,a,ha,r,hr,K,hK,A,hA,κ,hκ,C,hC,h⟩ := uniform_selected_kernel hF hV hsub
  obtain ⟨e,he,hbox⟩ := uniform_oriented_density_box hF hV hsub
  let σ₀ := min S (min (e/K) (e^2))
  have hσ₀ : 0<σ₀ := lt_min hS (lt_min (div_pos he hK) (sq_pos_of_pos he))
  refine ⟨σ₀,hσ₀,a,ha,r,hr,K,hK,A,hA,κ,hκ,C,hC,?_⟩
  intro η hη σ hσ k
  let n := resonantParticle F.denominator k
  let T := selectedPole (n:=n) F η r
  let U := smallConfigurations n σ
  have hp := hF.1
  have hn : 0<n := by dsimp [n,resonantParticle];exact Nat.mul_pos (by omega) (by omega)
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  obtain ⟨ht,hp⟩ := h η hη σ ⟨hσ.1,hσ.2.trans (min_le_left _ _)⟩ k
  refine ⟨ht,?_,hp⟩
  intro j
  have hc : ContinuousOn (poleTaylorDensity F η r j) U := by
    intro q hq
    let Q := fun u : Fin n→ℝ => fun i => (u i:ℂ)
    have hs : 0<(∑ i,q i^2) ∧ (∑ i,q i^2)<σ := hq
    obtain ⟨_,_,ht₀,hD,_,hhi,_⟩ := hp q hq
    have hKt : (∑ i,q i^2)*K<e := (lt_div_iff₀ hK).mp (hq.2.trans_le (hσ.2.trans ((min_le_right _ _).trans (min_le_left _ _))))
    have htemp : ‖T q‖<e := hhi.trans_lt ((div_le_self (mul_nonneg hK.le hs.1.le) hN).trans_lt (by linarith only [hKt,mul_comm K (∑ i,q i^2)]))
    have hsmall (i : Fin n) : |q i|<e := by
      have hv := Finset.single_le_sum (f:=fun i=>q i^2) (fun i _=>sq_nonneg (q i)) (Finset.mem_univ i)
      have hh : (∑ i,q i^2)<e^2 := hq.2.trans_le (hσ.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
      exact (sq_lt_sq₀ (abs_nonneg _) he.le).mp (by rw [sq_abs];exact hv.trans_lt hh)
    obtain ⟨hl,hg,hw⟩ := hbox η hη n q (T q) htemp hsmall
    have htq : ContinuousAt T q := ht.continuousAt ((smallConfigurations_open _ _).mem_nhds hq)
    exact (raw_oriented_density_continuousAt (t:=T) (q:=Q) (j:=j) (phase F) (fun z=>F.chart z η)
      (fun z=>chosenLog F.logSheet (F.chart z η)) htq hl (fun i=>Complex.continuous_ofReal.continuousAt.comp (continuous_apply i).continuousAt) hg hw hD ht₀).continuousWithinAt
  exact ⟨hc,torus_pole_measurable F η r σ j hc⟩

theorem uniform_pointwise_extraction {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) :
    ∃ σ₀>0,∃ r>0,∃ K>0,∀ σ∈Ioc (0:ℝ) σ₀, ∃ a>0,∃ A>0,∃ κ>0,∃ C>0,∀ η∈V,selectedPoleOn F η r σ K ∧ ∀ d : ℕ,Odd (d+1) → ∀ j : ℕ,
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
  obtain ⟨S₁,hS₁,a₁,ha₁,r,hr,K,hK,A₁,hA₁,k₁,hk₁,C₁,hC₁,hP⟩ := uniform_borel_pole_kernel hF hV hsub
  obtain ⟨S₂,hS₂,a₂,ha₂,A₂,hA₂,k₂,hk₂,C₂,hC₂,hN⟩ := uniform_nonresonant_kernel hF hV hsub
  let S := min S₁ S₂
  refine ⟨S,lt_min hS₁ hS₂,r,hr,K,hK,?_⟩
  intro σ hσ
  obtain ⟨a₃,ha₃,A₃,hA₃,k₃,hk₃,C₃,hC₃,hFar⟩ := physical_far_kernel hF hV hsub hσ.1
  let a := min a₁ (min a₂ a₃)
  let A := max A₁ (max A₂ A₃)
  let κ := min k₁ (min k₂ k₃)
  let C := max C₁ (max C₂ C₃)
  have ha : 0<a := lt_min ha₁ (lt_min ha₂ ha₃)
  have hA : 0<A := hA₁.trans_le (le_max_left _ _)
  have hk : 0<κ := lt_min hk₁ (lt_min hk₂ hk₃)
  have hC : 0<C := hC₁.trans_le (le_max_left _ _)
  refine ⟨a,ha,A,hA,κ,hk,C,hC,?_⟩
  intro η hη
  constructor
  · intro n ho hd
    obtain ⟨k,he⟩ := index_of_multiple ho hd
    obtain ⟨_,hcont,hpoint⟩ := hP η hη σ ⟨hσ.1,hσ.2.trans (min_le_left _ _)⟩ k
    rw [←he] at hcont hpoint
    refine ⟨fun j=>(hcont j).1,?_⟩
    intro q hq
    obtain ⟨_,hr,_,_,hl,hu,huniq,_⟩ := hpoint q hq
    exact ⟨hr,hl,hu,huniq⟩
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
    exact (bound_full_disk_jet (Nat.succ_pos d) ha₃ (G:=chartGamma F η (Q x)) (H:=chartWeight F η (Q x)) (hFar η hη n (Nat.succ_pos d) _ (hq x) hs) j).trans hm₃
  by_cases hd : F.denominator∣n
  · obtain ⟨k,he⟩ := index_of_multiple ho hd
    obtain ⟨hT,hcont,hPT⟩ := hP η hη σ ⟨hσ.1,hσ.2.trans (min_le_left _ _)⟩ k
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
        (hN η hη n (Nat.succ_pos d) hd _ (hq x) (hx.2.trans_le (hσ.2.trans (min_le_right _ _)))) j).trans hm₂
    · exact hfar x hx

theorem uniform_integrated_pole {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) :
    ∃ σ₀>0,∃ r>0,∃ K>0,∀ σ∈Ioc (0:ℝ) σ₀,∃ a>0,∃ A>0,∃ κ>0,∃ C>0,
      ∀ η∈V,selectedPoleOn F η r σ K ∧ ∀ d : ℕ,Odd (d+1) → ∀ j : ℕ,
      IntegrableOn (fun x : Fin d→ℝ=>angularPolePart F η r σ j (physicalShortDisplacements x)) (fundamentalCube d) ∧
        ‖scalarJet (oddTorusTerm F η d) j-truePoleCoefficient F η r σ j d‖≤pointRemainderBound a A κ C (d+1) j := by
  obtain ⟨S,hS,r,hr,K,hK,h⟩ := uniform_pointwise_extraction hF hV hsub
  refine ⟨S,hS,r,hr,K,hK,?_⟩
  intro σ hσ
  obtain ⟨a,ha,A,hA,κ,hκ,C,hC,H⟩ := h σ hσ
  let U := 2*Real.pi
  have hV : 1≤U := by dsimp only [U];linarith only [Real.pi_gt_three]
  refine ⟨a,ha,A*U,mul_pos hA (zero_lt_one.trans_le hV),κ,hκ,C,hC,?_⟩
  intro η hη
  obtain ⟨hsel,h⟩ := H η hη
  refine ⟨hsel,?_⟩
  intro d ho j
  let n := d+1
  let μ := volume.restrict (fundamentalCube d)
  let : IsFiniteMeasure μ := fundamentalCube_finite d
  let p := fun x : Fin d→ℝ=>angularPolePart F η r σ j (physicalShortDisplacements x)
  let b := fun x : Fin d→ℝ=>scalarJet (fun t=>oddTorusDensity F η t x) j
  let E := pointRemainderBound a A κ C n j
  have hE : 0≤E := by dsimp only [E,pointRemainderBound];positivity
  obtain ⟨hb,he⟩ := physical_particle_angular_coefficients hF (hsub hη) d ho j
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
  calc _≤E*U^d := hh
       _≤E*U^n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hV (Nat.le_succ d)) hE
       _=_ := by dsimp only [E,pointRemainderBound,n];rw [mul_pow];ring

theorem uniform_full_pole_expansion {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) :
    ∃ σ₀>0,∃ r>0,∃ K>0,∀ σ∈Ioc (0:ℝ) σ₀,∃ a>0,∃ A>0,∃ κ>0,∃ C>0,∃ D>0,∀ η∈V,selectedPoleOn F η r σ K ∧ ∀ j : ℕ,
      let p := fun m : ℕ=>truePoleCoefficient F η r σ j (2*m)
      let R := trueAnalyticRemainder F η r σ j
      (∀ m : ℕ,IntegrableOn (fun x : Fin (2*m)→ℝ=>angularPolePart F η r σ j (physicalShortDisplacements x))
        (fundamentalCube (2*m)) ∧ (¬F.denominator∣2*m+1 → p m=0)) ∧
      Summable (fun m=>‖p m‖) ∧ Summable (fun m=>‖normalizedParticleJet F η m j 0-p m‖) ∧
      boundaryJet F η j=(∑' m,p m)+R ∧
      ‖R‖≤∑' n : ℕ,pointRemainderBound a A κ C n j ∧
      (∑' n : ℕ,pointRemainderBound a A κ C n j)≤Real.exp (((j:ℝ)/2)*Real.log (j+2)+D*(j:ℝ)+D) := by
  obtain ⟨S,hS,r,hr,K,hK,hp⟩ := uniform_integrated_pole hF hV hsub
  obtain ⟨e,he,hbe⟩ := physical_boundary_jet_series hF hV hsub
  refine ⟨S,hS,r,hr,K,hK,?_⟩
  intro σ hσ
  obtain ⟨a,ha,A,hA,κ,hκ,C,hC,HH⟩ := hp σ hσ
  obtain ⟨D,hD,hGauss⟩ := summable_gaussian_half_growth hA (inv_pos.mpr ha) hκ hC
  refine ⟨a,ha,A,hA,κ,hκ,C,hC,D,hD,?_⟩
  intro η hη
  obtain ⟨hsel,hI⟩ := HH η hη
  refine ⟨hsel,?_⟩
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
  obtain ⟨hs,_,_,heq⟩ := hbe η hη j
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
