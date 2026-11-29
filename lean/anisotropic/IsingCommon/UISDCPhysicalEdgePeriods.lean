import IsingCommon.UISDCPhysicalCutoffPeriod
import IsingCommon.UISDCManuscriptTransferCollar
import IsingCommon.UISDCBoundaryTargets

/-! Constrained physical periods on a regular noncollinear face.
The energy germ, independent angular measure and compatible branches are fixed throughout. -/

/- UISDCPositiveComplement -/

/-! The genuine complementary integral through the positive endpoint.
For each independent real angle the only representative of the endpoint
in the closed fundamental cube is zero. Compactness is taken after
removing an inner ball on which the chosen cutoff is identically one. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Complex MeasureTheory Metric Negative
open BoundaryJets.Appendix IsingBulk.AnisoF002.NegativeHT
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped BigOperators Topology

theorem positive_graph_gap_off_origin {m : ℕ} {b : ℝ} (hb : b∈Ioo (-1:ℝ) 1)
    {B : ℂ} (hB : 0<B.im) {x : Fin m→ℝ} (hx : x∈ISO.angularCube m) (h₀ : x≠0) :
    1-(∏ i,rho false b B (realSection m x i))≠0 := by
  intro he
  have hm : 0<endpoint false*B.im := by simpa [endpoint] using hB
  obtain ⟨hall,_⟩ := boundary_pole_forces_resonance false hb hm (Angular.constrainedAngles 0 x)
    (sub_eq_zero.mp he).symm
  apply h₀
  funext i
  obtain ⟨hl,hr⟩ := hx i (mem_univ i)
  have hc : Real.cos (x i)=1 := by simpa [Angular.constrainedAngles,endpoint] using hall i.castSucc
  exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).mp hc

def regularPositivePart (m : ℕ) (s : ℤ) (B : ℂ→ℂ) (chi : constrainedPlane m→ℂ) (z : ℂ) : ℂ :=
  (((m+1).factorial:ℂ)*(2*(Real.pi:ℂ))^m)⁻¹*
    ∫ x in ISO.angularCube m,(1-chi (independentChart m x))*finiteKernel (m+1) false s B (z,realSection m x)

theorem positive_regular_complement {m : ℕ} {b : ℝ} (hb : b∈Ioo (-1:ℝ) 1) {B : ℂ→ℂ}
    (hB : AnalyticAt ℂ B (b:ℂ)) (hm : 0<(B b).im) (s : ℤ) (chi : constrainedPlane m→ℂ)
    (hchi : Measurable chi) {M : ℝ} (hh : ∀ p,‖chi p‖≤M)
    (hone : ∀ᶠ v in 𝓝 0,chi v=1) :
    AnalyticAt ℂ (regularPositivePart m s B chi) (b:ℂ) := by
  let J := independentChart m
  let W := fun x : Fin m→ℝ=>1-chi (J x)
  have hM : 0≤M := (norm_nonneg _).trans (hh 0)
  have hw : Measurable W := measurable_const.sub (hchi.comp J.toContinuousLinearEquiv.continuous.measurable)
  have hJ : Continuous (fun x=>J x) := J.toContinuousLinearEquiv.continuous
  have hj : Tendsto J (𝓝 0) (𝓝 0) := by simpa only [map_zero] using hJ.continuousAt.tendsto (x:=0)
  obtain ⟨t,ht,hU⟩ := Metric.mem_nhds_iff.mp (hj.eventually hone)
  let T := ISO.angularCube m \ ball (0:Fin m→ℝ) t
  have hT : IsCompact T := (ISO.cube_compact m).diff isOpen_ball
  have hreg (x) (hx : x∈T) :
      AnalyticAt ℂ (finiteKernel (m+1) false s B) ((b:ℂ),realSection m x) := by
    apply finite_kernel_analytic_of_gap m false s hb hB (by simpa [endpoint] using hm)
    exact positive_graph_gap_off_origin hb hm hx.1 (fun e=>hx.2 (e ▸ mem_ball_self ht))
  have H := weighted_compact_integral_analyticAt hT W hw (1+M) (by positivity)
    (fun x _=> (norm_sub_le _ _).trans (by simpa [W] using add_le_add_left (hh (J x)) 1))
    (real_section_continuous m) (finiteKernel (m+1) false s B) hreg
  have hEq (z : ℂ) : (∫ x in ISO.angularCube m,W x*finiteKernel (m+1) false s B (z,realSection m x))=
      ∫ x in T,W x*finiteKernel (m+1) false s B (z,realSection m x) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (ISO.cube_compact m).measurableSet (fun _ h=>h.1)
    rintro x ⟨hx,hn⟩
    have hy : x∈ball 0 t := by by_contra hh;exact hn ⟨hx,hh⟩
    have hc : chi (J x)=1 := hU hy
    simp [W,hc]
  unfold regularPositivePart
  exact analyticAt_const.mul (H.congr (Eventually.of_forall (fun z=>(hEq z).symm)))

theorem regular_scaled_jet_vanish {g : ℂ→ℂ} {b : ℂ} (hg : AnalyticAt ℂ g b) (k : ℕ)
    {v : ℝ} (hv : 0<v) :
    Tendsto (fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)*iteratedDeriv k g (b+(e:ℂ)*I))
      (𝓝[>] 0) (𝓝 0) := by
  have hc : Tendsto (fun e : ℝ=>b+(e:ℂ)*I) (𝓝[>] 0) (𝓝 b) := by
    simpa using ((show ContinuousAt (fun e : ℝ=>b+(e:ℂ)*I) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds)
  have hl : Tendsto (fun e : ℝ=>(e^v:ℝ)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hv
  have hs := (continuous_ofReal.continuousAt.tendsto.comp hl).mul_const (I^(v:ℂ))
  have hgk : ContinuousAt (iteratedDeriv k g) b := by
    simpa only [iteratedDeriv_eq_iterate] using (hg.iterated_deriv k).continuousAt
  have he := hs.mul (hgk.tendsto.comp hc)
  simp only [Complex.ofReal_zero,zero_mul] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with e her
  rw [radial_cpow_factor her]
  rfl

end
end LinIsing.UISDC.Noncollinear

/- UISDCPositiveFullPeriod -/

/-! Splitting the actual complete coefficient into the compact cutoff and
the complementary integral, in the original independent angular coordinates. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Complex MeasureTheory Metric Negative
open BoundaryJets.Appendix IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators

theorem finite_kernel_upper {m : ℕ} (s : ℤ) {B : ℂ→ℂ} {z : ℂ}
    (hy : 0<z.im) (hB : AnalyticAt ℂ B z) (hb : 0<(B z).im) (x : Fin m→ℝ) :
    AnalyticAt ℂ (finiteKernel (m+1) false s B) (z,realSection m x) := by
  let q := Angular.constrainedAngles 0 x
  let v := (z,realSection m x)
  have hm : 0<endpoint false*(B z).im := by simpa [endpoint] using hb
  have ha (q : ℝ) := physical_upper_root (upper_real_W (neg:=false) hy hm q)
  have hu₀ (i : Fin (m+1)) : ‖rho false z (B z) (q i)‖<1 := (ha (q i)).2.1
  have hd (i j : Fin (m+1)) : 1-rho false z (B z) (q i)*rho false z (B z) (q j)≠0 := by
    intro e
    have h : ‖rho false z (B z) (q i)*rho false z (B z) (q j)‖<1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hu₀ j).le (norm_nonneg _)).trans_lt (by simpa using hu₀ i)
    rw [←sub_eq_zero.mp e,norm_one] at h
    exact lt_irrefl _ h
  have ht : AnalyticAt ℂ (fun w : ℂ×(Fin (m+1)→ℂ)=>w.1) v := analyticAt_fst
  have hB' := hB.comp ht
  have hl : AnalyticAt ℂ (fun w : ℂ×(Fin (m+1)→ℂ)=>chosenLog s (B w.1)) v :=
    (hB'.clog (Or.inr hb.ne')).add analyticAt_const
  have hq (i : Fin (m+1)) : AnalyticAt ℂ (fun w : ℂ×(Fin (m+1)→ℂ)=>w.2 i) v :=
    ((ContinuousLinearMap.proj i : (Fin (m+1)→ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (Fin (m+1)→ℂ))).analyticAt _
  have hu (i : Fin (m+1)) : AnalyticAt ℂ (fun w : ℂ×(Fin (m+1)→ℂ)=>rho false w.1 (B w.1) (w.2 i)) v :=
    (upperRoot_analytic_of_germ (ha (q i)).2.2.2).comp_of_eq
      (ht.add (hB'.mul (analyticAt_const.sub (Complex.analyticAt_cos.comp (hq i))))) rfl
  have hZ := Finset.analyticAt_fun_prod Finset.univ (fun i _=>hu i)
  have hz : 1-∏ i,rho false z (B z) (q i)≠0 := by
    have hnorm := norm_physical_Z_lt_one hy hm q
    have hem (i:Fin (m+1)) : exp (-gamma false z (B z) (q i))=rho false z (B z) (q i) := exp_neg_arcoshLift _
    simp only [physicalZ,hem] at hnorm
    intro e
    rw [←sub_eq_zero.mp e,norm_one] at hnorm
    exact lt_irrefl _ hnorm
  exact ((((analyticAt_const.add hZ).div (analyticAt_const.sub hZ) hz).mul
    (retained_analytic (m+1) 0 hq)).mul (filled_analytic (m+1) 0 false ht hB' hl hq
      (fun i=>(ha (q i)).2.2.2) hd))

theorem physical_kernel_normalization {m : ℕ} (s : ℤ) (B : ℂ→ℂ) {z : ℂ}
    (hz : 0<z.im) (hB : 0<(B z).im) (x : Fin m→ℝ) :
    particleNormalization (m+1) (chosenLog s (B z))*Angular.coefficientIntegrand m false
        (fun t=>W false z (B z) t) x =
    (((m+1).factorial:ℂ)*(2*(Real.pi:ℂ))^m)⁻¹*finiteKernel (m+1) false s B (z,realSection m x) := by
  let q := Angular.constrainedAngles 0 x
  have hm : 0<endpoint false*(B z).im := by simpa [endpoint] using hB
  have hu (i : Fin (m+1)) : ‖rho false z (B z) (q i)‖<1 :=
    (physical_upper_root (upper_real_W hz hm (q i))).2.1
  have hd (i j : Fin (m+1)) : 1-rho false z (B z) (q i)*rho false z (B z) (q j)≠0 := by
    intro e
    have h : ‖rho false z (B z) (q i)*rho false z (B z) (q j)‖<1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hu j).le (norm_nonneg _)).trans_lt (by simpa using hu i)
    rw [←sub_eq_zero.mp e,norm_one] at h
    exact lt_irrefl _ h
  have hn := original_particle_density m false z (B z) (chosenLog s (B z)) hz hm x
  have hf := numerator_factorization (m+1) 0 false z (B z) (chosenLog s (B z))
    (exp_chosenLog s (fun e=>hB.ne' (congrArg Complex.im e))) (realSection m x) hd
  dsimp only at hn
  have he (i : Fin (m+1)) : exp (-gamma false z (B z) (Angular.constrainedAngles 0 x i))=rho false z (B z) (realSection m x i) := exp_neg_arcoshLift _
  simp_rw [he] at hn
  unfold particleNormalization finiteKernel
  rw [Nat.add_sub_cancel,div_eq_inv_mul,mul_assoc,hn]
  dsimp only
  change _*((1+_)/(1-_)*numerator false z (B z) (chosenLog s (B z)) (realSection m x))=_
  rw [hf]
  ring

theorem actual_positive_cutoff_split {m : ℕ} (s : ℤ) (φ : ℝ) (B : ℂ→ℂ)
    (χ : constrainedPlane m→ℂ) (hχ : Measurable χ) {M : ℝ} (hbnd : ∀ p,‖χ p‖≤M)
    {u : ℂ} (hu : 0<u.im) (hBa : AnalyticAt ℂ B ((Real.cos φ:ℂ)+u))
    (hb : 0<(B ((Real.cos φ:ℂ)+u)).im) :
    let z:=(Real.cos φ:ℂ)+u
    positiveCutoffCoefficient m φ B (fun z=>chosenLog s (B z)) χ u =
      extendedHead m false s B z-regularPositivePart m s B χ z := by
  let z:=(Real.cos φ:ℂ)+u
  let W := fun x : Fin m→ℝ=>χ (independentChart m x)
  let G := fun x : Fin m→ℝ=>finiteKernel (m+1) false s B (z,realSection m x)
  let c := (((m+1).factorial:ℂ)*(2*(Real.pi:ℂ))^m)⁻¹
  have hz : 0<z.im := by simpa [z,Complex.add_im] using hu
  have hw : Measurable W := hχ.comp (independentChart m).toContinuousLinearEquiv.continuous.measurable
  have hg : ContinuousOn G (ISO.angularCube m) := by
    intro x _
    have hc : ContinuousAt (fun y : Fin m→ℝ=>(z,realSection m y)) x :=
      continuousAt_const.prodMk (real_section_continuous m).continuousAt
    have ht : ContinuousAt (fun y : Fin m→ℝ=>finiteKernel (m+1) false s B (z,realSection m y)) x :=
      ContinuousAt.comp (g:=finiteKernel (m+1) false s B) (f:=fun y : Fin m→ℝ=>(z,realSection m y)) (finite_kernel_upper s hz hBa hb x).continuousAt hc
    exact ht.continuousWithinAt
  have hI : IntegrableOn G (ISO.angularCube m) volume := hg.integrableOn_compact (ISO.cube_compact m)
  have hR : IntegrableOn (fun x=>(1-W x)*G x) (ISO.angularCube m) :=
    hI.bdd_mul (c:=1+M) (measurable_const.sub hw).aestronglyMeasurable (Filter.Eventually.of_forall fun x=>
      (norm_sub_le _ _).trans (by rw [norm_one];exact add_le_add_right (hbnd (independentChart m x)) 1))
  unfold positiveCutoffCoefficient regularPositivePart extendedHead
  dsimp only
  rw [setIntegral_congr_set (angular_cube_ae m)]
  calc
    _ = ∫ x in ISO.angularCube m,c*(W x*G x) := by
      apply setIntegral_congr_fun (ISO.cube_compact m).measurableSet
      intro x _
      change W x*(particleNormalization (m+1) (chosenLog s (B z))*
        Angular.coefficientIntegrand m false (fun t=>Noncollinear.W false z (B z) t) x)=c*(W x*G x)
      rw [physical_kernel_normalization s B hz hb x]
      dsimp only [c,G]
      ring
    _ = c*∫ x in ISO.angularCube m,(G x-(1-W x)*G x) := by
      rw [integral_const_mul]
      congr 1
      apply setIntegral_congr_fun (ISO.cube_compact m).measurableSet
      intro x _
      ring
    _ = _ := by rw [integral_sub hI hR,mul_sub]

theorem positive_leading_is_target {d : ℕ} (F : Collar.Family d)
    (hpos : F.negativeEndpoint=false) (η : Fin d→ℂ) (n : ℕ) (φ : ℝ) :
    positiveLeading n (Real.sin φ) (F.chart (Real.cos φ) η)
      (chosenLog F.logSheet (F.chart (Real.cos φ) η))=Targets.leadingPeriod F η n φ := by
  have he : (2:ℝ)^(2-alpha n)=2*(2:ℝ)^(1-alpha n) := by
    rw [show 2-alpha n=1+(1-alpha n) by ring,Real.rpow_add (by norm_num),Real.rpow_one]
  unfold positiveLeading Targets.leadingPeriod Negative.modelScale
  simp only [hpos,Bool.false_eq_true,ite_false,he]
  push_cast
  ring

theorem positive_unrestricted_particle_limit {m : ℕ} (hm : 0<m) {φ : ℝ}
    (h₀ : 0<φ) (hπ : φ<Real.pi) (hp : exp (((m+1:ℕ):ℂ)*(φ:ℂ)*I)=1)
    (s : ℤ) {B : ℂ→ℂ} (hB : AnalyticAt ℂ B (Real.cos φ:ℂ)) (hmarg : 0<(B (Real.cos φ)).im) :
    let b:=(Real.cos φ:ℂ)
    let k:=⌊alpha (m+1)⌋₊
    let v:=(k:ℝ)+1-alpha (m+1)
    let f:=fun z : ℂ=>Angular.noncollinearCoefficient (m+1) z (B z) (chosenLog s (B z)) false
    Tendsto (fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)*iteratedDeriv k f (b+(e:ℂ)*I))
      (𝓝[>] 0) (𝓝 (positiveLeading (m+1) (Real.sin φ) (B b) (chosenLog s (B b)))) := by
  let b:ℂ:=Real.cos φ
  let k:=⌊alpha (m+1)⌋₊
  let v:ℝ:=(k:ℝ)+1-alpha (m+1)
  let L:=fun z : ℂ=>chosenLog s (B z)
  let f:=fun z : ℂ=>Angular.noncollinearCoefficient (m+1) z (B z) (L z) false
  have hL : AnalyticAt ℂ L b := (hB.clog (Or.inr hmarg.ne')).add analyticAt_const
  obtain ⟨r,hr,_,H⟩:=physical_positive_cutoff_limit hm h₀ hπ hp hB hL hmarg
    (exp_chosenLog s (fun e=>hmarg.ne' (congrArg Complex.im e)))
  let χ:constrainedPlane m→ℂ:=(closedBall 0 r).indicator (fun _=>1)
  have hχ : Measurable χ := measurable_const.indicator measurableSet_closedBall
  have hbnd (x) : ‖χ x‖≤1 := by by_cases hx : x∈closedBall 0 r <;> simp [χ,hx]
  have hone : ∀ᶠ x in 𝓝 0,χ x=1 := Filter.eventually_of_mem (closedBall_mem_nhds _ hr) fun x hx=>Set.indicator_of_mem hx _
  have hsupp (x) (hx : x∉closedBall 0 r) : χ x=0 := Set.indicator_of_notMem hx _
  let R:=regularPositivePart m s B χ
  let G:=extendedHead m false s B
  have hb : Real.cos φ∈Ioo (-1:ℝ) 1 :=
    ⟨by simpa only [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi h₀.le le_rfl hπ,
      by simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi (le_rfl : (0:ℝ)≤0) hπ.le h₀⟩
  have hR : AnalyticAt ℂ R b := positive_regular_complement hb hB hmarg s χ hχ hbnd hone
  have hTop:=H χ hχ ⟨1,hbnd⟩ hone hsupp
  have hv : 0<v:=sub_pos.mpr (Nat.lt_floor_add_one (alpha (m+1)))
  have hsum:=hTop.add (regular_scaled_jet_vanish hR k hv)
  simp only [add_zero] at hsum
  apply hsum.congr'
  have ht : Tendsto (fun e : ℝ=>b+(e:ℂ)*I) (𝓝[>] 0) (𝓝 b) := by
    simpa using ((show ContinuousAt (fun e : ℝ=>b+(e:ℂ)*I) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds)
  have hs : ∀ᶠ z in 𝓝 b,0<(B z).im :=
    (continuous_im.continuousAt.comp hB.continuousAt).eventually (Ioi_mem_nhds hmarg)
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),ht.eventually hB.eventually_analyticAt,
    ht.eventually hs,ht.eventually hR.eventually_analyticAt] with e he hBe hbz hRe
  set u:ℂ:=(e:ℂ)*I
  have hu : 0<u.im := by simpa [u] using he
  have hy : 0<(b+u).im := by simpa [b,Complex.add_im] using hu
  have hG : AnalyticAt ℂ G (b+u) :=
    analyticAt_const.mul (compact_integral_analyticAt (ISO.cube_compact m) (real_section_continuous m)
      (finiteKernel (m+1) false s B) (fun x _=>finite_kernel_upper s hy hBe hbz x))
  have hnear : ∀ᶠ w in 𝓝 (b+u),0<(B w).im :=
    (continuous_im.continuousAt.comp hBe.continuousAt).eventually (Ioi_mem_nhds hbz)
  have hshift : ContinuousAt (fun q : ℂ=>b+q) u := by fun_prop
  have hCut : positiveCutoffCoefficient m φ B L χ=ᶠ[𝓝 u] fun q=>G (b+q)-R (b+q) := by
    filter_upwards [continuous_im.continuousAt.eventually (Ioi_mem_nhds hu),
      hshift.tendsto.eventually hBe.eventually_analyticAt,hshift.tendsto.eventually hnear] with q hq ha hi
    exact actual_positive_cutoff_split s φ B χ hχ hbnd hq ha hi
  have hPhys : G=ᶠ[𝓝 (b+u)] f := by
    filter_upwards [continuous_im.continuousAt.eventually (Ioi_mem_nhds hy),hnear] with w hw hi
    exact extended_head_physical m false s B hw (by simpa [endpoint] using hi)
  have hdk:iteratedDeriv k (positiveCutoffCoefficient m φ B L χ) u=
      iteratedDeriv k G (b+u)-iteratedDeriv k R (b+u) := by
    rw [(hCut.iteratedDeriv k).eq_of_nhds]
    have g : ContDiffAt ℂ k (fun q=>G (b+q)) u := (hG.comp (analyticAt_const.add analyticAt_id)).contDiffAt
    have h : ContDiffAt ℂ k (fun q=>R (b+q)) u := (hRe.comp (analyticAt_const.add analyticAt_id)).contDiffAt
    rw [iteratedDeriv_fun_sub g h]
    simp only [iteratedDeriv_comp_const_add]
  rw [←(hPhys.iteratedDeriv k).eq_of_nhds,hdk]
  ring

end
end LinIsing.UISDC.Noncollinear

/- UISDCNegativeEvenPeriod -/

/-! On the upper physical side of a negative endpoint, the simultaneous
half-turn preserves the zero-total-momentum torus in even order. All
one-body and pair factors, the winding factor and the complex prefactor
are compared in the original normalized angular integral. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Complex MeasureTheory Negative BoundaryJets.Tails
open scoped Topology BigOperators

theorem even_log_exchange {n : ℕ} (hn : Even n) {B l l' : ℂ}
    (hl : exp l=B) (hl' : exp l'= -B) :
    exp ((n:ℂ)^2*l/2)=exp ((n:ℂ)^2*l'/2) := by
  obtain ⟨k,rfl⟩:=hn
  let j:=2*k^2
  have he : (((k+k:ℕ):ℂ)^2)/2=(j:ℂ) := by dsimp [j];push_cast;ring
  change exp (((k+k:ℕ):ℂ)^2*l/2)=exp (((k+k:ℕ):ℂ)^2*l'/2)
  rw [show ((k+k:ℕ):ℂ)^2*l/2=(((k+k:ℕ):ℂ)^2/2)*l by ring,
      show ((k+k:ℕ):ℂ)^2*l'/2=(((k+k:ℕ):ℂ)^2/2)*l' by ring,he,
      Complex.exp_nat_mul,Complex.exp_nat_mul,hl,hl']
  have heven:Even j := ⟨k^2,by simp [j,two_mul]⟩
  exact (Even.neg_pow heven _).symm

theorem centered_even_pi {N : ℕ} (hN : Even N) :
    Transfer.sourceTheta N 0 (baseAngle true)=0 := by
  obtain ⟨k,rfl⟩:=hN
  have hπ : 2*Real.pi≠0 := by positivity
  have hdiv : (0-((k+k:ℕ):ℝ)*Real.pi)/(2*Real.pi)=((-(k:ℤ):ℤ):ℝ) := by
    push_cast;field_simp [hπ];ring
  simp only [Transfer.sourceTheta,Winding.centeredAngle,baseAngle,ite_true,hdiv,round_intCast]
  push_cast
  ring

theorem source_even_shift {m : ℕ} (hN : Even (m+1)) (x : Fin m→ℝ) (i : Fin (m+1)) :
    sourceAngles true m x i=Real.pi+sourceAngles false m x i := by
  change Real.pi+transferConstrainedAngles m (Transfer.sourceTheta (m+1) 0 (baseAngle true)) x i=_
  rw [centered_even_pi hN]
  simp [sourceAngles,Transfer.inputAngles,baseAngle,Transfer.sourceTheta,Winding.centeredAngle]

theorem gamma_half_turn (h B : ℂ) (x : ℝ) :
    gamma true h B ((Real.pi+x:ℝ):ℂ)=gamma false h (-B) (x:ℂ) := by
  unfold gamma W
  push_cast
  simp only [endpoint,ite_true,ite_false,Bool.false_eq_true,ofReal_neg,ofReal_one,
    Complex.cos_add,Complex.cos_pi,Complex.sin_pi,zero_mul,sub_zero,neg_one_mul]
  congr 1
  ring

theorem numerator_even_half_turn {N : ℕ} (hN : Even N) (z B l l' : ℂ)
    (hl : exp l=B) (hl' : exp l'= -B) (q : Fin N→ℝ) :
    numerator true z B l (fun i=>((Real.pi+q i:ℝ):ℂ))=
      numerator false z (-B) l' (fun i=>(q i:ℂ)) := by
  unfold numerator
  rw [even_log_exchange hN hl hl']
  have hg (i : Fin N) : gamma true z B ((Real.pi:ℂ)+(q i:ℂ))=gamma false z (-B) (q i:ℂ) := by
    simpa only [ofReal_add] using gamma_half_turn z B (q i)
  simp only [ofReal_add,hg,add_sub_add_left_eq_sub]

theorem physical_even_power {m : ℕ} (hN : Even (m+1)) {z B : ℂ}
    (hy : 0<z.im) (hm : B.im<0) (s s' : ℤ) (L : ℕ) :
    physicalPower m true z B (chosenLog s B) L=
      physicalPower m false z (-B) (chosenLog s' (-B)) L := by
  have hb : B≠0 := fun e=>hm.ne (congrArg Complex.im e)
  have hneg : 0<endpoint true*B.im := by simpa [endpoint] using neg_pos.mpr hm
  have hpos : 0<endpoint false*(-B).im := by simpa [endpoint] using neg_pos.mpr hm
  have hl:=exp_chosenLog s hb
  have hl':=exp_chosenLog s' (neg_ne_zero.mpr hb)
  rw [displacement_power _ _ hy hneg hl,displacement_power _ _ hy hpos hl']
  congr 1
  apply setIntegral_congr_fun (fundamentalCube_measurable m)
  intro x _
  let q:=sourceAngles false m x
  have he : sourceAngles true m x=fun i=>Real.pi+q i := funext (source_even_shift hN x)
  dsimp only
  rw [he,numerator_even_half_turn hN z B _ _ hl hl' q]
  simp only [physicalZ,gamma_half_turn]
  rfl

theorem complete_negative_even {m : ℕ} (hN : Even (m+1)) {z B : ℂ}
    (hy : 0<z.im) (hm : B.im<0) (s s' : ℤ) :
    Angular.noncollinearCoefficient (m+1) z B (chosenLog s B) true=
      Angular.noncollinearCoefficient (m+1) z (-B) (chosenLog s' (-B)) false := by
  have hb : B≠0 := fun e=>hm.ne (congrArg Complex.im e)
  have hneg : 0<endpoint true*B.im := by simpa [endpoint] using neg_pos.mpr hm
  have hpos : 0<endpoint false*(-B).im := by simpa [endpoint] using neg_pos.mpr hm
  have hn:=power_sum_physical m hy hneg (exp_chosenLog s hb)
  have hp:=power_sum_physical m hy hpos (exp_chosenLog s' (neg_ne_zero.mpr hb))
  have hterms : (fun l : ℤ=>physicalPower m true z B (chosenLog s B) l.natAbs)=
      (fun l : ℤ=>physicalPower m false z (-B) (chosenLog s' (-B)) l.natAbs) :=
    funext fun l=>physical_even_power hN hy hm s s' l.natAbs
  rw [hterms] at hn
  exact hn.unique hp

theorem negative_even_particle_limit {m : ℕ} (hm : 0<m) (he : Even (m+1)) {φ : ℝ}
    (h₀ : 0<φ) (hπ : φ<Real.pi) (hp : exp (((m+1:ℕ):ℂ)*(φ:ℂ)*I)=1) (s : ℤ)
    {B : ℂ→ℂ} (hB : AnalyticAt ℂ B (Real.cos φ:ℂ)) (hmarg : (B (Real.cos φ)).im<0) :
    let b:=(Real.cos φ:ℂ)
    let k:=⌊alpha (m+1)⌋₊
    let v:=(k:ℝ)+1-alpha (m+1)
    let f:=fun z : ℂ=>Angular.noncollinearCoefficient (m+1) z (B z) (chosenLog s (B z)) true
    Tendsto (fun e : ℝ=>((e:ℂ)*I)^(v:ℂ)*iteratedDeriv k f (b+(e:ℂ)*I))
      (𝓝[>] 0) (𝓝 (positiveLeading (m+1) (Real.sin φ) (-(B b)) (chosenLog 0 (-(B b))))) := by
  let b:ℂ:=Real.cos φ
  let k:=⌊alpha (m+1)⌋₊
  have hneg : 0<(-(B b)).im := by rw [neg_im];exact neg_pos.mpr hmarg
  have hlim:=positive_unrestricted_particle_limit hm h₀ hπ hp 0 (B:=fun z=> -(B z)) hB.neg hneg
  apply hlim.congr'
  have ht : Tendsto (fun e : ℝ=>b+(e:ℂ)*I) (𝓝[>] 0) (𝓝 b) := by
    simpa using ((show ContinuousAt (fun e : ℝ=>b+(e:ℂ)*I) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds)
  have hs : ∀ᶠ z in 𝓝 b,(B z).im<0 :=
    (continuous_im.continuousAt.comp hB.continuousAt).eventually (Iio_mem_nhds hmarg)
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),ht.eventually hB.eventually_analyticAt,
    ht.eventually hs] with e hepos hBe hsign
  let z:=b+(e:ℂ)*I
  have hzp : 0<z.im := by simpa [z,b] using hepos
  have eq : (fun w=>Angular.noncollinearCoefficient (m+1) w (-(B w)) (chosenLog 0 (-(B w))) false)=ᶠ[𝓝 z]
      (fun w=>Angular.noncollinearCoefficient (m+1) w (B w) (chosenLog s (B w)) true) := by
    filter_upwards [continuous_im.continuousAt.eventually (Ioi_mem_nhds hzp),
      (continuous_im.continuousAt.comp hBe.continuousAt).eventually (Iio_mem_nhds hsign)] with w hw hbw
    exact (complete_negative_even he hw hbw s 0).symm
  rw [(eq.iteratedDeriv k).eq_of_nhds]

end
end LinIsing.UISDC.Noncollinear

