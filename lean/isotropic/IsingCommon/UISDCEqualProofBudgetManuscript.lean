import IsingCommon.UISDCEqualProofShellBounds
import IsingCommon.UISDCLocalCollarTargets
import Mathlib.Analysis.Complex.Liouville
import IsingCommon.UISDCEqualProofSigned
import IsingCommon.ISOSignedJets
import IsingCommon.UISDCLocalTransferTrace
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! UISDC 1558–1578. The contour functions at distinct real energies
are glued by their values on the upper portion of the intersection.
The common disk of the origin and the shrinking disks of the positive
shells carry the same factorial and particle Gaussian. -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Set Filter Complex Metric MeasureTheory Fourier
open _root_.BoundaryJets.Appendix
open IsingBulk.AnisoF002.Isotropic IsingBulk.AnisoF002.RegularTail
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators
set_option maxHeartbeats 1400000

theorem real_projection_distance (z : ℂ) (x : ℝ) : dist (z.re:ℂ) (x:ℂ)≤dist z (x:ℂ) := by
  rw [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,dist_eq_norm]
  simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm (z-(x:ℂ))

theorem real_disk_overlap {R x y : ℝ} {F G f : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (ball (x:ℂ) R)) (hG : AnalyticOnNhd ℂ G (ball (y:ℂ) R))
    (hFf : EqOn F f (ball (x:ℂ) R∩ISO.openUpper))
    (hGf : EqOn G f (ball (y:ℂ) R∩ISO.openUpper)) :
    EqOn F G (ball (x:ℂ) R∩ball (y:ℂ) R) := by
  let W := ball (x:ℂ) R∩ball (y:ℂ) R
  have hW : IsOpen W := isOpen_ball.inter isOpen_ball
  have hconv : Convex ℝ W := (convex_ball _ _).inter (convex_ball _ _)
  intro p hp
  have hr : (p.re:ℂ)∈W :=
    ⟨(real_projection_distance p x).trans_lt hp.1,(real_projection_distance p y).trans_lt hp.2⟩
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hr)
  let u := ISO.energyHeight p.re (δ/2)
  have hu : u∈W := hsub (by
    change dist (ISO.energyHeight p.re (δ/2)) (p.re:ℂ)<δ
    rw [←ISO.energyHeight_zero p.re,ISO.dist_energyHeight,sub_zero,abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  have hup : u∈ISO.openUpper := by change 0<u.im; rw [ISO.energyHeight_im]; exact half_pos hδ
  apply (hF.mono (inter_subset_left (t:=ball (y:ℂ) R))).eqOn_of_preconnected_of_eventuallyEq
    (hG.mono (inter_subset_right (s:=ball (x:ℂ) R))) hconv.isPreconnected hu _ hp
  filter_upwards [(hW.inter (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds
    (show u∈W∩ISO.openUpper from ⟨hu,hup⟩)] with w hw
  exact (hFf ⟨hw.1.1,hw.2⟩).trans (hGf ⟨hw.1.2,hw.2⟩).symm

def realDiskExtension (X : Set ℝ) (R : ℝ) (F : ℝ → ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ x∈X,z∈ball (x:ℂ) R then F h.choose z else 0

theorem real_disk_extension_locally {X : Set ℝ} {R : ℝ} {F : ℝ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : ∀ x∈X,AnalyticOnNhd ℂ (F x) (ball (x:ℂ) R) ∧ EqOn (F x) f (ball (x:ℂ) R∩ISO.openUpper))
    {x : ℝ} (hx : x∈X) :
    EqOn (realDiskExtension X R F) (F x) (ball (x:ℂ) R) ∧
    AnalyticOnNhd ℂ (realDiskExtension X R F) (ball (x:ℂ) R) ∧
    EqOn (realDiskExtension X R F) f (ball (x:ℂ) R∩ISO.openUpper) := by
  classical
  have he : EqOn (realDiskExtension X R F) (F x) (ball (x:ℂ) R) := by
    intro z hz
    let H : ∃ u∈X,z∈ball (u:ℂ) R := ⟨x,hx,hz⟩
    rw [realDiskExtension,dite_eq_left H]
    have hC := h H.choose H.choose_spec.1
    exact real_disk_overlap hC.1 (h x hx).1 hC.2 (h x hx).2 ⟨H.choose_spec.2,hz⟩
  refine ⟨he,?_,fun z hz => (he hz.1).trans ((h x hx).2 hz)⟩
  exact fun z hz => ((h x hx).1 z hz).congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (fun _ hu => (he hu).symm))

theorem shrinking_radius_power {H : ℝ} (hH : 0<H) {A : ℕ} (hA : 1≤A) (j : ℕ) :
    ((H/(1+(A:ℝ)))^j)⁻¹≤(2/H)^j*(A:ℝ)^j := by
  have hu : (1:ℝ)≤A := by exact_mod_cast hA
  rw [←inv_pow,inv_div,←mul_pow,div_mul_eq_mul_div]
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) hH.le) j

/-- The multiplier U can depend on A and the height. In the application
it is exactly exp(-alpha A y), fixed on the auxiliary Cauchy circle. -/
theorem shell_cauchy_preserving_height {H D : ℝ} (hH : 0<H) (hD : 0<D) (j : ℕ) :
    ∃ C>0,∀ n A : ℕ,1≤n → 1≤A → ∀ κ s U : ℝ,0≤U → ∀ z : ℂ,∀ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f (closedBall z (H/(1+(A:ℝ)))) →
      (∀ w∈closedBall z (H/(1+(A:ℝ))),‖f w‖≤
        D^n/(n.factorial:ℝ)*Real.exp (-κ*(n:ℝ)^2)*(A:ℝ)^(-s)*U) →
      ‖iteratedDeriv j f z‖≤C^n/(n.factorial:ℝ)*Real.exp (-κ*(n:ℝ)^2)*(A:ℝ)^((j:ℝ)-s)*U := by
  let Q := (j.factorial:ℝ)*(2/H)^j
  let C := D*max 1 Q
  refine ⟨C,mul_pos hD (zero_lt_one.trans_le (le_max_left _ _)),?_⟩
  intro n A hn hA κ s U hU z f hf hb
  have hAr : 0<(A:ℝ) := by exact_mod_cast (show 0<A by omega)
  have hr : 0<H/(1+(A:ℝ)) := by positivity
  have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
    (DifferentiableOn.diffContOnCl (by
      rw [closure_ball _ hr.ne']
      exact fun w hw => (hf w hw).differentiableAt.differentiableWithinAt))
    (fun w hw => hb w (sphere_subset_closedBall hw))
  have hq : D^n*Q≤C^n := by
    rw [show C^n=D^n*(max 1 Q)^n by rw [←mul_pow]]
    exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))) (pow_nonneg hD.le _)
  have hp : (A:ℝ)^(-s)*(A:ℝ)^j=(A:ℝ)^((j:ℝ)-s) := by
    rw [←Real.rpow_natCast,←Real.rpow_add hAr]
    congr 1
    ring
  have hQ := mul_le_mul_of_nonneg_left (shrinking_radius_power hH hA j)
    (show 0≤(j.factorial:ℝ)*(D^n/(n.factorial:ℝ)*Real.exp (-κ*(n:ℝ)^2)*(A:ℝ)^(-s)*U) by positivity)
  calc _ ≤ _ := hh
       _ ≤ _ := hQ
       _ = (D^n*Q)/(n.factorial:ℝ)*Real.exp (-κ*(n:ℝ)^2)*(A:ℝ)^((j:ℝ)-s)*U := by
             rw [←hp]
             dsimp [Q]
             ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
           (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq (by positivity)) (Real.exp_nonneg _))
           (Real.rpow_nonneg hAr.le _)) hU

def coherentSector (X : Set ℝ) (R v : ℝ) (neg : Bool) (n A : ℕ) : ℂ → ℂ :=
  realDiskExtension X R (fun x => graphSector neg n A x v)

theorem physical_sector_all_jets {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ Y>0,∃ κ>0,∃ α>0,∃ S : Bool → ℕ → ℕ → ℂ → ℂ,
      ∀ l : ℕ,0<l → ∀ j : ℕ,∃ C>0,∀ k A : ℕ,0<A → ∀ neg : Bool,
      AnalyticOnNhd ℂ (S neg (l+k) A) (Collar.strip a b Y) ∧
      (∀ z∈Collar.inside a b Y,S neg (l+k) A =ᶠ[𝓝 z] signedSector neg (l+k) A) ∧
      ∀ z∈Collar.strip a b Y,‖iteratedDeriv j (S neg (l+k) A) z‖≤
        C^(l+k)/((l+k).factorial:ℝ)*Real.exp (-κ*(((l+k:ℕ):ℝ))^2)*
          (A:ℝ)^((j:ℝ)-shellExponent (l+k) l)*Real.exp (-α*(A:ℝ)*z.im) := by
  obtain ⟨v,hv,R,hR,Y,hY,H,hH,κ,hκ,α,hα,henv⟩ := physical_sector_disk_envelope ha hb
  refine ⟨Y,hY,κ,hκ,α,hα,coherentSector (Icc a b) R v,?_⟩
  intro l hl j
  obtain ⟨D,hD,hsector⟩ := henv l hl
  obtain ⟨C,hC,hcauchy⟩ := shell_cauchy_preserving_height hH hD j
  refine ⟨C,hC,?_⟩
  intro k A hA neg
  let n := l+k
  let F := fun x => graphSector neg n A x v
  let S := coherentSector (Icc a b) R v neg n A
  have he (x : ℝ) (hx : x∈Icc a b) := real_disk_extension_locally
    (F:=F) (f:=signedSector neg n A) (R:=R)
    (fun x hx => ⟨(hsector k A hA neg x hx).1,(hsector k A hA neg x hx).2.1⟩) hx
  have hzrepr (z : ℂ) : ISO.energyHeight z.re z.im=z := Complex.re_add_im z
  have hball (z : ℂ) (hz : z∈Collar.strip a b Y) :
      closedBall z (H/(1+(A:ℝ)))⊆ball (z.re:ℂ) R := by
    intro w hw
    have h := (hsector k A hA neg z.re hz.1).2.2 z.im hz.2 (w-z) (mem_closedBall_iff_norm.mp hw)
    simpa only [hzrepr,add_sub_cancel] using h.1
  have hzB (z : ℂ) (hz : z∈Collar.strip a b Y) : z∈ball (z.re:ℂ) R :=
    hball z hz (mem_closedBall_self (by positivity))
  refine ⟨fun z hz => (he _ hz.1).2.1 z (hzB z hz),?_,?_⟩
  · intro z hz
    exact Filter.eventually_of_mem ((isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds
      (show z∈ball (z.re:ℂ) R∩ISO.openUpper from ⟨hzB z hz.1,hz.2⟩))
      (fun _ hw => (he _ hz.1.1).2.2 hw)
  · intro z hz
    apply hcauchy n A (by dsimp[n]; omega) hA κ (shellExponent n l)
      (Real.exp (-α*(A:ℝ)*z.im)) (Real.exp_nonneg _) z S ((he _ hz.1).2.1.mono (hball z hz))
    intro w hw
    change ‖realDiskExtension (Icc a b) R F w‖≤_
    rw [(he _ hz.1).1 (hball z hz hw)]
    have h := (hsector k A hA neg z.re hz.1).2.2 z.im hz.2 (w-z) (mem_closedBall_iff_norm.mp hw)
    simpa only [hzrepr,add_sub_cancel] using h.2

theorem one_particle_vandermonde (n : ℕ) (h : 1≤n) (r : Fin n → ℝ) :
    retainedVandermonde n 1 h r=1 := by
  have hp : indexPairs 1=∅ := Finset.card_eq_zero.mp (by rw [card_indexPairs]; decide)
  simp [retainedVandermonde,vandermondeSquared,hp]

/-- A=0 has no angular Fourier gain. Taking one retained label gives a
unit Vandermonde, so the N-dimensional cube volume cancels its exact
Haar normalization. This disk size precedes the choice of N. -/
theorem origin_disk_envelope {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ R>0,∃ κ>0,∃ C>0,∃ G : ℕ → ℂ → ℂ,∀ n : ℕ,0<n → ∀ x∈Icc a b,
      AnalyticOnNhd ℂ (G n) (ball (x:ℂ) R) ∧ EqOn (G n) (ISO.siteCoefficient n 0 0) (ball (x:ℂ) R∩ISO.openUpper) ∧
      ∀ w∈closedBall (x:ℂ) (R/2),‖G n w‖≤C^n/(n.factorial:ℝ)*Real.exp (-κ*(n:ℝ)^2) := by
  obtain ⟨e,he,α,hα,hD⟩ := actual_graph_density_bound ha hb
  obtain ⟨e',he',hG⟩ := common_graph_disk ha hb
  let v := min e e'/2
  have hv : 0<v := half_pos (lt_min he he')
  have hv' : v≤min e e' := (half_lt_self (lt_min he he')).le
  obtain ⟨Y,hY,H,hH,κ,hκ,hfill⟩ := hD v hv (hv'.trans (min_le_left _ _))
  obtain ⟨r,hr,hgeo⟩ := hG v hv (hv'.trans (min_le_right _ _))
  obtain ⟨C,hC,hbound⟩ := hfill 1 (by decide)
  let R := min H r
  have hR : 0<R := lt_min hH hr
  let F := fun n x => ISO.siteGraphCoefficient n 0 0 x 0 v
  let G := fun n => realDiskExtension (Icc a b) r (F n)
  refine ⟨R,hR,κ,hκ,C,hC,G,?_⟩
  intro n hn x hx
  obtain ⟨k,rfl⟩ : ∃ k,n=1+k := ⟨n-1,by omega⟩
  let N := 1+k
  have h0 (x : ℝ) : (0:ℝ)∈Icc (-Real.arccos (x/2)) 0 := ⟨neg_nonpos.mpr (Real.arccos_nonneg _),le_rfl⟩
  have hg := real_disk_extension_locally (X:=Icc a b) (F:=F N) (R:=r) (f:=ISO.siteCoefficient N 0 0)
    (fun x hx => ⟨(hgeo x hx N 0 0 0 (h0 x)).1,(hgeo x hx N 0 0 0 (h0 x)).2.2⟩) hx
  have hsub : ball (x:ℂ) R⊆ball (x:ℂ) r := ball_subset_ball (min_le_right _ _)
  refine ⟨hg.2.1.mono hsub,hg.2.2.mono (inter_subset_inter_left _ hsub),?_⟩
  intro w hw
  have hwr : w∈ball (x:ℂ) r := hsub (lt_of_le_of_lt hw (half_lt_self hR))
  have hη : ‖w-(x:ℂ)‖≤H/(1+(0:ℝ)) := by
    simpa only [add_zero,div_one] using (mem_closedBall_iff_norm.mp hw).trans ((half_lt_self hR).le.trans (min_le_left _ _))
  have hd (q : Fin N → ℝ) (hq : q∈ISO.angularCube N) :
      ‖ISO.graphJacobian x v q*graphDensity 0 0 w (ISO.graphAngles x 0 v q)‖≤C^N*Real.exp (-κ*(N:ℝ)^2) := by
    have h := hbound k 0 0 x hx 0 (h0 x) (by simp) 0 ⟨le_rfl,hY.le⟩ (w-(x:ℂ)) (by simpa only [Nat.cast_zero] using hη) q hq
    simpa only [ISO.energyHeight_zero,add_sub_cancel,Nat.cast_zero,mul_zero,zero_mul,
      neg_zero,Real.exp_zero,mul_one,realGraphGaussian,one_particle_vandermonde] using h
  have hi := norm_setIntegral_le_of_norm_le_const (μ:=volume) (ISO.cube_compact N).measure_lt_top hd
  rw [ISO.angle_cube_real_volume] at hi
  change ‖realDiskExtension (Icc a b) r (F N) w‖≤_
  rw [hg.1 hwr]
  change ‖((N.factorial:ℂ)*(2*(Real.pi:ℂ))^N)⁻¹*
    (∫q in ISO.angularCube N,ISO.graphJacobian x v q*graphDensity 0 0 w (ISO.graphAngles x 0 v q))‖≤_
  rw [norm_mul,norm_site_normalization]
  exact (mul_le_mul_of_nonneg_left hi (show 0≤siteNormalization N by unfold siteNormalization; positivity)).trans_eq
    (by dsimp only [siteNormalization,N];field_simp)
end
end LinIsing.UISDC.EqualRatio

/-! UISDC 1613–1628. Reflection acts on both signs at both parities.
Translation by pi affects the last constrained circle and the geometric
transfer fraction. The resulting analytic reflection acts on every jet. -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators ComplexConjugate

def reflectedMomentum (n : ℕ) (neg : Bool) : Bool := if Even n then neg else !neg

theorem reflected_character (n : ℕ) (neg : Bool) :
    ISO.signValue (momentumCharacter (reflectedMomentum n neg))=
      ISO.signValue (momentumCharacter neg)*(-1:ℂ)^n := by
  rw [neg_one_pow_eq_ite]
  by_cases h : Even n <;> cases neg <;> simp [h,reflectedMomentum,momentumCharacter,ISO.signValue]

theorem both_constrained_shifts {m : ℕ} (neg : Bool) (v : Fin m → ℂ) :
    ISO.constrainedPoints (momentumCharacter neg) (-v)=
      -(ISO.constrainedPoints (momentumCharacter (reflectedMomentum (m+1) neg)) v) := by
  have hfac : ((-1:ℂ)^m)⁻¹=(-1:ℂ)^m := by rw [←inv_pow]; simp
  funext i
  cases i using Fin.lastCases with
  | cast j => simp [ISO.constrainedPoints]
  | last =>
    simp only [ISO.constrainedPoints,Fin.snoc_last,Pi.neg_apply,Finset.prod_neg,Finset.card_univ,
      Fintype.card_fin,reflected_character,pow_succ,div_eq_mul_inv,mul_inv_rev,hfac]
    ring

theorem both_circle_reflection {m : ℕ} {E : ℂ} (hE : E∈ISO.slitEnergySet)
    (neg : Bool) {v : Fin m → ℂ} (hv : ISO.unitTuple v) :
    ISO.constrainedCircleDensity (momentumCharacter neg) (-E) (-v)=
      (-1:ℂ)^(m+1)*ISO.constrainedCircleDensity (momentumCharacter (reflectedMomentum (m+1) neg)) E v := by
  let σ := momentumCharacter neg
  let τ := momentumCharacter (reflectedMomentum (m+1) neg)
  let z := ISO.constrainedPoints τ v
  let u := fun i => ISO.annulusRoot E (z i)
  have hz : ISO.constrainedPoints σ (-v)= -z := both_constrained_shifts neg v
  have hu (i) : ISO.annulusRoot (-E) (-z i)= -u i := ISO.unit_root_neg hE (ISO.constrainedPoints_unit hv τ i)
  change ((1+ISO.signValue σ*∏ i,ISO.annulusRoot (-E) (ISO.constrainedPoints σ (-v) i))/
      (1-ISO.signValue σ*∏ i,ISO.annulusRoot (-E) (ISO.constrainedPoints σ (-v) i)))*
      ISO.pairProduct (fun i j => ISO.pairSquared (ISO.annulusRoot (-E) (ISO.constrainedPoints σ (-v) i))
        (ISO.annulusRoot (-E) (ISO.constrainedPoints σ (-v) j)) (ISO.constrainedPoints σ (-v) i) (ISO.constrainedPoints σ (-v) j))*
      (∏ i,ISO.oneBody (ISO.annulusRoot (-E) (ISO.constrainedPoints σ (-v) i)))=
      (-1:ℂ)^(m+1)*(((1+ISO.signValue τ*∏ i,u i)/(1-ISO.signValue τ*∏ i,u i))*
        ISO.pairProduct (fun i j => ISO.pairSquared (u i) (u j) (z i) (z j))*∏ i,ISO.oneBody (u i))
  rw [hz]
  simp only [Pi.neg_apply,hu,ISO.pairSquared_neg_all,ISO.oneBody_neg,Finset.prod_neg,
    Finset.card_univ,Fintype.card_fin,show ISO.signValue τ=ISO.signValue σ*(-1:ℂ)^(m+1) from reflected_character _ _,
    mul_assoc]
  ring

theorem both_particle_neg_energy (neg : Bool) (n : ℕ) {E : ℂ} (hE : E∈ISO.slitEnergySet) :
    Angular.signedIsotropicCoefficient n neg (-E)=
      (-1:ℂ)^n*Angular.signedIsotropicCoefficient n (reflectedMomentum n neg) E := by
  have hEn : -E∈ISO.slitEnergySet := by
    simpa only [ISO.slitEnergySet,mem_ofPred_eq,Complex.neg_im,neg_ne_zero,Complex.neg_re,abs_neg] using hE
  rw [signed_common_coefficient hEn,signed_common_coefficient hE]
  cases n with
  | zero => simp [ISO.particleCoefficient]
  | succ m =>
    rw [ISO.particle_as_constrained_torus,ISO.particle_as_constrained_torus]
    have hshift := ISO.torusMean_pi_shift (ISO.constrainedCircleDensity (m:=m) (momentumCharacter neg) (-E))
      (fun _ h => ISO.constrainedCircleDensity_continuous _ hEn h)
    rw [←hshift,ISO.torusMean_congr (r:=1) (by norm_num) (n:=m) (fun z hz => both_circle_reflection hE neg (v:=z) hz)]
    unfold ISO.torusMean
    rw [MeasureTheory.integral_const_mul]
    ring

def reflectedEnergy (z : ℂ) : ℂ := -conj z

theorem both_particle_upper_reflection {z : ℂ} (hz : z∈ISO.openUpper) (N : ℕ) (neg : Bool) :
    Angular.signedIsotropicCoefficient N neg z=
      (-1:ℂ)^N*conj (Angular.signedIsotropicCoefficient N (reflectedMomentum N neg) (reflectedEnergy z)) := by
  have hr : reflectedEnergy z∈ISO.slitEnergySet :=
    Or.inl (show (reflectedEnergy z).im≠0 by simpa [reflectedEnergy] using (show 0<z.im from hz).ne')
  have hc := ISO.slit_conj hr
  have he : conj (reflectedEnergy z)= -z := by simp [reflectedEnergy]
  have H := both_particle_neg_energy neg N hc
  rw [he,neg_neg] at H
  rw [H,←he,signed_common_coefficient hc,signed_common_coefficient hr,ISO.physical_particle_conj _ _ hr]

theorem reflected_energy_jet (f : ℂ → ℂ) (j : ℕ) (z : ℂ) :
    iteratedDeriv j (fun u => conj (f (reflectedEnergy u))) z=
      (-1:ℂ)^j*conj (iteratedDeriv j f (reflectedEnergy z)) := by
  change iteratedDeriv j (fun u => (conj ∘ f ∘ conj) (-u)) z=_
  rw [iteratedDeriv_comp_neg,ISO.iterated_conjugated]
  simp [reflectedEnergy,smul_eq_mul]

theorem reflected_energy_norm (z w : ℂ) : dist (reflectedEnergy z) (reflectedEnergy w)=dist z w := by
  exact (dist_neg_neg (conj z) (conj w)).trans (Complex.dist_conj_conj z w)

end
end LinIsing.UISDC.EqualRatio

/-! UISDC 1568–1578. The mode summation for the isotropic square shells uses
the actual A.3 scalar series estimates. Its input is constructed from the
positive-shell and zero-site disk bounds on the long manuscript contours. -/

namespace LinIsing.UISDC.EqualRatio.Summation
open _root_.BoundaryJets.Tails
noncomputable section
open Set
open scoped BigOperators
set_option maxHeartbeats 900000

structure ShellCollarData (m : ℕ) (S : Set ℂ) where
  kappa : ℝ
  kappa_pos : 0<kappa
  coefficient : ℕ → ℕ → ℂ → ℂ
  coefficient_analytic : ∀ r L {z},z∈S → AnalyticAt ℂ (coefficient r L) z
  exists_uniform_derivative_bound : ∀ j,∃ D : ℝ,0<D ∧ ∀ r L : ℕ,1≤L → ∀ z∈S,
    ‖iteratedDeriv j (coefficient r L) z‖≤
      D^(m+r+1)/((m+r+1).factorial : ℝ)*Real.exp (-kappa*((m+r+1 : ℕ) : ℝ)^2)*
        (L : ℝ)^((j : ℝ)-transferExponent (m+r) (m+1))

namespace ShellCollarData
variable {m : ℕ} {S : Set ℂ} (a : ShellCollarData m S)

def boundaryJet (j : ℕ) (z : ℂ) : ℂ :=
  ∑' r : ℕ,∑' l : ℕ,iteratedDeriv j (a.coefficient r (l+1)) z

def fullSum (z : ℂ) : ℂ := ∑' r : ℕ,∑' l : ℕ,a.coefficient r (l+1) z

theorem boundaryJet_zero : a.boundaryJet 0=a.fullSum := rfl

theorem exists_uniform_jet_majorant (j : ℕ) :
    ∃ W : ℕ → ℝ,Summable W ∧ (∀ r,0≤W r) ∧
      ∀ r l : ℕ,∀ z∈S,‖iteratedDeriv j (a.coefficient r (l+1)) z‖≤
        W r*((l+1 : ℕ) : ℝ)^((j : ℝ)-transferExponent m (m+1)) := by
  obtain ⟨D,hD,hbound⟩ := a.exists_uniform_derivative_bound j
  let W := fun r : ℕ => D^(m+r+1)/((m+r+1).factorial : ℝ)*
    Real.exp (-a.kappa*((m+r+1 : ℕ) : ℝ)^2)
  have hW0 (r : ℕ) : 0≤W r := by dsimp [W]; positivity
  refine ⟨W,transfer_weight_summable hD.le a.kappa_pos.le m,hW0,?_⟩
  intro r l z hz
  refine (hbound r (l+1) (by omega) z hz).trans ?_
  apply mul_le_mul_of_nonneg_left _ (hW0 r)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤l+1 by omega))
  linarith [transferExponent_increases m r (m+1)]

theorem exists_adjacent_jet_majorant (j : ℕ) :
    ∃ W : ℕ → ℝ,Summable W ∧ (∀ r,0≤W r) ∧
      (∀ r l : ℕ,∀ z∈S,‖iteratedDeriv j (a.coefficient r (l+1)) z‖≤
        W r*((l+1 : ℕ) : ℝ)^((j : ℝ)-transferExponent m (m+1))) ∧
      ∀ r l : ℕ,∀ z∈S,‖deriv (iteratedDeriv j (a.coefficient r (l+1))) z‖≤
        W r*((l+1 : ℕ) : ℝ)^(1-(-(j : ℝ)+transferExponent m (m+1))) := by
  obtain ⟨W0,hW0,hW0p,h0⟩ := a.exists_uniform_jet_majorant j
  obtain ⟨W1,hW1,hW1p,h1⟩ := a.exists_uniform_jet_majorant (j+1)
  refine ⟨fun r => W0 r+W1 r,hW0.add hW1,fun r => add_nonneg (hW0p r) (hW1p r),?_,?_⟩
  · intro r l z hz
    exact (h0 r l z hz).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hW1p r))
      (Real.rpow_nonneg (by positivity) _))
  · intro r l z hz
    have he : ((j+1 : ℕ) : ℝ)-transferExponent m (m+1)=
        1-(-(j : ℝ)+transferExponent m (m+1)) := by push_cast; ring
    have h := h1 r l z hz
    rw [iteratedDeriv_succ,he] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hW0p r))
      (Real.rpow_nonneg (by positivity) _))

theorem boundaryJet_continuousOn {j : ℕ} (hm : 1≤m)
    (hbudget : 2*j<(m+1)^2-3) : ContinuousOn (a.boundaryJet j) S := by
  obtain ⟨W,hW,hW0,hb⟩ := a.exists_uniform_jet_majorant j
  have hα : 1<transferExponent m (m+1)-(j : ℝ) := by
    have h := transfer_exponent_lt_neg_one (by omega : 2≤m+1) le_rfl hbudget
    rw [← transferExponent_minimum] at h
    linarith
  apply transfer_double_continuousOn (a := transferExponent m (m+1)-(j : ℝ)) hα hW
  · intro r l z hz
    simpa only [iteratedDeriv_eq_iterate] using
      ((a.coefficient_analytic r (l+1) hz).iterated_deriv j).continuousAt.continuousWithinAt (s := S)
  · intro r l z hz
    convert hb r l z hz using 1; ring

end ShellCollarData
end
end LinIsing.UISDC.EqualRatio.Summation

namespace LinIsing.UISDC.EqualRatio.Summation
open _root_.BoundaryJets.Tails
noncomputable section
open Set Metric Filter
open scoped Topology
set_option maxHeartbeats 900000

namespace ShellCollarData
variable {m : ℕ} {S : Set ℂ} (a : ShellCollarData m S)

theorem exists_normal_common_disk (hm : 1≤m) {z : ℂ} (hz : z∈interior S) :
    ∃ r : ℝ,0<r ∧ ∃ H : ℕ×ℕ → ℝ,Summable H ∧
      (closedBall z r⊆S) ∧
      (∀ p : ℕ×ℕ,AnalyticOnNhd ℂ (a.coefficient p.1 (p.2+1)) (closedBall z r)) ∧
      ∀ p : ℕ×ℕ,∀ u∈closedBall z r,‖a.coefficient p.1 (p.2+1) u‖≤H p := by
  obtain ⟨W,hW,hW0,hb⟩ := a.exists_uniform_jet_majorant 0
  have hα : 1<transferExponent m (m+1) := by
    rw [transferExponent_minimum,shapeExponent_diagonal]
    have hm' : (2 : ℝ)≤(m+1 : ℕ) := by exact_mod_cast (show 2≤m+1 by omega)
    nlinarith
  have hH : Summable (fun p : ℕ×ℕ => W p.1*((p.2+1 : ℕ) : ℝ)^(-transferExponent m (m+1))) :=
    hW.mul_of_nonneg (transfer_pseries_summable hα) hW0
      (fun _ => Real.rpow_nonneg (by positivity) _)
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz)
  have hsub : closedBall z (r/2)⊆S := fun u hu => interior_subset
    (hrsub ((closedBall_subset_ball (half_lt_self hr)) hu))
  refine ⟨r/2,half_pos hr,_,hH,hsub,?_,?_⟩
  · exact fun p u hu => a.coefficient_analytic p.1 (p.2+1) (hsub hu)
  · intro p u hu
    simpa only [iteratedDeriv_zero,Nat.cast_zero,zero_sub] using hb p.1 p.2 u (hsub hu)

theorem fullSum_iteratedDeriv (hm : 1≤m) {z : ℂ} (hz : z∈interior S) (j : ℕ) :
    iteratedDeriv j a.fullSum z=a.boundaryJet j z := by
  obtain ⟨r,hr,H,hH,_,hf,hb⟩ := a.exists_normal_common_disk hm hz
  have hs (u : ℂ) (hu : u∈closedBall z r) :
      Summable (fun p : ℕ×ℕ => a.coefficient p.1 (p.2+1) u) :=
    hH.of_norm_bounded (fun p => hb p u hu)
  have heq : a.fullSum =ᶠ[𝓝 z] (fun u => ∑' p : ℕ×ℕ,a.coefficient p.1 (p.2+1) u) := by
    filter_upwards [ball_mem_nhds z hr] with u hu
    exact (hs u (ball_subset_closedBall hu)).tsum_prod.symm
  rw [Filter.EventuallyEq.iteratedDeriv_eq j heq,
    uniform_disk_iteratedDeriv_tsum hr hH hf hb (mem_ball_self (half_pos hr)) j]
  have hj : Summable (fun p : ℕ×ℕ => iteratedDeriv j (a.coefficient p.1 (p.2+1)) z) := by
    apply (hH.mul_left ((j.factorial : ℝ)/(r/2)^j)).of_norm_bounded
    intro p
    convert uniform_disk_jet_bound hr (hf p) (hb p) (mem_closedBall_self (half_pos hr).le) j using 1
    ring
  exact hj.tsum_prod

theorem fullSum_analytic (hm : 1≤m) {z : ℂ} (hz : z∈interior S) :
    AnalyticAt ℂ a.fullSum z := by
  obtain ⟨r,hr,H,hH,_,hf,hb⟩ := a.exists_normal_common_disk hm hz
  have heq : a.fullSum =ᶠ[𝓝 z] (fun u => ∑' p : ℕ×ℕ,a.coefficient p.1 (p.2+1) u) := by
    filter_upwards [ball_mem_nhds z hr] with u hu
    exact (hH.of_norm_bounded (fun p => hb p u (ball_subset_closedBall hu))).tsum_prod.symm
  exact (uniform_disk_analytic_tsum hr hH hf hb).congr heq.symm

/-- Every derivative in the strict original budget has an actual
continuous closed-collar extension, with no boundary-jet assumption. -/
theorem continuous_closed_collar_jet (hm : 1≤m) {j : ℕ}
    (hbudget : 2*j<(m+1)^2-3) :
    ContinuousOn (a.boundaryJet j) S ∧
      ∀ z∈interior S,iteratedDeriv j a.fullSum z=a.boundaryJet j z :=
  ⟨a.boundaryJet_continuousOn hm hbudget,fun _ hz => a.fullSum_iteratedDeriv hm hz j⟩

end ShellCollarData
end
end LinIsing.UISDC.EqualRatio.Summation

namespace LinIsing.UISDC.EqualRatio.Summation
open _root_.BoundaryJets.Tails
noncomputable section
open Set
set_option maxHeartbeats 900000

namespace ShellCollarData
variable {m : ℕ} {S : Set ℂ} (a : ShellCollarData m S)

theorem boundaryJet_sqrt_modulus (hm : 1≤m) (heven : Even (m+1)) (hS : Convex ℝ S) :
    ∃ C : ℝ,0≤C ∧ ∀ x∈S,∀ y∈S,0<‖y-x‖ → ‖y-x‖≤1 →
      ‖a.boundaryJet (maxTailOrder (m+1)) y-a.boundaryJet (maxTailOrder (m+1)) x‖≤
        C*Real.sqrt ‖y-x‖ := by
  let j := maxTailOrder (m+1)
  obtain ⟨W,hW,hW0,hb,hdb⟩ := a.exists_adjacent_jet_majorant j
  have hexp : (j : ℝ)-transferExponent m (m+1)=-(3/2 : ℝ) := by
    rw [transferExponent_minimum]
    exact even_max_exponent (by omega) heven
  have hexp1 : 1-(-(j : ℝ)+transferExponent m (m+1))=1-(3/2 : ℝ) := by linarith
  refine ⟨6*(∑' n,W n),mul_nonneg (by norm_num) (tsum_nonneg hW0),?_⟩
  intro x hx y hy hxy hxy1
  apply transfer_double_sqrt_modulus hW hW0 hS
  · exact fun r l z hz => by simpa only [iteratedDeriv_eq_iterate] using
      ((a.coefficient_analytic r (l+1) hz).iterated_deriv j).differentiableAt
  · intro r l z hz
    simpa only [hexp] using hb r l z hz
  · intro r l z hz
    simpa only [hexp1] using hdb r l z hz
  · exact hx
  · exact hy
  · exact hxy
  · exact hxy1

theorem boundaryJet_log_modulus (hm : 1≤m) (hodd : Odd (m+1)) (hS : Convex ℝ S) :
    ∃ C : ℝ,0≤C ∧ ∀ x∈S,∀ y∈S,0<‖y-x‖ → ‖y-x‖≤1 →
      ‖a.boundaryJet (maxTailOrder (m+1)) y-a.boundaryJet (maxTailOrder (m+1)) x‖≤
        C*‖y-x‖*Real.log (Real.exp 1/‖y-x‖) := by
  let j := maxTailOrder (m+1)
  obtain ⟨W,hW,hW0,hb,hdb⟩ := a.exists_adjacent_jet_majorant j
  have hexp : (j : ℝ)-transferExponent m (m+1)=-(2 : ℝ) := by
    rw [transferExponent_minimum]
    exact odd_max_exponent (by omega) hodd
  have hexp1 : 1-(-(j : ℝ)+transferExponent m (m+1))=1-(2 : ℝ) := by linarith
  refine ⟨3*(∑' n,W n),mul_nonneg (by norm_num) (tsum_nonneg hW0),?_⟩
  intro x hx y hy hxy hxy1
  apply transfer_double_log_modulus hW hW0 hS
  · exact fun r l z hz => by simpa only [iteratedDeriv_eq_iterate] using
      ((a.coefficient_analytic r (l+1) hz).iterated_deriv j).differentiableAt
  · intro r l z hz
    simpa only [hexp] using hb r l z hz
  · intro r l z hz
    simpa only [hexp1] using hdb r l z hz
  · exact hx
  · exact hy
  · exact hxy
  · exact hxy1

theorem lower_boundaryJet_lipschitz (hm : 1≤m) {j : ℕ}
    (hj : j<maxTailOrder (m+1)) (hS : Convex ℝ S) :
    ∃ C : ℝ,0≤C ∧ ∀ x∈S,∀ y∈S,‖a.boundaryJet j y-a.boundaryJet j x‖≤C*‖y-x‖ := by
  obtain ⟨W,hW,hW0,hb,hdb⟩ := a.exists_adjacent_jet_majorant j
  let p := transferExponent m (m+1)-(j : ℝ)
  have hp : 2<p := by
    have hj' : 2*(j+1)<(m+1)^2-3 := (strict_budget_iff (by omega : 2≤m+1)).mpr (by omega)
    have h := transfer_exponent_lt_neg_one (by omega : 2≤m+1) le_rfl hj'
    rw [← transferExponent_minimum] at h
    dsimp [p]
    push_cast at h
    linarith
  let C := (∑' n,W n)*(∑' l : ℕ,((l+1 : ℕ) : ℝ)^(1-p))
  have hC : 0≤C := mul_nonneg (tsum_nonneg hW0)
    (tsum_nonneg (fun _ => Real.rpow_nonneg (by positivity) _))
  refine ⟨C,hC,?_⟩
  intro x hx y hy
  apply transfer_double_lipschitz hp hW hW0 hS
  · exact fun r l z hz => by simpa only [iteratedDeriv_eq_iterate] using
      ((a.coefficient_analytic r (l+1) hz).iterated_deriv j).differentiableAt
  · intro r l z hz
    convert hb r l z hz using 1; dsimp [p]; ring
  · intro r l z hz
    convert hdb r l z hz using 1; dsimp [p]; ring
  · exact hx
  · exact hy

end ShellCollarData
end
end LinIsing.UISDC.EqualRatio.Summation

namespace LinIsing.UISDC.EqualRatio.Summation
open _root_.BoundaryJets.Tails
noncomputable section
open Set Metric Filter
open scoped Topology
set_option maxHeartbeats 1100000

namespace ShellCollarData
variable {m : ℕ} {S : Set ℂ} (a : ShellCollarData m S)

def particleJet (r j : ℕ) (z : ℂ) : ℂ :=
  ∑' l : ℕ,iteratedDeriv j (a.coefficient r (l+1)) z

def particleSum (r : ℕ) (z : ℂ) : ℂ := ∑' l : ℕ,a.coefficient r (l+1) z

theorem particleJet_continuousOn (hm : 1≤m) {j : ℕ} (hbudget : 2*j<(m+1)^2-3) (r : ℕ) :
    ContinuousOn (a.particleJet r j) S := by
  obtain ⟨W,hW,hW0,hb⟩ := a.exists_uniform_jet_majorant j
  have hα : 1<transferExponent m (m+1)-(j : ℝ) := by
    have h := transfer_exponent_lt_neg_one (by omega : 2≤m+1) le_rfl hbudget
    rw [← transferExponent_minimum] at h
    linarith
  apply continuousOn_tsum
  · intro l z hz
    simpa only [iteratedDeriv_eq_iterate] using
      ((a.coefficient_analytic r (l+1) hz).iterated_deriv j).continuousAt.continuousWithinAt (s := S)
  · exact (transfer_pseries_summable hα).mul_left (W r)
  · intro l z hz
    convert hb r l z hz using 1
    ring

theorem particleSum_normal_disk (hm : 1≤m) (r : ℕ) {z : ℂ} (hz : z∈interior S) :
    ∃ R : ℝ,0<R ∧ ∃ H : ℕ → ℝ,Summable H ∧
      (∀ l,AnalyticOnNhd ℂ (a.coefficient r (l+1)) (closedBall z R)) ∧
      ∀ l u,u∈closedBall z R → ‖a.coefficient r (l+1) u‖≤H l := by
  obtain ⟨W,hW,hW0,hb⟩ := a.exists_uniform_jet_majorant 0
  have hα : 1<transferExponent m (m+1) := by
    rw [transferExponent_minimum,shapeExponent_diagonal]
    have hm' : (2 : ℝ)≤(m+1 : ℕ) := by exact_mod_cast (show 2≤m+1 by omega)
    nlinarith
  obtain ⟨R,hR,hRsub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz)
  have hsub : closedBall z (R/2)⊆S := fun u hu => interior_subset
    (hRsub ((closedBall_subset_ball (half_lt_self hR)) hu))
  refine ⟨R/2,half_pos hR,_,(transfer_pseries_summable hα).mul_left (W r),?_,?_⟩
  · exact fun l u hu => a.coefficient_analytic r (l+1) (hsub hu)
  · intro l u hu
    simpa only [iteratedDeriv_zero,Nat.cast_zero,zero_sub] using hb r l u (hsub hu)

theorem particleSum_analytic (hm : 1≤m) (r : ℕ) {z : ℂ} (hz : z∈interior S) :
    AnalyticAt ℂ (a.particleSum r) z := by
  obtain ⟨R,hR,H,hH,hf,hb⟩ := a.particleSum_normal_disk hm r hz
  exact uniform_disk_analytic_tsum hR hH hf hb

theorem particleSum_iteratedDeriv (hm : 1≤m) (r : ℕ) {z : ℂ} (hz : z∈interior S) (j : ℕ) :
    iteratedDeriv j (a.particleSum r) z=a.particleJet r j z := by
  obtain ⟨R,hR,H,hH,hf,hb⟩ := a.particleSum_normal_disk hm r hz
  exact uniform_disk_iteratedDeriv_tsum hR hH hf hb (mem_ball_self (half_pos hR)) j

/-- Original per-particle bound after summing every lattice shell.
The same kappa works for every allowed derivative order. -/
theorem particleJet_uniform_gaussian (hm : 1≤m) {j : ℕ} (hbudget : 2*j<(m+1)^2-3) :
    ∃ C : ℝ,0<C ∧ ∀ r : ℕ,∀ z∈S,
      ‖a.particleJet r j z‖≤C^(m+r+1)/((m+r+1).factorial : ℝ)*
        Real.exp (-a.kappa*((m+r+1 : ℕ) : ℝ)^2) := by
  obtain ⟨D,hD,hb⟩ := a.exists_uniform_derivative_bound j
  let alpha := transferExponent m (m+1)-(j : ℝ)
  have ha : 1<alpha := by
    have h := transfer_exponent_lt_neg_one (by omega : 2≤m+1) le_rfl hbudget
    rw [← transferExponent_minimum] at h
    dsimp [alpha]
    linarith
  let P := ∑' l : ℕ,((l+1 : ℕ) : ℝ)^(-alpha)
  have hP : 0≤P := tsum_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
  refine ⟨D*max 1 P,mul_pos hD (zero_lt_one.trans_le (le_max_left _ _)),?_⟩
  intro r z hz
  let V := D^(m+r+1)/((m+r+1).factorial : ℝ)*Real.exp (-a.kappa*((m+r+1 : ℕ) : ℝ)^2)
  have hV : 0≤V := by dsimp [V]; positivity
  have hcoeff (l : ℕ) : ‖iteratedDeriv j (a.coefficient r (l+1)) z‖≤
      V*((l+1 : ℕ) : ℝ)^(-alpha) := by
    apply (hb r (l+1) (by omega) z hz).trans
    apply mul_le_mul_of_nonneg_left _ hV
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤l+1 by omega))
    dsimp [alpha]
    linarith [transferExponent_increases m r (m+1)]
  have hp : P≤max 1 P^(m+r+1) :=
    (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))
  have hsum := tsum_of_norm_bounded ((transfer_pseries_summable ha).hasSum.mul_left V) hcoeff
  apply hsum.trans
  exact (mul_le_mul_of_nonneg_left hp hV).trans_eq (by dsimp [V]; rw [mul_pow]; ring)

def selected (keep : ℕ → Prop) : ShellCollarData m S := by
  classical
  exact {
    kappa := a.kappa
    kappa_pos := a.kappa_pos
    coefficient := fun r L z => if keep (m+r+1) then a.coefficient r L z else 0
    coefficient_analytic := by
      intro r L z hz
      by_cases hk : keep (m+r+1)
      · simpa only [ite_eq_left hk] using a.coefficient_analytic r L hz
      · simpa only [ite_eq_right hk] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z)
    exists_uniform_derivative_bound := by
      intro j
      obtain ⟨D,hD,hb⟩ := a.exists_uniform_derivative_bound j
      refine ⟨D,hD,?_⟩
      intro r L hL z hz
      by_cases hk : keep (m+r+1)
      · simpa only [ite_eq_left hk] using hb r L hL z hz
      · simp only [ite_eq_right hk,iteratedDeriv_const,ite_self,norm_zero]
        positivity }

end ShellCollarData
end
end LinIsing.UISDC.EqualRatio.Summation

/-! UISDC 1451–1456, 1563–1578, 1612–1629. Fold the exceptional zero
lattice site into the first positive annulus, including its derivatives.
For the negative interval reflect the full sequence one particle at a
time; in odd degree both the constrained sign and the kernel sign change. -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Set Filter Complex Metric
open _root_.BoundaryJets.Tails
open scoped Topology BigOperators ComplexConjugate
set_option maxHeartbeats 1400000

theorem strip_mono {a b Y a' b' Y' : ℝ} (ha : a≤a') (hb : b'≤b) (hY : Y'≤Y) :
    Collar.strip a' b' Y'⊆Collar.strip a b Y :=
  fun _ hz => ⟨⟨ha.trans hz.1.1,hz.1.2.trans hb⟩,⟨hz.2.1,hz.2.2.trans hY⟩⟩

theorem strip_convex (a b Y : ℝ) : Convex ℝ (Collar.strip a b Y) :=
  ((convex_halfSpace_re_ge a).inter (convex_halfSpace_re_le b)).inter
    ((convex_halfSpace_im_ge 0).inter (convex_halfSpace_im_le Y))

theorem smaller_inside_nhds {a b Y a' b' Y' : ℝ} (ha : a<a') (hb : b'<b) (hY : Y'<Y)
    {z : ℂ} (hz : z∈Collar.inside a' b' Y') : Collar.inside a b Y∈𝓝 z := by
  let U := {z : ℂ | a<z.re ∧ z.re<b}∩{z : ℂ | 0<z.im ∧ z.im<Y}
  have hU : IsOpen U := ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  have hu : z∈U := ⟨⟨ha.trans_le hz.1.1.1,hz.1.1.2.trans_lt hb⟩,⟨hz.2,hz.1.2.2.trans_lt hY⟩⟩
  exact Filter.mem_of_superset (hU.mem_nhds hu)
    (fun _ h => ⟨⟨⟨h.1.1.le,h.1.2.le⟩,⟨h.2.1.le,h.2.2.le⟩⟩,h.2.1⟩)

theorem origin_all_jets {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ Y>0,∃ κ>0,∃ G : ℕ → ℂ → ℂ,
      (∀ n : ℕ,0<n → AnalyticOnNhd ℂ (G n) (Collar.strip a b Y) ∧
        EqOn (G n) (ISO.siteCoefficient n 0 0) (Collar.inside a b Y)) ∧
      ∀ j : ℕ,∃ D>0,∀ n : ℕ,0<n → ∀ z∈Collar.strip a b Y,
        ‖iteratedDeriv j (G n) z‖≤D^n/(n.factorial:ℝ)*Real.exp (-κ*(n:ℝ)^2) := by
  obtain ⟨R,hR,κ,hκ,C,hC,G,hg⟩ := origin_disk_envelope ha hb
  let Y:=R/4
  have hY : 0<Y := by dsimp [Y]; positivity
  have hB (z : ℂ) (hz : z∈Collar.strip a b Y) :
      closedBall z Y⊆closedBall (z.re:ℂ) (R/2) := by
    have hdist : dist z (z.re:ℂ)=z.im := by
      nth_rw 1 [←Complex.re_add_im z]
      change dist (ISO.energyHeight z.re z.im) (z.re:ℂ)=z.im
      rw [←ISO.energyHeight_zero z.re,ISO.dist_energyHeight,sub_zero,abs_of_nonneg hz.2.1]
    intro w hw
    have hh := dist_triangle w z (z.re:ℂ)
    change dist w z≤Y at hw
    change dist w (z.re:ℂ)≤R/2
    rw [hdist] at hh
    have hIm : z.im≤R/4:=hz.2.2
    dsimp [Y] at hw
    linarith
  have hi : ∀ x : ℝ,closedBall (x:ℂ) (R/2)⊆ball (x:ℂ) R :=
    fun _ => closedBall_subset_ball (half_lt_self hR)
  refine ⟨Y,hY,κ,hκ,G,?_,?_⟩
  · intro n hn
    refine ⟨fun z hz => (hg n hn _ hz.1).1 z (hi _ (hB z hz (mem_closedBall_self hY.le))),?_⟩
    intro z hz
    exact (hg n hn _ hz.1.1).2.1 ⟨hi _ (hB z hz.1 (mem_closedBall_self hY.le)),hz.2⟩
  · intro j
    obtain ⟨D,hD,hj⟩ := shell_cauchy_preserving_height (half_pos hR) hC j
    refine ⟨D,hD,?_⟩
    intro n hn z hz
    have he : R/2/(1+((1:ℕ):ℝ))=Y := by dsimp [Y]; norm_num; ring
    have h := hj n 1 hn (by decide) κ 0 1 zero_le_one z (G n) (by
      rw [he]
      exact (hg n hn _ hz.1).1.mono ((hB z hz).trans (hi _))) (by
      rw [he]
      intro w hw
      simpa using (hg n hn _ hz.1).2.2 w (hB z hz hw))
    simpa using h

def modeWithOrigin (G S : ℂ → ℂ) (neg : Bool) (A : ℕ) (z : ℂ) : ℂ :=
  (if A=1 then G z else 0)+8*Angular.kernelSign neg^A*S z

theorem mode_with_origin_bound {c d κ : ℝ} (hc : 0<c) (hd : 0<d)
    {N A : ℕ} (hN : 1≤N) (j : ℕ) (s : ℝ) (neg : Bool) {z : ℂ} {S G : ℂ → ℂ}
    (hG : AnalyticAt ℂ G z) (hS : AnalyticAt ℂ S z)
    (hg : ‖iteratedDeriv j G z‖≤c^N/(N.factorial:ℝ)*Real.exp (-κ*(N:ℝ)^2))
    (hs : ‖iteratedDeriv j S z‖≤d^N/(N.factorial:ℝ)*Real.exp (-κ*(N:ℝ)^2)*(A:ℝ)^s) :
    ‖iteratedDeriv j (modeWithOrigin G S neg A) z‖≤
      (9*max c d)^N/(N.factorial:ℝ)*Real.exp (-κ*(N:ℝ)^2)*(A:ℝ)^s := by
  let U:=max c d
  let W:=(N.factorial:ℝ)⁻¹*Real.exp (-κ*(N:ℝ)^2)*(A:ℝ)^s
  have hW : 0≤W := by dsimp [W]; positivity
  have hSn : ‖iteratedDeriv j (fun w => 8*Angular.kernelSign neg^A*S w) z‖≤8*(U^N*W) := by
    rw [iteratedDeriv_const_mul_field,norm_mul,norm_mul,neg_sign_norm,mul_one]
    norm_num only [Complex.norm_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have H := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le (le_max_right c d) N) hW
    apply hs.trans
    convert H using 1
    dsimp [W]
    ring
  have hGn : ‖iteratedDeriv j (fun w => if A=1 then G w else 0) z‖≤U^N*W := by
    by_cases ha : A=1
    · subst A
      simp only [ite_true]
      have hw : (N.factorial:ℝ)⁻¹*Real.exp (-κ*(N:ℝ)^2)≥0 := by positivity
      have hp:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (le_max_left c d) N) hw
      simpa [U,W,div_eq_mul_inv,mul_assoc] using hg.trans (by convert hp using 1 <;> ring)
    · simp only [ite_eq_right ha,iteratedDeriv_const,ite_self,norm_zero]
      exact mul_nonneg (pow_nonneg (hc.le.trans (le_max_left _ _)) _) hW
  have ha' : AnalyticAt ℂ (fun w => if A=1 then G w else 0) z := by
    by_cases ha : A=1 <;> simp only [ha,ite_true,ite_false]
    · exact hG
    · exact analyticAt_const
  change ‖iteratedDeriv j (fun w => (if A=1 then G w else 0)+8*Angular.kernelSign neg^A*S w) z‖≤_
  rw [iteratedDeriv_fun_add (f:=fun w => if A=1 then G w else 0)
    (g:=fun w => 8*Angular.kernelSign neg^A*S w) ha'.contDiffAt (analyticAt_const.mul hS).contDiffAt]
  refine ((norm_add_le _ _).trans (add_le_add hGn hSn)).trans ?_
  have hp: (9:ℝ)≤9^N := le_self_pow₀ (by norm_num) (by omega)
  have hU: 0≤U^N := pow_nonneg (hc.le.trans (le_max_left _ _)) _
  calc U^N*W+8*(U^N*W) = (9*U^N)*W := by ring
       _ ≤ ((9:ℝ)^N*U^N)*W := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hU) hW
       _ = _ := by dsimp [U,W];rw [mul_pow];ring

/-- A true series of upper coefficients, with constants independent of
the sign, count, direction and center. The index zero never enters its
sum; it has the analytic constant value zero. -/
theorem positive_square_modes {a b : ℝ} (ha : 0<a) (hb : b<2) (l : ℕ) (hl : 0<l) :
    ∃ Y>0,∃ κ>0,∃ M : Bool → ℕ → ℕ → ℂ → ℂ,
      (∀ k A neg,AnalyticOnNhd ℂ (M neg (l+k) A) (Collar.strip a b Y)) ∧
      (∀ j : ℕ,∃ D>0,∀ k A : ℕ,0<A → ∀ neg : Bool,∀ z∈Collar.strip a b Y,
        ‖iteratedDeriv j (M neg (l+k) A) z‖≤D^(l+k)/((l+k).factorial:ℝ)*Real.exp (-κ*(((l+k:ℕ):ℝ))^2)*
          (A:ℝ)^((j:ℝ)-shellExponent (l+k) l)) ∧
      ∀ k neg z,z∈Collar.inside a b Y →
        HasSum (fun A : ℕ => M neg (l+k) (A+1) z) (Angular.signedIsotropicCoefficient (l+k) neg z) := by
  obtain ⟨Ys,hYs,κs,hκs,α,hα,S,hs⟩ := physical_sector_all_jets ha hb
  obtain ⟨Yo,hYo,κo,hκo,G,hG,hg⟩ := origin_all_jets ha hb
  let Y := min Ys Yo
  let κ := min κs κo
  have hSsub := strip_mono (a:=a) (b:=b) le_rfl le_rfl (min_le_left Ys Yo)
  have hGsub := strip_mono (a:=a) (b:=b) le_rfl le_rfl (min_le_right Ys Yo)
  let M := fun neg n A => if A=0 then (fun _ : ℂ => 0) else modeWithOrigin (G n) (S neg n A) neg A
  obtain ⟨_,_,hs0⟩ := hs l hl 0
  have hM (k A : ℕ) (neg : Bool) : AnalyticOnNhd ℂ (M neg (l+k) A) (Collar.strip a b Y) := by
    intro z hz
    by_cases hA : A=0
    · simpa only [M,ite_eq_left hA] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0:ℂ)) z)
    have hGs := (hG (l+k) (by omega)).1 z (hGsub hz)
    have hSs := (hs0 k A (by omega) neg).1 z (hSsub hz)
    rw [show M neg (l+k) A=modeWithOrigin (G (l+k)) (S neg (l+k) A) neg A by simp [M,hA]]
    change AnalyticAt ℂ (fun w => (if A=1 then G (l+k) w else 0)+8*Angular.kernelSign neg^A*S neg (l+k) A w) z
    by_cases H : A=1
    · simp only [ite_eq_left H]
      exact hGs.add (analyticAt_const.mul hSs)
    · simp only [ite_eq_right H]
      exact analyticAt_const.add (analyticAt_const.mul hSs)
  refine ⟨Y,lt_min hYs hYo,κ,lt_min hκs hκo,M,hM,?_,?_⟩
  · intro j
    obtain ⟨D,hD,Hs⟩ := hs l hl j
    obtain ⟨C,hC,Ho⟩ := hg j
    refine ⟨9*max C D,mul_pos (by norm_num) (hC.trans_le (le_max_left _ _)),?_⟩
    intro k A hA neg z hz
    let N := l+k
    let s := (j:ℝ)-shellExponent N l
    have Hk (q : ℝ) (hq : κ≤q) : Real.exp (-q*(N:ℝ)^2)≤Real.exp (-κ*(N:ℝ)^2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hq) (sq_nonneg _))
    have hs' := (Hs k A hA neg).2.2 z (hSsub hz)
    have ht : Real.exp (-α*(A:ℝ)*z.im)≤1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (Nat.cast_nonneg A)) hz.2.1)
    have hr : ‖iteratedDeriv j (S neg N A) z‖≤D^N/(N.factorial:ℝ)*Real.exp (-κ*(N:ℝ)^2)*(A:ℝ)^s :=
      (hs'.trans (mul_le_of_le_one_right (by positivity) ht)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Hk _ (min_le_left _ _)) (by positivity)) (by positivity))
    have hgo := (Ho N (by dsimp[N]; omega) z (hGsub hz)).trans
      (mul_le_mul_of_nonneg_left (Hk _ (min_le_right _ _)) (by positivity))
    simpa only [M,ite_eq_right hA.ne'] using
      mode_with_origin_bound hC hD (N:=N) (by dsimp[N]; omega) j s neg ((hG N (by dsimp[N]; omega)).1 z (hGsub hz))
        ((Hs k A hA neg).1 z (hSsub hz)) hgo hr
  · intro k neg z hz
    let N:=l+k
    have hslit : z∈ISO.slitEnergySet := Or.inl (show 0<z.im from hz.2).ne'
    have hg0 := (hG N (by dsimp[N]; omega)).2 ⟨hGsub hz.1,hz.2⟩
    have hgS (A : ℕ) (hA : 0<A) := ((hs0 k A hA neg).2.1 z ⟨hSsub hz.1,hz.2⟩).eq_of_nhds
    have H := all_signed_square_shells hslit neg (n:=N) (by dsimp[N];omega)
    have ho : HasSum (fun A : ℕ => if A=0 then G N z else 0) (G N z) :=
      hasSum_ite_eq 0 _
    have h := ho.add H
    rw [hg0,add_sub_cancel] at h
    apply h.congr_fun
    intro A
    have hZ : G (l+k) z=ISO.siteCoefficient (l+k) 0 0 z:=hg0
    dsimp only [N] at *
    by_cases hA : A=0
    · subst A
      simp [M,modeWithOrigin,hgS 1 (by decide),hZ]
    · simp [M,modeWithOrigin,hA,hgS (A+1) (Nat.succ_pos A)]

theorem reflected_analytic {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f (reflectedEnergy z)) :
    AnalyticAt ℂ (fun u => conj (f (reflectedEnergy u))) z := by
  have hcont : Continuous reflectedEnergy := by unfold reflectedEnergy; fun_prop
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [hcont.continuousAt.tendsto.eventually (Complex.analyticAt_iff_eventually_differentiableAt.mp h)] with w hw
  change DifferentiableAt ℂ ((conj ∘ f ∘ conj) ∘ (fun t : ℂ => -t)) w
  apply DifferentiableAt.comp w _ differentiableAt_id.neg
  apply differentiableAt_conj_conj_iff.mpr
  simpa [reflectedEnergy] using hw

theorem mirror_strip {a b Y : ℝ} {z : ℂ} (hz : z∈Collar.strip a b Y) :
    reflectedEnergy z∈Collar.strip (-b) (-a) Y := by
  change (-conj z).re∈Icc (-b) (-a) ∧ (-conj z).im∈Icc 0 Y
  simp only [Complex.neg_re,Complex.conj_re,Complex.neg_im,Complex.conj_im,neg_neg]
  exact ⟨⟨neg_le_neg hz.1.2,neg_le_neg hz.1.1⟩,hz.2⟩

theorem actual_square_modes {a b : ℝ} (hI : (0<a ∧ b<2) ∨ (-2<a ∧ b<0)) (l : ℕ) (hl : 0<l) :
    ∃ Y>0,∃ κ>0,∃ M : Bool → ℕ → ℕ → ℂ → ℂ,
      (∀ k A neg,AnalyticOnNhd ℂ (M neg (l+k) A) (Collar.strip a b Y)) ∧
      (∀ j : ℕ,∃ D>0,∀ k A : ℕ,0<A → ∀ neg : Bool,∀ z∈Collar.strip a b Y,
        ‖iteratedDeriv j (M neg (l+k) A) z‖≤D^(l+k)/((l+k).factorial:ℝ)*Real.exp (-κ*(((l+k:ℕ):ℝ))^2)*
          (A:ℝ)^((j:ℝ)-shellExponent (l+k) l)) ∧
      ∀ k neg z,z∈Collar.inside a b Y →
        HasSum (fun A : ℕ => M neg (l+k) (A+1) z) (Angular.signedIsotropicCoefficient (l+k) neg z) := by
  rcases hI with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact positive_square_modes ha hb l hl
  obtain ⟨Y,hY,κ,hκ,M,hM,hD,hs⟩ := positive_square_modes (a:=-b) (b:=-a) (by linarith) (by linarith) l hl
  let G := fun neg n A z => (-1:ℂ)^n*conj (M (reflectedMomentum n neg) n A (reflectedEnergy z))
  refine ⟨Y,hY,κ,hκ,G,?_,?_,?_⟩
  · intro k A neg z hz
    exact analyticAt_const.mul (reflected_analytic (hM k A _ _ (mirror_strip hz)))
  · intro j
    obtain ⟨D,hD,H⟩ := hD j
    refine ⟨D,hD,?_⟩
    intro k A hA neg z hz
    simpa only [G,iteratedDeriv_const_mul_field,reflected_energy_jet,norm_mul,norm_pow,norm_neg,norm_one,
      one_pow,one_mul,Complex.norm_conj] using H k A hA (reflectedMomentum (l+k) neg) _ (mirror_strip hz)
  · intro k neg z hz
    have hu : reflectedEnergy z∈Collar.inside (-b) (-a) Y :=
      ⟨mirror_strip hz.1,by simpa [reflectedEnergy] using hz.2⟩
    have H := (Complex.hasSum_conj'.mpr (hs k (reflectedMomentum (l+k) neg) _ hu)).mul_left ((-1:ℂ)^(l+k))
    rw [both_particle_upper_reflection hz.2]
    exact H

end
end LinIsing.UISDC.EqualRatio

/-! UISDC Theorem 6.1, 1407–1428 and 1567–1578. The field of modes
below is manufactured from the measured, normalized square annuli.
Uniform convergence uses the original N-index on the whole closed
collar. Interior derivative identities hold at both vertical endpoints. -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Set Filter Complex Metric Summation
open _root_.BoundaryJets.Tails
open IsingManuscript.UISDC
open scoped Topology BigOperators
set_option maxHeartbeats 1600000

theorem shell_transfer_exponent (m k : ℕ) :
    shellExponent (m+k+1) (m+1)=transferExponent (m+k) (m+1) := by
  unfold shellExponent transferExponent
  rw [Nat.cast_choose_two]
  push_cast
  ring

theorem outside_first_count {n N : ℕ} (hN : N<n) (r : Option Bool) : Collar.keep r n N=false := by
  simp [Collar.keep,Nat.not_le_of_gt hN]

theorem mode_weight_summable {C κ : ℝ} (hC : 0<C) (hκ : 0<κ) :
    Summable (fun N : ℕ => C^N/(N.factorial:ℝ)*Real.exp (-κ*(N:ℝ)^2)) := by
  apply (Real.summable_pow_div_factorial C).of_nonneg_of_le (fun _ => by positivity)
  intro N
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (sq_nonneg _)))

theorem zero_prefix_shift {u : ℕ → ℂ} {n : ℕ} (hu : Summable u) (h0 : ∀ i<n,u i=0) :
    HasSum u (∑' r : ℕ,u (r+n)) := by
  apply (hasSum_nat_add_iff' n).mp
  rw [Finset.sum_eq_zero (fun i hi => h0 i (Finset.mem_range.mp hi)),sub_zero]
  exact ((summable_nat_add_iff n).mpr hu).hasSum

theorem selected_particle_jet {m : ℕ} {W : Set ℂ} (d : ShellCollarData m W)
    (p : ℕ → Prop) [DecidablePred p] (k j : ℕ) (z : ℂ) :
    (d.selected p).particleJet k j z=if p (m+k+1) then d.particleJet k j z else 0 := by
  by_cases hk : p (m+k+1) <;>
    simp [ShellCollarData.particleJet,ShellCollarData.selected,hk]

theorem particle_filter_uniform {m : ℕ} {W : Set ℂ} (d : ShellCollarData m W)
    (hm : 1≤m) (r : Option Bool) (j : ℕ) (hj : 2*j<(m+1)^2-3) :
    Collar.uniformSeries
      (fun N z => if Collar.keep r (m+1) N then d.particleJet (N-(m+1)) j z else 0)
      ((d.selected (fun N => Collar.keep r (m+1) N=true)).boundaryJet j) W := by
  classical
  obtain ⟨C,hC,hb⟩ := d.particleJet_uniform_gaussian hm hj
  let u := fun N z => if Collar.keep r (m+1) N then d.particleJet (N-(m+1)) j z else 0
  let s := fun z => (d.selected (fun N => Collar.keep r (m+1) N=true)).boundaryJet j z
  let V := fun N : ℕ => C^N/(N.factorial:ℝ)*Real.exp (-d.kappa*(N:ℝ)^2)
  have hV : Summable V := mode_weight_summable hC d.kappa_pos
  have hu (N : ℕ) (z : ℂ) (hz : z∈W) : ‖u N z‖≤V N := by
    by_cases hk : Collar.keep r (m+1) N=true
    · have hN : m+1≤N := by by_contra! h;rw [outside_first_count h] at hk;contradiction
      have H := hb (N-(m+1)) z hz
      simpa only [u,ite_eq_left hk,show m+(N-(m+1))+1=N by omega,V] using H
    · simp only [u,ite_eq_right hk,norm_zero]
      dsimp [V];positivity
  have H (z : ℂ) (hz : z∈W) : HasSum (fun N : ℕ => u N z) (s z) := by
    have hs := zero_prefix_shift (n:=m+1) (hV.of_norm_bounded (fun N => hu N z hz))
      (fun i hi => by simp [u,outside_first_count hi])
    convert hs using 1
    change (∑' k : ℕ,(d.selected (fun N => Collar.keep r (m+1) N=true)).particleJet k j z)=_
    apply tsum_congr
    intro k
    rw [selected_particle_jet]
    simp [u,show k+(m+1)=m+k+1 by omega]
  refine ⟨H,(tendstoUniformlyOn_tsum_nat hV hu).congr_right (fun z hz => (H z hz).tsum_eq)⟩

theorem full_budget_moduli {m : ℕ} {W : Set ℂ} (d : ShellCollarData m W) (hm : 1≤m)
    (hW : Convex ℝ W) {U : Set ℂ} (hU : U⊆W) :
    Collar.modulusOn (fun z (_ : Unit) => d.boundaryJet (highestTailDerivative (m+1)) z)
      U univ (Collar.edgeModulus (m+1)) ∧ ∀ j<highestTailDerivative (m+1),
      Collar.modulusOn (fun z (_ : Unit) => d.boundaryJet j z) U univ id := by
  have horders : highestTailDerivative (m+1)=maxTailOrder (m+1):=rfl
  rw [horders]
  constructor
  · by_cases he : Even (m+1)
    · obtain ⟨C,hC,h⟩ := d.boundaryJet_sqrt_modulus hm he hW
      refine ⟨C+1,by linarith,1,zero_lt_one,?_⟩
      intro _ _ z hz w hw hne hd
      rw [dist_eq_norm] at hd ⊢
      have H:=h w (hU hw) z (hU hz) (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hd.le
      simpa only [Collar.edgeModulus,ite_eq_left he] using H.trans (mul_le_mul_of_nonneg_right
        (by linarith : C≤C+1) (Real.sqrt_nonneg _))
    · obtain ⟨C,hC,h⟩ := d.boundaryJet_log_modulus hm (Nat.not_even_iff_odd.mp he) hW
      refine ⟨C+1,by linarith,1,zero_lt_one,?_⟩
      intro _ _ z hz w hw hne hd
      rw [dist_eq_norm] at hd ⊢
      have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hl : 0≤Real.log (Real.exp 1/‖z-w‖) :=
        Real.log_nonneg ((one_le_div hpos).mpr (hd.le.trans (Real.one_le_exp (by norm_num))))
      have H:=h w (hU hw) z (hU hz) hpos hd.le
      rw [mul_assoc] at H
      rw [Collar.edgeModulus,ite_eq_right he]
      exact H.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hpos.le hl))
  · intro j hj
    obtain ⟨C,hC,h⟩:=d.lower_boundaryJet_lipschitz hm (show j<maxTailOrder (m+1) from hj) hW
    refine ⟨C+1,by linarith,1,zero_lt_one,?_⟩
    intro _ _ z hz w hw _ _
    rw [dist_eq_norm]
    exact (h w (hU hw) z (hU hz)).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem manuscript_isotropic_budget : Collar.isotropicBudgetTarget := by
  classical
  intro a b hab hI n hn
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  have hm : 1≤m := by omega
  obtain ⟨A,B,hA,hB,hpos⟩ : ∃ A B : ℝ,A<a ∧ b<B ∧ ((0<A ∧ B<2) ∨ (-2<A ∧ B<0)) := by
    rcases hI with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact ⟨a/2,(2+b)/2,by linarith,by linarith,Or.inl ⟨by linarith,by linarith⟩⟩
    · exact ⟨(-2+a)/2,b/2,by linarith,by linarith,Or.inr ⟨by linarith,by linarith⟩⟩
  obtain ⟨Y,hY,κ,hκ,M,hM,hD,H⟩:=actual_square_modes hpos (m+1) (by omega)
  let W:=Collar.strip A B Y
  let V:=Collar.strip a b (Y/2)
  have hsub : V⊆W := strip_mono hA.le hB.le (half_lt_self hY).le
  have hnhd (z : ℂ) (hz : z∈Collar.inside a b (Y/2)) := smaller_inside_nhds hA hB (half_lt_self hY) hz
  have hinner (z : ℂ) (hz : z∈Collar.inside a b (Y/2)) : z∈interior W :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hnhd z hz) inter_subset_left)
  refine ⟨Y/2,half_pos hY,κ,hκ,?_⟩
  intro neg
  let d : ShellCollarData m W := {
    kappa := κ
    kappa_pos := hκ
    coefficient := fun k A => M neg (m+k+1) A
    coefficient_analytic := fun k A z hz => by
      simpa only [show m+1+k=m+k+1 by omega] using hM k A neg z hz
    exists_uniform_derivative_bound := by
      intro j
      obtain ⟨D,hD,H⟩:=hD j
      refine ⟨D,hD,?_⟩
      intro k A hpos z hz
      simpa only [show m+1+k=m+k+1 by omega,shell_transfer_exponent] using H k A hpos neg z hz }
  let D := fun N j => d.particleJet (N-(m+1)) j
  have hparticle (k : ℕ) (z : ℂ) (hz : z∈Collar.inside A B Y) :
      d.particleSum k z=Angular.signedIsotropicCoefficient (m+k+1) neg z := by
    simpa only [d,ShellCollarData.particleSum,show m+1+k=m+k+1 by omega] using (H k neg z hz).tsum_eq
  refine ⟨D,?_,?_⟩
  · intro j hj
    have hj' := (highestTailDerivative_spec hn).mpr hj
    obtain ⟨C,hC,hb⟩ := d.particleJet_uniform_gaussian hm hj'
    refine ⟨C,hC,?_⟩
    intro N hN
    let k:=N-(m+1)
    have hNk : m+k+1=N := by dsimp[k];omega
    refine ⟨(d.particleJet_continuousOn hm hj' k).mono hsub,?_,?_⟩
    · intro z hz
      have he : d.particleSum k=ᶠ[𝓝 z] Angular.signedIsotropicCoefficient N neg :=
        Filter.eventually_of_mem (hnhd z hz) (fun w hw => by simpa only [hNk] using hparticle k w hw)
      exact (d.particleSum_iteratedDeriv hm k (hinner z hz) j).symm.trans (he.iteratedDeriv_eq j)
    · intro z hz
      simpa only [hNk] using hb k z (hsub hz)
  · intro r
    let q:=d.selected (fun N => Collar.keep r (m+1) N=true)
    have hU (j : ℕ) (hj : j≤highestTailDerivative (m+1)) :=
      particle_filter_uniform d hm r j ((highestTailDerivative_spec hn).mpr hj)
    have hs (z : ℂ) (hz : z∈Collar.inside A B Y) :
        q.fullSum z=Collar.tail r (m+1) (fun N => Angular.signedIsotropicCoefficient N neg) z := by
      rw [←q.boundaryJet_zero]
      rw [←((hU 0 (Nat.zero_le _)).1 z hz.1).tsum_eq]
      apply tsum_congr
      intro N
      by_cases h : Collar.keep r (m+1) N=true
      · have hN : m+1≤N := by by_contra! ht;rw [outside_first_count ht] at h;contradiction
        have he:=hparticle (N-(m+1)) z hz
        change (if Collar.keep r (m+1) N then d.particleSum (N-(m+1)) z else 0)=_
        simpa only [ite_eq_left h,show m+(N-(m+1))+1=N by omega] using he
      · simp only [ite_eq_right h]
    refine ⟨q.boundaryJet,?_,?_⟩
    · intro j hj
      have hT := hU j hj
      refine ⟨(q.boundaryJet_continuousOn hm ((highestTailDerivative_spec hn).mpr hj)).mono hsub,?_,
        ⟨fun z hz => hT.1 z (hsub hz),hT.2.mono hsub⟩⟩
      intro z hz
      have he : q.fullSum=ᶠ[𝓝 z] Collar.tail r (m+1) (fun N => Angular.signedIsotropicCoefficient N neg) :=
        Filter.eventually_of_mem (hnhd z hz) (fun w hw => hs w hw)
      exact (q.fullSum_iteratedDeriv hm (hinner z hz) j).symm.trans (he.iteratedDeriv_eq j)
    · intro a' b' y' ha' _ hb' _ hy'
      exact full_budget_moduli q hm (strip_convex _ _ _) ((strip_mono ha'.le hb'.le hy'.le).trans hsub)
end
end LinIsing.UISDC.EqualRatio

