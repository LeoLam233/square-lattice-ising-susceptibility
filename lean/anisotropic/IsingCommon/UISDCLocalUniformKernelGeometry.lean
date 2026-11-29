import IsingCommon.UISDCLocalUniformRoughPoles
import IsingCommon.UISDCLocalUniformRoughDensity
import IsingCommon.UISDCLocalResonantSplit
import IsingCommon.UISDCLocalBorelPoleKernel

/-! Family-uniform common zero of the two original Rouché constructions,
the physical regular coth part and the measure-theoretic local chart. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators Interval

theorem uniform_rough_value {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ r>0,∃ L>0,∀ η∈parameterSet F,∀ z∈ball (0:ℂ × ℂ) r,
      AnalyticAt ℂ (roughScalar F η) z ∧ ‖roughScalar F η z-(phase F:ℂ)*I‖≤L*‖z‖ := by
  obtain ⟨R,hR,M,hM,_,_,H⟩ := physical_uniform_rough_scalar hF
  refine ⟨min R 1,lt_min hR zero_lt_one,2*M,mul_pos (by norm_num) hM,?_⟩
  intro η hη z hz
  let g := roughScalar F η
  let D := fderiv ℂ g (0,0)
  obtain ⟨_,hD,hA,_,hquad⟩ := H η hη
  have hzR := ball_subset_ball (min_le_left R 1) hz
  have h₁ := (mem_ball_zero_iff.mp hz).le.trans (min_le_right _ _)
  refine ⟨(hA z hzR).1,?_⟩
  have hq := hquad 0 (mem_ball_self hR) z hzR
  change ‖g z-g 0-D (z-0)‖≤M*‖z-0‖^2 at hq
  rw [sub_zero] at hq
  have hs := norm_add_le (g z-g 0-D z) (D z)
  rw [sub_add_cancel] at hs
  have hDx := (D.le_opNorm z).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have hsq : ‖z‖^2≤‖z‖ := by nlinarith only [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr h₁)]
  change ‖g z-(phase F:ℂ)*I‖≤_
  rw [←show g (0:ℂ × ℂ)=(phase F:ℂ)*I from rough_scalar_diagonal hF η 0]
  exact (hs.trans (add_le_add hq hDx)).trans (by nlinarith only [mul_le_mul_of_nonneg_left hsq hM.le])

theorem uniform_small_angle_germ {s : ℕ} {F : Family s} (hF : Admissible F) {u : ℝ} (hu : 0<u) :
    ∃ r>0,∀ η∈parameterSet F,∀ p∈ball (0:ℂ × ℂ) r,
      AnalyticAt ℂ (physicalScalar F η) p ∧ physicalScalar F η p∈ball ((phase F:ℂ)*I) u := by
  obtain ⟨R,hR,L,hL,H⟩ := uniform_rough_value hF
  let f := fun p : ℂ × ℂ=>(p.1,1-Complex.cos p.2)
  have f₀ : f 0=0 := by simp [f]
  have hf (p : ℂ × ℂ) : AnalyticAt ℂ f p := analyticAt_fst.prod (analyticAt_const.sub (Complex.analyticAt_cos.comp analyticAt_snd))
  have he (η : Fin s→ℂ) : physicalScalar F η=(roughScalar F η) ∘ f := by
    funext z
    dsimp only [physicalScalar,roughScalar,edgeDispersion,edgeSpectral,Function.comp_apply,f]
    congr 3
    ring
  have hnear : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [f₀] using (hf 0).continuousAt.tendsto
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (hnear.eventually (ball_mem_nhds (0:ℂ × ℂ) (lt_min hR (div_pos hu hL))))
  refine ⟨r,hr,?_⟩
  intro η hη p hp
  have hsmall := hball hp
  have hin := ball_subset_ball (min_le_left R (u/L)) hsmall
  obtain ⟨ha,hv⟩ := H η hη _ hin
  rw [he]
  refine ⟨ha.comp (hf p),?_⟩
  apply mem_ball.mpr
  rw [dist_eq_norm]
  have hb := (lt_div_iff₀ hL).mp ((mem_ball_zero_iff.mp hsmall).trans_le (min_le_right _ _))
  exact hv.trans_lt (by linarith only [hb,mul_comm (‖f p‖) L])

theorem uniform_slope_upper {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ A>0,∀ η∈parameterSet F,‖fderiv ℂ (roughScalar F η) (0,0) (1,0)‖≤A := by
  obtain ⟨_,_,M,hM,_,_,H⟩ := physical_uniform_rough_scalar hF
  refine ⟨M,hM,?_⟩
  intro η hη
  let D := fderiv ℂ (roughScalar F η) (0,0)
  have he : ‖D (1,0)‖≤‖D‖ := by simpa [Prod.norm_def] using D.le_opNorm ((1,0):ℂ × ℂ)
  exact he.trans (H η hη).2.1


theorem uniform_rough_factor {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ r>0,∃ σ>0,∃ K>0,∃ c>0,∀ η∈parameterSet F,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,
      let S := ∑ i,q i^2
      let G := fun t : ℂ => edgeGamma (phase F) (fun z => F.chart z η) t (fun i => (q i:ℂ))
      0<S → S<σ → ∃ T∈ball (0:ℂ) (K*S/(n:ℝ)),T∈ball (0:ℂ) r ∧
        (∀ z∈closedBall 0 r,G z=(n:ℂ)*((phase F:ℂ)*I) → z=T) ∧
        ∃ A : ℂ→ℂ,AnalyticOnNhd ℂ A (ball 0 r) ∧ (∀ z∈closedBall 0 r,c≤‖A z‖) ∧
        (∀ z,G z-(n:ℂ)*((phase F:ℂ)*I)=(n:ℂ)*(z-T)*A z) ∧ deriv G T=(n:ℂ)*A T := by
  obtain ⟨r,hr,σ,hσ,K,hK,a₀,ha₀,H⟩ := uniform_rough_rouche_circle hF
  refine ⟨r,hr,σ,hσ,K,hK,a₀/2,half_pos ha₀,?_⟩
  intro η hη
  let a := fderiv ℂ (roughScalar F η) (0,0) (1,0)
  obtain ⟨hla,hh⟩ := H η hη
  change a₀≤‖a‖ at hla
  intro n hn q
  let f := smallAngleField F η q
  let G := fun z : ℂ => edgeGamma (phase F) (fun t => F.chart t η) z (fun i => (q i:ℂ))
  have he : G=fun z => (n:ℂ)*f z+(n:ℂ)*((phase F:ℂ)*I) := small_angle_gamma F η q hn
  have hN : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  dsimp only
  intro hS hcut
  obtain ⟨hR,hf,hb,_,T,hT,hzero,_,hu⟩ := hh n hn q hS hcut
  change f T=0 at hzero
  have hT' := ball_subset_ball hR.le hT
  obtain ⟨hA,hAb⟩ := divided_derivative_margin hf hb hT'
  refine ⟨T,hT,hT',?_,dslope f T,hA,?_,?_,?_⟩
  · intro z hz h
    apply hu z hz
    change G z=_ at h
    rw [he] at h
    have hv : (n:ℂ)*f z=0 := by linear_combination h
    exact (mul_eq_zero.mp hv).resolve_left hN
  · intro z hz
    have hh := hAb z hz
    have ht := norm_sub_norm_le a (dslope f T z)
    rw [norm_sub_rev a] at ht
    linarith only [ht,hh,hla]
  · intro z
    change G z-_=_
    rw [he,add_sub_cancel_right,mul_assoc,show (z-T)*dslope f T z=f z-f T from sub_smul_dslope f T z,hzero,sub_zero]
  · change deriv G T=_
    rw [he,dslope_same]
    have hd := (hf T (ball_subset_closedBall hT')).differentiableAt.hasDerivAt.const_mul (n:ℂ)
    exact (hd.add_const ((n:ℂ)*((phase F:ℂ)*I))).deriv

theorem uniform_canonical_rough_pole {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ r>0,∃ σ₀>0,∃ K>0,∃ c>0,∀ η∈parameterSet F,∀ σ : ℝ,σ≤σ₀ → ∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,
      let S := ∑ i,q i^2
      let G := fun t : ℂ => edgeGamma (phase F) (fun z => F.chart z η) t (fun i => (q i:ℂ))
      let b := (n:ℂ)*((phase F:ℂ)*I)
      0<S → S<σ → ∃ T∈ball (0:ℂ) r,G T=b ∧ T≠0 ∧
        (1-K*σ)*S/(2*(n:ℝ))≤‖T‖ ∧ ‖T‖≤K*S/(n:ℝ) ∧
        (∀ z∈closedBall 0 r,G z=b → z=T) ∧
        ∃ A : ℂ→ℂ,AnalyticOnNhd ℂ A (ball 0 r) ∧ (∀ z∈closedBall 0 r,c≤‖A z‖) ∧
          (∀ z,G z-b=(n:ℂ)*(z-T)*A z) ∧ deriv G T=(n:ℂ)*A T := by
  obtain ⟨r,hr,σ₁,hσ₁,_,_,c,hc,hZ⟩ := uniform_rough_factor hF
  obtain ⟨_,_,σ₂,hσ₂,K,hK,_,_,hP⟩ := uniform_physical_rough_pole_size hF
  let σ₀ := min σ₁ (min σ₂ (r/K))
  have hσ₀ : 0<σ₀ := lt_min hσ₁ (lt_min hσ₂ (div_pos hr hK))
  refine ⟨r,hr,σ₀,hσ₀,K,hK,c,hc,?_⟩
  intro η hη σ hcut n hn q
  let S := ∑ i,q i^2
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  dsimp only
  intro hS hsmall
  obtain ⟨T,_,hT,hunique,A,ha,hb,he,hd⟩ := hZ η hη n hn q hS (hsmall.trans_le (hcut.trans (min_le_left _ _)))
  obtain ⟨U,_,hU,hu₁,hu₂,_,hu₃,_⟩ := hP η hη σ (hcut.trans ((min_le_right _ _).trans (min_le_left _ _))) n hn q hsmall
  have hKu : K*S<r := by
    rw [mul_comm]
    exact (lt_div_iff₀ hK).mp (hsmall.trans_le (hcut.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hUf : U∈ball (0:ℂ) r := by
    rw [mem_ball,dist_zero_right]
    exact hu₂.trans_lt ((div_le_self (mul_nonneg hK.le hS.le) hN).trans_lt hKu)
  obtain rfl := hunique U (ball_subset_closedBall hUf) hU
  exact ⟨U,hT,hU,hu₃ hS,hu₁,hu₂,hunique,A,ha,hb,he,hd⟩

theorem uniform_small_dispersion_norm {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ r>0,∃ σ>0,∃ C>0,∀ η∈parameterSet F,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,
      let S := ∑ i,q i^2
      let G := fun z : ℂ => edgeGamma (phase F) (fun t => F.chart t η) z (fun i => (q i:ℂ))
      S<σ → AnalyticOnNhd ℂ G (closedBall 0 r) ∧ ∀ t∈closedBall 0 r,
        ‖G t+latticePhase F n‖≤C*(S+(n:ℝ)*‖t‖) := by
  obtain ⟨r,hr,σ,hσ,B,hB,_,_,H⟩ := uniform_rough_field_tube hF
  obtain ⟨A,hA,H₁⟩ := uniform_slope_upper hF
  let C := B+2*A
  have hc : 0<C := add_pos_of_pos_of_nonneg hB (by positivity)
  refine ⟨r,hr,σ,hσ,C,hc,?_⟩
  intro η hη n hn q
  let a := fderiv ℂ (roughScalar F η) (0,0) (1,0)
  obtain ⟨_,hh⟩ := H η hη
  have hA' : ‖a‖≤A := H₁ η hη
  let S := ∑ i,q i^2
  let f := smallAngleField F η q
  let G := fun z : ℂ => edgeGamma (phase F) (fun t => F.chart t η) z (fun i => (q i:ℂ))
  have hs₀ : 0≤S := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  dsimp only
  intro hcut
  obtain ⟨hf,hD,h₀⟩ := hh n hn q hcut
  have he : G=fun z => (n:ℂ)*f z+(n:ℂ)*((phase F:ℂ)*I) := small_angle_gamma F η q hn
  refine ⟨?_,?_⟩
  · change AnalyticOnNhd ℂ G _
    rw [he]
    exact fun z hz => (analyticAt_const.mul (hf z hz)).add analyticAt_const
  · intro z hz
    have h := derivative_increment_bound hf hD (mem_closedBall_self hr.le) hz
    change ‖f z-f 0-a*(z-0)‖≤‖a‖/2*‖z-0‖ at h
    rw [sub_zero] at h
    have htr := norm_add_le (f z-f 0-a*z) (a*z)
    rw [sub_add_cancel,norm_mul] at htr
    have hz' := norm_add_le (f z-f 0) (f 0)
    rw [sub_add_cancel] at hz'
    change ‖G z+latticePhase F n‖≤_
    rw [he,latticePhase,add_neg_cancel_right,norm_mul,Complex.norm_natCast]
    have h₁ : (n:ℝ)*‖f 0‖≤B*S := by rw [mul_comm];exact (le_div_iff₀ hp).mp h₀
    have h₂ : ‖f z‖≤‖f 0‖+2*‖a‖*‖z‖ := by nlinarith only [h,htr,hz',mul_nonneg (norm_nonneg a) (norm_nonneg z)]
    dsimp only [C]
    nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ hp.le,mul_nonneg hA.le hs₀,
      mul_le_mul_of_nonneg_right hA' (mul_nonneg hp.le (norm_nonneg z)),
      mul_nonneg hB.le (mul_nonneg hp.le (norm_nonneg z))]

theorem uniform_small_field_disk {s : ℕ} {F : Family s} (hF : Admissible F)
    {d : ℝ} (hd : 0<d) :
    ∃ a>0,∃ σ>0,∀ η∈parameterSet F,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,(∑ i,q i^2)<σ →
      let G := fun z : ℂ => edgeGamma (phase F) (fun t => F.chart t η) z (fun i => (q i:ℂ))
      AnalyticOnNhd ℂ G (closedBall 0 (a/(n:ℝ))) ∧ ∀ t∈closedBall 0 (a/(n:ℝ)),
        ‖G t+latticePhase F n‖≤d := by
  obtain ⟨r,hr,σ,hσ,C,hC,h⟩ := uniform_small_dispersion_norm hF
  let v := d/(2*C)
  have hv : 0<v := div_pos hd (by positivity)
  refine ⟨min r v,lt_min hr hv,min σ v,lt_min hσ hv,?_⟩
  intro η hη n hn q hcut
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hpos := zero_lt_one.trans_le hn'
  have ha := (div_le_self (lt_min hr hv).le hn').trans (min_le_left r v)
  obtain ⟨hG,hGb⟩ := h η hη n hn q (hcut.trans_le (min_le_left _ _))
  refine ⟨hG.mono (closedBall_subset_closedBall ha),?_⟩
  intro t ht
  have hb := hGb t (closedBall_subset_closedBall ha ht)
  have H := (le_div_iff₀ hpos).mp (mem_closedBall_iff_norm.mp ht)
  rw [sub_zero] at H
  have h₁ := (le_div_iff₀ (show 0<2*C by positivity)).mp (hcut.le.trans (min_le_right _ _))
  have h₂ := (le_div_iff₀ (show 0<2*C by positivity)).mp (H.trans (min_le_right r v))
  exact hb.trans (by linarith only [h₁,h₂])

theorem uniform_nonresonant_kernel {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) :
    ∃ σ>0,∃ a>0,∃ A>0,∃ κ>0,∃ C>0,∀ η∈V,∀ n : ℕ,0<n → ¬F.denominator∣n →
      ∀ q : Fin n→ℝ,(∀ i,|q i|≤Real.pi) → (∑ i,q i^2)<σ →
      let B := fun z => F.chart z η
      let G := fun z => edgeGamma (phase F) B z (fun i => (q i:ℂ))
      let H := fun z => edgeWeight (phase F) B (chosenLog F.logSheet (B z)) z (fun i => (q i:ℂ))
      AnalyticOnNhd ℂ (cothWeight G H) (closedBall 0 (a/(n:ℝ))) ∧
        ∀ z∈closedBall 0 (a/(n:ℝ)),‖cothWeight G H z‖≤C*(A^n*Real.exp (-κ*(n:ℝ)^2)) := by
  obtain ⟨b,hb,hphase⟩ := actual_nonresonant_phase_data hF
  have hne : ∀ᶠ D : ℂ in 𝓝 0,‖exp (-D)-1‖<b/2 := by
    have hc : Continuous (fun D : ℂ => ‖exp (-D)-1‖) := ((Complex.continuous_exp.comp continuous_neg).sub continuous_const).norm
    exact hc.continuousAt.eventually (Iio_mem_nhds (by simp only [neg_zero,Complex.exp_zero,sub_self,norm_zero];exact half_pos hb))
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp hne
  obtain ⟨a,ha,σ,hσ,hg⟩ := uniform_small_field_disk hF (half_pos hd)
  obtain ⟨r,hr,A,hA,κ,hκ,hH⟩ := physical_negative_gaussian hF hV hsub
  let C := 1+4/b
  have hC : 0<C := by dsimp only [C];positivity
  refine ⟨σ,hσ,min a r,lt_min ha hr,A,hA,κ,hκ,C,hC,?_⟩
  intro η hη n hn hdiv q hq hcut
  let B := fun z => F.chart z η
  let G := fun z => edgeGamma (phase F) B z (fun i => (q i:ℂ))
  let H := fun z => edgeWeight (phase F) B (chosenLog F.logSheet (B z)) z (fun i => (q i:ℂ))
  let D := fun z => G z+latticePhase F n
  let u := exp (latticePhase F n)
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  have hp : 0<(n:ℝ) := zero_lt_one.trans_le hN
  have h₁ := closedBall_subset_closedBall (x:=(0:ℂ)) (div_le_div_of_nonneg_right (min_le_left a r) hp.le)
  have h₂ := closedBall_subset_closedBall (x:=(0:ℂ)) ((div_le_self (lt_min ha hr).le hN).trans (min_le_right a r))
  obtain ⟨hga,hgb⟩ := hg η (hsub hη) n hn q hcut
  obtain ⟨hha,hhb⟩ := hH η hη n q hq
  have hX (z : ℂ) : exp (-G z)=u*exp (-D z) := by
    rw [←Complex.exp_add]
    congr 1
    dsimp only [D]
    ring
  have hco (z : ℂ) (hz : z∈closedBall 0 (min a r/(n:ℝ))) :
      1-exp (-G z)≠0 ∧ ‖(1+exp (-G z))/(1-exp (-G z))‖≤C := by
    have hD : D z∈ball 0 d := by rw [mem_ball,dist_zero_right];exact (hgb z (h₁ hz)).trans_lt (half_lt_self hd)
    have h := perturbed_lattice_denominator hb (lattice_phase_unit F n) (hphase n hdiv).2 (hd' hD).le
    rw [←hX z] at h
    exact h.2
  constructor
  · intro z hz
    have he : AnalyticAt ℂ (fun w => exp (-G w)) z := (hga z (h₁ hz)).neg.cexp
    exact ((analyticAt_const.add he).div (analyticAt_const.sub he) (hco z hz).1).mul (hha z (h₂ hz))
  · intro z hz
    change ‖((1+exp (-G z))/(1-exp (-G z)))*H z‖≤_
    rw [norm_mul]
    exact mul_le_mul (hco z hz).2 (hhb z (h₂ hz)) (norm_nonneg _) hC.le

theorem uniform_resonant_kernel_split {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) :
    ∃ σ₀>0,∃ a>0,∃ r>0,∃ K>0,∃ A>0,∃ κ>0,∃ C>0,
      ∀ η∈V,∀ σ∈Ioc (0:ℝ) σ₀,∀ k : ℕ,let n := resonantParticle F.denominator k
      ∀ q : Fin n→ℝ,(∀ i,|q i|≤Real.pi) →
        let S := ∑ i,q i^2
        let B := fun z => F.chart z η
        let G := fun z => edgeGamma (phase F) B z (fun i => (q i:ℂ))
        let H := fun z => edgeWeight (phase F) B (chosenLog F.logSheet (B z)) z (fun i => (q i:ℂ))
        let b := (n:ℂ)*((phase F:ℂ)*I)
        0<S → S<σ → ∃ T∈ball (0:ℂ) r,G T=b ∧ T≠0 ∧ deriv G T≠0 ∧
          (1-K*σ)*S/(2*(n:ℝ))≤‖T‖ ∧ ‖T‖≤K*S/(n:ℝ) ∧ (∀ z∈closedBall 0 r,G z=b → z=T) ∧
          ∃ Hrem : ℂ→ℂ,AnalyticOnNhd ℂ Hrem (closedBall 0 (a/(n:ℝ))) ∧
            (∀ z∈closedBall 0 (a/(n:ℝ)),‖Hrem z‖≤C*(A^n*Real.exp (-κ*(n:ℝ)^2))) ∧
            ∀ z∈closedBall 0 (a/(n:ℝ)),z≠T →
              cothWeight G H z=(2*H T/deriv G T)/(z-T)+Hrem z := by
  obtain ⟨r₁,hr₁,σ₁,hσ₁,K,hK,c,hc,hpole⟩ := uniform_canonical_rough_pole hF
  obtain ⟨r₂,hr₂,A,hA,κ,hκ,hH⟩ := physical_negative_gaussian hF hV hsub
  obtain ⟨d,hd,M,hM,hR,hMb,hcoth⟩ := at_prescribed_coth hF
  obtain ⟨a₀,ha₀,σ₂,hσ₂,hF₀⟩ := uniform_small_field_disk hF hd
  let r := min r₁ r₂/2
  have hr : 0<r := half_pos (lt_min hr₁ hr₂)
  have hrA : r<r₁ := (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left _ _)
  have hrH : r≤r₂ := (half_le_self (lt_min hr₁ hr₂).le).trans (min_le_right _ _)
  let σ₀ := min σ₁ (min σ₂ (r/(4*K)))
  let a := min a₀ (r/4)
  let C := M+(2/c)/(r/2)
  have hσ₀ : 0<σ₀ := lt_min hσ₁ (lt_min hσ₂ (by positivity))
  have ha : 0<a := lt_min ha₀ (by positivity)
  have hC : 0<C := by dsimp only [C];positivity
  refine ⟨σ₀,hσ₀,a,ha,r₁,hr₁,K,hK,A,hA,κ,hκ,C,hC,?_⟩
  intro η hη σ hσ k
  let n := resonantParticle F.denominator k
  have hden := hF.1
  have hn : 0<n := by dsimp [n,resonantParticle];exact Nat.mul_pos (by omega) (by omega)
  have hN : 1≤(n:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hN
  have hN' : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  dsimp only
  intro q hq
  let S := ∑ i,q i^2
  let B := fun z => F.chart z η
  let G := fun z => edgeGamma (phase F) B z (fun i => (q i:ℂ))
  let H := fun z => edgeWeight (phase F) B (chosenLog F.logSheet (B z)) z (fun i => (q i:ℂ))
  let b := (n:ℂ)*((phase F:ℂ)*I)
  let D := fun z => G z-b
  let E := A^n*Real.exp (-κ*(n:ℝ)^2)
  have hE : 0≤E := by dsimp only [E];positivity
  intro hS hs
  obtain ⟨T,hT,hG₀,hT',hlo,hhi,huniq,P,hP,hPb,hfac,hder⟩ := hpole η (hsub hη) σ (hσ.2.trans (min_le_left _ _)) n hn q hS hs
  have hsmall : K*S<r/4 := by
    have H := (lt_div_iff₀ (show 0<4*K by positivity)).mp (hs.trans_le (hσ.2.trans ((min_le_right _ _).trans (min_le_right _ _))))
    linarith only [H]
  have hT₂ : T∈ball (0:ℂ) (r/2) := by
    rw [mem_ball,dist_zero_right]
    exact hhi.trans_lt (((div_le_self (mul_nonneg hK.le hS.le) hN).trans_lt hsmall).trans (by linarith only [hr]))
  have hi : closedBall (0:ℂ) r⊆ball 0 r₁ := closedBall_subset_ball hrA
  have hPc : AnalyticOnNhd ℂ P (closedBall (0:ℂ) r) := hP.mono hi
  have hPl (z : ℂ) (hz : z∈closedBall 0 r) := hPb z (ball_subset_closedBall (hi hz))
  obtain ⟨hHol,hBound⟩ := hH η hη n q hq
  have hHc : AnalyticOnNhd ℂ H (closedBall (0:ℂ) r) := hHol.mono (closedBall_subset_closedBall hrH)
  have hHcos (z : ℂ) (hz : z∈closedBall 0 r) : ‖H z‖≤E := hBound z (closedBall_subset_closedBall hrH hz)
  let J := fun z=>H z/P z
  obtain ⟨_,hJd,hJb⟩ := uniform_quotient_difference hr hc hE hHc hPc hHcos hPl hT₂
  have hT₁ : T∈ball (0:ℂ) r := ball_subset_ball (half_le_self hr.le) hT₂
  obtain ⟨_,_,hdiv⟩ := split_moving_pole hn hT₁ (hHc.mono ball_subset_closedBall) (hPc.mono ball_subset_closedBall)
    (fun z hz => norm_pos_iff.mp (hc.trans_le (hPl z (ball_subset_closedBall hz)))) hfac hder
  have hDf : deriv G T≠0 := hder ▸ mul_ne_zero hN' (norm_pos_iff.mp (hc.trans_le (hPb T (ball_subset_closedBall hT))))
  obtain ⟨hG,hDb⟩ := hF₀ η (hsub hη) n hn q (hs.trans_le (hσ.2.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hD₁ : closedBall (0:ℂ) (a/(n:ℝ))⊆closedBall 0 (a₀/(n:ℝ)) := closedBall_subset_closedBall (div_le_div_of_nonneg_right (min_le_left _ _) hp.le)
  have hD₂ : closedBall (0:ℂ) (a/(n:ℝ))⊆ball 0 (r/2) := closedBall_subset_ball
    (((div_le_self ha.le hN).trans (min_le_right _ _)).trans_lt (by linarith only [hr]))
  have hDom {z : ℂ} (hz : z∈closedBall 0 (a/(n:ℝ))) : z∈ball 0 r := ball_subset_ball (half_le_self hr.le) (hD₂ hz)
  have hbd {z : ℂ} (hz : z∈closedBall 0 (a/(n:ℝ))) : D z∈closedBall 0 d :=
    mem_closedBall_iff_norm.mpr (by rw [sub_zero];exact hDb z (hD₁ hz))
  let V := fun z : ℂ => regularCoth (D z)*H z+(2/(n:ℂ))*dslope J T z
  refine ⟨T,hT,hG₀,hT',hDf,hlo,hhi,huniq,V,?_,?_,?_⟩
  · intro z hz
    have hda : AnalyticAt ℂ D z := (hG z (hD₁ hz)).sub analyticAt_const
    exact (((hR _ (hbd hz)).comp_of_eq hda rfl).mul (hHc z (ball_subset_closedBall (hDom hz)))).add
      (analyticAt_const.mul (hJd z (hD₂ hz)))
  · intro z hz
    have hb₁ := hMb _ (hbd hz)
    have hb₂ := hHcos z (ball_subset_closedBall (hDom hz))
    have hb₃ := hJb z (ball_subset_closedBall (hD₂ hz))
    have htwo : ‖2/(n:ℂ)‖≤2 := by rw [norm_div,Complex.norm_two,Complex.norm_natCast];exact div_le_self (by norm_num) hN
    change ‖regularCoth (D z)*H z+2/(n:ℂ)*dslope J T z‖≤C*E
    calc _≤‖regularCoth (D z)*H z‖+‖2/(n:ℂ)*dslope J T z‖ := norm_add_le _ _
         _≤M*E+2*((E/c)/(r/2)) := by rw [norm_mul,norm_mul];exact add_le_add (mul_le_mul hb₁ hb₂ (norm_nonneg _) hM.le) (mul_le_mul htwo hb₃ (norm_nonneg _) (by norm_num))
         _=_ := by dsimp only [C];ring
  · intro z hz hne
    have hdz : D z≠0 := by rw [show D z=(n:ℂ)*(z-T)*P z from hfac z];exact mul_ne_zero (mul_ne_zero hN' (sub_ne_zero.mpr hne)) (norm_pos_iff.mp (hc.trans_le (hPl z (ball_subset_closedBall (hDom hz)))))
    have h₁ := hcoth k (G z) (hbd hz) hdz
    have h₂ := hdiv z (hDom hz) hne
    change (1+exp (-G z))/(1-exp (-G z))*H z=(2*H T/deriv G T)/(z-T)+V z
    rw [h₁]
    change (2/D z+regularCoth (D z))*H z=(2*H T/deriv G T)/(z-T)+(regularCoth (D z)*H z+2/(n:ℂ)*dslope J T z)
    change 2*H z/D z=(2*H T/deriv G T)/(z-T)+2/(n:ℂ)*dslope J T z at h₂
    linear_combination h₂

theorem uniform_field_angular_continuity {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ r>0,∃ σ>0,∀ η∈parameterSet F,∀ n : ℕ,0<n → ∀ q : Fin n→ℝ,(∑ i,q i^2)<σ → ∀ t∈closedBall (0:ℂ) r,
      ContinuousAt (fun u=>smallAngleField F η u t) q := by
  obtain ⟨r,hr,_,_,_,_,H⟩ := scalar_family_rough_box hF
  refine ⟨r/2,half_pos hr,r,hr,?_⟩
  intro η hη n hn q hs t ht
  let g := roughScalar F η
  have hg (p : ℂ × ℂ) (hp : p∈ball (0:ℂ × ℂ) r) := (H η hη).1 p hp
  have ht' : ‖t‖≤r/2 := by simpa only [mem_closedBall,dist_zero_right] using ht
  have hcoord (i : Fin n) : Continuous (fun u : Fin n→ℝ => (angleLoss (u i):ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub (Real.continuous_cos.comp (continuous_apply i)))
  have hpt (i : Fin n) : (t,(angleLoss (q i):ℂ))∈ball ((0:ℂ),(0:ℂ)) r := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (angle_loss_bounds _).1]
    have hq := (loss_moment_bounds hn q).2.2.2.2.2 i
    exact ⟨ht'.trans_lt (half_lt_self hr),hq.trans_lt (by linarith only [hs,hr])⟩
  have he (u : Fin n→ℝ) (i : Fin n) : (meanLoss u:ℂ)+centeredLoss u i=(angleLoss (u i):ℂ) := by unfold centeredLoss;push_cast;ring
  unfold smallAngleField centeredPhaseAverage
  simp_rw [he]
  apply ContinuousAt.div_const
  apply tendsto_finsetSum
  intro i _
  exact (((hg _ (hpt i)).continuousAt.comp (f:=fun u : Fin n→ℝ => (t,(angleLoss (u i):ℂ))) (continuousAt_const.prodMk (hcoord i).continuousAt)).sub continuousAt_const)

theorem uniform_selected_kernel {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) :
    ∃ σ₀>0,∃ a>0,∃ r>0,∃ K>0,∃ A>0,∃ κ>0,∃ C>0,∀ η∈V,∀ σ∈Ioc (0:ℝ) σ₀,∀ k : ℕ,
      let n := resonantParticle F.denominator k
      let T := selectedPole (n:=n) F η r
      ContinuousOn T (smallConfigurations n σ) ∧ ∀ q∈smallConfigurations n σ,
        let G := chartGamma F η q
        let H := chartWeight F η q
        let S := ∑ i,q i^2
        T q∈ball (0:ℂ) r ∧ G (T q)=(n:ℂ)*((phase F:ℂ)*I) ∧ T q≠0 ∧ deriv G (T q)≠0 ∧
          (1-K*σ)*S/(2*(n:ℝ))≤‖T q‖ ∧ ‖T q‖≤K*S/(n:ℝ) ∧
          (∀ z∈closedBall (0:ℂ) r,G z=(n:ℂ)*((phase F:ℂ)*I) → z=T q) ∧
          kernelSplitAt G H (T q) (a/(n:ℝ)) (C*(A^n*Real.exp (-κ*(n:ℝ)^2))) := by
  obtain ⟨σ₁,hσ₁,a,ha,r₁,hr₁,K,hK,A,hA,κ,hκ,C,hC,hsplit⟩ := uniform_resonant_kernel_split hF hV hsub
  obtain ⟨r₂,hr₂,σ₂,hσ₂,_,_,c,hc,HH⟩ := uniform_rough_field_tube hF
  obtain ⟨r₃,hr₃,σ₃,hσ₃,hct⟩ := uniform_field_angular_continuity hF
  let r := min r₁ (min r₂ r₃)
  let σ₀ := min (min σ₁ σ₂) (min σ₃ (min 1 (r/K)))
  have hr : 0<r := lt_min hr₁ (lt_min hr₂ hr₃)
  have hσ₀ : 0<σ₀ := lt_min (lt_min hσ₁ hσ₂) (lt_min hσ₃ (lt_min zero_lt_one (div_pos hr hK)))
  refine ⟨σ₀,hσ₀,a,ha,r,hr,K,hK,A,hA,κ,hκ,C,hC,?_⟩
  intro η hη σ hσ k
  let g := roughScalar F η
  let b := fderiv ℂ g (0,0) (1,0)
  obtain ⟨hlo,hD⟩ := HH η (hsub hη)
  have hb : b≠0 := norm_pos_iff.mp (hc.trans_le hlo)
  let n := resonantParticle F.denominator k
  let T := selectedPole (n:=n) F η r
  let U := smallConfigurations n σ
  have hden := hF.1
  have hn : 0<n := by dsimp [n,resonantParticle];exact Nat.mul_pos (by omega) (by omega)
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  have hσa : σ≤σ₁ := hσ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσb : σ≤σ₂ := hσ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσc : σ≤σ₃ := hσ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσd : σ≤min 1 (r/K) := hσ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hres := hsplit η hη σ ⟨hσ.1,hσa⟩ k
  have hpoint (q : Fin n→ℝ) (hq : q∈U) :
      T q∈ball (0:ℂ) r ∧ chartGamma F η q (T q)=(n:ℂ)*((phase F:ℂ)*I) ∧ T q≠0 ∧ deriv (chartGamma F η q) (T q)≠0 ∧
      (1-K*σ)*(∑ i,q i^2)/(2*(n:ℝ))≤‖T q‖ ∧ ‖T q‖≤K*(∑ i,q i^2)/(n:ℝ) ∧
      (∀ z∈closedBall (0:ℂ) r,chartGamma F η q z=(n:ℂ)*((phase F:ℂ)*I) → z=T q) ∧
      kernelSplitAt (chartGamma F η q) (chartWeight F η q) (T q) (a/(n:ℝ)) (C*(A^n*Real.exp (-κ*(n:ℝ)^2))) := by
    let S := ∑ i,q i^2
    obtain ⟨t,_,ht,hne,hd,hl,hu,huniq,hrest⟩ := hres q (small_configuration_angles (hσd.trans (min_le_left _ _)) hq) hq.1 hq.2
    have ht' : t∈ball (0:ℂ) r := by
      rw [mem_ball,dist_zero_right]
      have hs : S*K<r := (lt_div_iff₀ hK).mp (hq.2.trans_le (hσd.trans (min_le_right _ _)))
      exact hu.trans_lt ((div_le_self (mul_nonneg hK.le hq.1.le) hN).trans_lt (by linarith only [hs,mul_comm S K]))
    have hroot := (chartGamma_target_iff F η hn q t).mp ht
    have hQ (z : ℂ) (hz : z∈closedBall 0 r) (he : chartGamma F η q z=(n:ℂ)*((phase F:ℂ)*I)) : z=t :=
      huniq z (closedBall_subset_closedBall (min_le_left _ _) hz) he
    have hs : T q=t := selectedPole_eq_of_unique F η q (ball_subset_closedBall ht') hroot (fun z hz he=>hQ z hz ((chartGamma_target_iff F η hn q z).mpr he))
    rw [hs]
    exact ⟨ht',ht,hne,hd,hl,hu,hQ,hrest⟩
  refine ⟨?_,hpoint⟩
  apply zero_section_continuous (r:=r) (a:=b) (f:=smallAngleField F η) hb
  · intro q hq
    obtain ⟨ht,hG,_⟩ := hpoint q hq
    exact ⟨ball_subset_closedBall ht,(chartGamma_target_iff F η hn _ _).mp hG⟩
  · intro q hq
    obtain ⟨hf,hb,_⟩ := hD n hn q (hq.2.trans_le hσb)
    have H : closedBall (0:ℂ) r⊆closedBall 0 r₂ := closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _))
    exact ⟨hf.mono H,fun z hz=>hb z (H hz)⟩
  · intro q hq
    have hx := (hpoint q hq).1
    exact (hct η (hsub hη) n hn q (hq.2.trans_le hσc) _ (closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _)) (ball_subset_closedBall hx))).continuousWithinAt

end
end LinIsing.UISDC.Negative
