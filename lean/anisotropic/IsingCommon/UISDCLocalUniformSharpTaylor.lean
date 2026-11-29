import IsingCommon.UISDCLocalUniformAngularJets
import IsingCommon.UISDCLocalUniformSharpPole
import IsingCommon.UISDCLocalSharpPole

/-! All Taylor estimates for the actual moving resonant pole, on a single
physical shape ball independent of all allowed auxiliary parameters. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

set_option maxHeartbeats 1000000 in
theorem common_full_phase_expansion {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧
      ∀ η∈parameterSet F,let g := physicalScalar F η
      ∀ n : ℕ, ∀ τ d t : ℂ, ∀ v : Fin n → ℂ,
        (∑ i, v i) = 0 → (τ, d) ∈ Metric.ball (0, 0) r →
        (t, d) ∈ Metric.ball (0, 0) r →
        (∀ i, (t, d + v i) ∈ Metric.ball (0, 0) r) →
        ‖(∑ i, g (t, d + v i)) - (n : ℂ) * g (τ, d) -
          (n : ℂ) * phaseTemperatureDerivative g (τ, d) * (t - τ) -
          (angularJet 2 g (τ, d) / 2) * (∑ i, v i ^ 2)‖ ≤
          M * ((n : ℝ) * ‖t - τ‖ ^ 2 + ‖t - τ‖ * displacementSquare n v +
            ‖d‖ * (∑ i, ‖v i‖ ^ 3) + ∑ i, ‖v i‖ ^ 4) := by
  obtain ⟨r₀,hr₀,M₀,hM₀,_,_,hflat⟩ := common_phase_scalar_estimates (physicalScalar F) (scalar_family_angular_box hF)
  obtain ⟨r₁,hr₁,M₁,hM₁,hAngular⟩ := common_even_angular_jets hF
  let r := min r₀ r₁
  let M := M₀ + M₁
  have hM : 0 < M := by dsimp [M]; positivity
  have hM₀' : M₀ ≤ M := by dsimp [M]; linarith
  have hM₁' : M₁ ≤ M := by dsimp [M]; linarith
  have hs₀ : Metric.ball (0 : ℂ × ℂ) r ⊆ Metric.ball 0 r₀ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hs₁ : Metric.ball (0 : ℂ × ℂ) r ⊆ Metric.ball 0 r₁ :=
    Metric.ball_subset_ball (min_le_right _ _)
  refine ⟨r, M, lt_min hr₀ hr₁, hM, ?_⟩
  intro η hη
  dsimp only
  intro n τ d t v hsum hp hq hv
  let g := physicalScalar F η
  obtain ⟨_,_,_,_,hquad⟩ := hflat η hη
  obtain ⟨ha,hfour,hjet,hthree⟩ := hAngular η hη
  apply full_phase_expansion_of_estimates n g τ d t v M hM.le
  · exact (full_phase_angular_remainder hM₁.le ha hfour hthree n hsum (hs₁ hq)
      (fun i => hs₁ (hv i))).trans (mul_le_mul_of_nonneg_right hM₁' (by positivity))
  · have hh := hquad (τ, d) (hs₀ hp) (t, d) (hs₀ hq)
    have hlin : fderiv ℂ g (τ, d) ((t, d) - (τ, d)) =
        phaseTemperatureDerivative g (τ, d) * (t - τ) := by
      have hdiff : (t, d) - (τ, d) = (t - τ) • ((1, 0) : ℂ × ℂ) := by ext <;> simp
      rw [hdiff, map_smul, smul_eq_mul, mul_comm]
      rfl
    rw [hlin] at hh
    have htime : ‖g (t, d) - g (τ, d) - phaseTemperatureDerivative g (τ, d) * (t - τ)‖ ≤
        M₀ * ‖t - τ‖ ^ 2 := by simpa [Prod.norm_def] using hh
    exact htime.trans (mul_le_mul_of_nonneg_right hM₀' (sq_nonneg _))
  · exact (hjet τ d t (hs₁ hp) (hs₁ hq)).trans
      (mul_le_mul_of_nonneg_right hM₁' (norm_nonneg _))


theorem common_center_jets {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∀ᶠ n : ℕ in atTop,∀ η∈parameterSet F,
      phaseTemperatureDerivative (physicalScalar F η) ((tau n:ℂ),windingCenter n)=normalSlope F η n ∧
      angularJet 2 (physicalScalar F η) ((tau n:ℂ),windingCenter n)= -(normalSlope F η n)*modelH F η n := by
  obtain ⟨R,hR,_,_,_,_,H⟩ := scalar_family_angular_box hF
  have hcent := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.prodMk_nhds
    IsingBulk.Anisotropic.NegativeDominance.winding_angle_complex_tendsto_zero
  have hA := hcent.eventually (ball_mem_nhds (0:ℂ × ℂ) hR)
  filter_upwards [hA,physical_center_jets hF] with n hn hj
  intro η hη
  let g := physicalScalar F η
  let t : ℂ := tau n
  let q := windingCenter n
  have ha : AnalyticAt ℂ g (t,q) := (H η hη).1 (t,q) hn
  have hlin := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun z : ℂ => (z,q)) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q))
  have h₁ : HasDerivAt (fun z : ℂ => g (z,q)) (normalSlope F η n) t := (hj η hη).2.1
  constructor
  · exact hlin.unique h₁
  · have h₂ := (hj η hη).2.2.2.deriv
    change iteratedDeriv 2 (fun z : ℂ => g (t,z)) q=_
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    calc deriv (deriv (fun z : ℂ => g (t,z))) q =
           I*F.chart t η*modelH F η n/(Real.sin (phase F):ℂ) := h₂
         _=_ := by unfold normalSlope;dsimp only [t];ring

theorem common_normal_slope_lower {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ c>0,∀ᶠ n : ℕ in atTop,∀ η∈parameterSet F,c≤‖normalSlope F η n‖ := by
  obtain ⟨R,hR,_,_,m,hm,H⟩ := common_phase_scalar_estimates (physicalScalar F) (scalar_family_angular_box hF)
  have hcent := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.prodMk_nhds
    IsingBulk.Anisotropic.NegativeDominance.winding_angle_complex_tendsto_zero
  refine ⟨m/2,half_pos hm,?_⟩
  filter_upwards [hcent.eventually (ball_mem_nhds (0:ℂ × ℂ) hR),common_center_jets hF] with n hn hnJ
  intro η hη
  let g := physicalScalar F η
  let b := fderiv ℂ g (0,0) (1,0)
  let z := ((tau n:ℂ),windingCenter n)
  have hb : m≤‖b‖ := (H η hη).1
  have hclose := ((H η hη).2.2.1 z hn).2
  have hdiff := norm_sub_norm_le b (fderiv ℂ g z (1,0))
  rw [norm_sub_rev b] at hdiff
  have hj : fderiv ℂ g z (1,0)=normalSlope F η n := (hnJ η hη).1
  rw [←hj]
  change ‖fderiv ℂ g z (1,0)-b‖≤‖b‖/2 at hclose
  linarith only [hclose,hdiff,hb]

theorem common_weighted_taylor {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ R>0, ∃ M>0,∀ᶠ n : ℕ in atTop,∀ η∈parameterSet F,∀ t : ℂ,∀ v : Fin n→ℂ,
      (∑ i,v i)=0 → ((tau n:ℂ),windingCenter n)∈ball ((0:ℂ),(0:ℂ)) R →
      (t,windingCenter n)∈ball ((0:ℂ),(0:ℂ)) R →
      (∀ i,(t,windingCenter n+v i)∈ball ((0:ℂ),(0:ℂ)) R) →
      edgeGamma (phase F) (fun z => F.chart z η) t (fun i => windingCenter n+v i)=(n:ℂ)*((phase F:ℂ)*I) →
      (n:ℝ)*‖normalSlope F η n‖*‖t-saddlePosition F η v‖≤
        M*((n:ℝ)*‖t-(tau n:ℂ)‖^2+‖t-(tau n:ℂ)‖*displacementSquare n v+
          (Real.pi/(n:ℝ))*(∑ i,‖v i‖^3)+∑ i,‖v i‖^4) := by
  obtain ⟨R,M,hR,hM,hB⟩ := common_full_phase_expansion hF
  refine ⟨R,hR,M,hM,?_⟩
  filter_upwards [common_center_jets hF,eventually_ge_atTop (1:ℕ)] with n hj hn
  intro η hη t v hsum hc ht hv heq
  let g := physicalScalar F η
  have hj := hj η hη
  let τ : ℂ := tau n
  let d := windingCenter n
  have h := hB η hη n τ d t v hsum hc ht hv
  have hroot : (∑ i,g (t,d+v i))=(n:ℂ)*((phase F:ℂ)*I) := heq
  have hcenter : g (τ,d)=(phase F:ℂ)*I := physical_scalar_center hF η n
  have nq : ‖d‖=Real.pi/(n:ℝ) := by dsimp [d,windingCenter];rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  change ‖(∑ i,g (t,d+v i))-(n:ℂ)*g (τ,d)-(n:ℂ)*phaseTemperatureDerivative g (τ,d)*(t-τ)-
    (angularJet 2 g (τ,d)/2)*(∑ i,v i^2)‖≤_ at h
  rw [hroot,hcenter,sub_self,zero_sub,←neg_mul,←neg_mul,hj.1,hj.2,normalized_phase_residual hn,nq] at h
  have e : t-saddlePosition F η v=t-τ-modelH F η n*(∑ i,v i^2)/(2*(n:ℂ)) := by dsimp [saddlePosition,τ];ring
  rwa [e]


theorem common_sharp_moving_pole {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ r>0, ∃ σ>0, ∃ L>0, ∃ C>0, ∀ᶠ n : ℕ in atTop,∀ η∈parameterSet F,∃ T : complexPlane n→ℂ,
      AnalyticOnNhd ℂ T (shapeBall n σ) ∧ ∀ v∈shapeBall n σ,
        T v∈ball (tau n:ℂ) r ∧ windingField F η (v:Fin n→ℂ) (T v)=0 ∧
        deriv (windingField F η (v:Fin n→ℂ)) (T v)≠0 ∧ ‖T v-(tau n:ℂ)‖≤L*displacementSquare n v/(n:ℝ) ∧
        ‖T v-saddlePosition F η (v:Fin n→ℂ)‖≤(C/(n:ℝ))*shapeRemainder (v:Fin n→ℂ) ∧
        ∀ z∈closedBall (tau n:ℂ) r,windingField F η (v:Fin n→ℂ) z=0 → z=T v := by
  obtain ⟨r,hr,S,hS,L,hL,hP⟩ := common_holomorphic_pole hF
  obtain ⟨R,hR,M,hM,hW⟩ := common_weighted_taylor hF
  obtain ⟨c,hc,hsl⟩ := common_normal_slope_lower hF
  let σ := min S (min ((R/4)^2) (R/(4*L)))
  have hσ : 0<σ := lt_min hS (lt_min (by positivity) (by positivity))
  let C := M*(L^2+L+Real.pi+1)/c
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨r,hr,σ,hσ,L,hL,C,hC,?_⟩
  have ht := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.eventually (ball_mem_nhds (0:ℂ) (show 0<R/4 by positivity))
  have hd := IsingBulk.Anisotropic.NegativeDominance.winding_angle_complex_tendsto_zero.eventually (ball_mem_nhds (0:ℂ) (show 0<R/4 by positivity))
  filter_upwards [hP,hW,hsl,ht,hd,eventually_ge_atTop (1:ℕ)] with n hP hB hnS ht hd hn
  intro η hη
  have hB := hB η hη
  have hnS := hnS η hη
  obtain ⟨T,hA,hT⟩ := hP η hη
  have hsub : shapeBall n σ ⊆ shapeBall n S := fun v hv => (show displacementSquare n v<σ from hv).trans_le (min_le_left _ _)
  refine ⟨T,hA.mono hsub,?_⟩
  intro v hv
  obtain ⟨hTr,hZ,hD,hU,hunique⟩ := hT v (hsub hv)
  refine ⟨hTr,(windingField_zero_iff (n:=n) F η (v:Fin n→ℂ) (T v) hn).mpr hZ,hD,hU,?_,hunique⟩
  let Q := displacementSquare n v
  have Qpos : 0≤Q := displacementSquare_nonneg n v
  have qsmall : Q<σ := hv
  have hQc := qsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hQs := qsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht' : ‖(tau n:ℂ)‖<R/4 := mem_ball_zero_iff.mp ht
  have hd' : ‖windingCenter n‖<R/4 := mem_ball_zero_iff.mp hd
  have hnr : 1≤(n:ℝ) := by exact_mod_cast hn
  have hTu := hU.trans (div_le_self (mul_nonneg hL.le Qpos) hnr)
  have hTnorm : ‖T v‖<R := by
    have hsum : ‖T v‖≤‖T v-(tau n:ℂ)‖+‖(tau n:ℂ)‖ := by simpa using norm_add_le (T v-(tau n:ℂ)) (tau n:ℂ)
    have h := (lt_div_iff₀ (by positivity : 0<4*L)).mp hQc
    dsimp only [Q] at h
    linarith
  have hball {x y : ℂ} (hx : ‖x‖<R) (hy : ‖y‖<R) : (x,y)∈ball ((0:ℂ),(0:ℂ)) R := by
    rwa [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right,dist_zero_right, and_iff_right hx]
  have hind (i : Fin n) : ‖windingCenter n+(v:Fin n→ℂ) i‖<R := by
    have hi : ‖(v:Fin n→ℂ) i‖^2≤Q := Finset.single_le_sum (fun j (_:j∈Finset.univ) => sq_nonneg ‖(v:Fin n→ℂ) j‖) (Finset.mem_univ i)
    have hsi : ‖(v:Fin n→ℂ) i‖<R/4 := by nlinarith only [hQs,hi,hR,norm_nonneg ((v:Fin n→ℂ) i)]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hEst := hB (T v) (v:Fin n→ℂ) v.property (hball (by linarith) (by linarith))
    (hball hTnorm (by linarith)) (fun i => hball hTnorm (hind i)) hZ
  exact separate_phase_remainder hL.le Qpos (Finset.sum_nonneg (fun i _ => by positivity))
    (Finset.sum_nonneg (fun i _ => by positivity)) hM.le hc hnS (norm_nonneg _) (by exact_mod_cast hn : 0<(n:ℝ))
    (norm_nonneg _) hU hEst


end
end LinIsing.UISDC.Negative
