import IsingCommon.UISDCLocalBetaRatio

/-! The majorant cost of the actual n-dependent Hessian from the prescribed
admissible chart is bounded independently of the parameter and the jet order. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex
open scoped Topology

theorem hessian_close_uniform {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ C>0, ∀ᶠ n : ℕ in atTop, ∀ η∈parameterSet F,
      ‖modelH F η n-1‖≤C/(n:ℝ)^2 ∧ 1/2≤(modelH F η n).re ∧ |(modelH F η n).im|≤C/(n:ℝ)^2 := by
  have hsin := admissible_sine_pos hF
  obtain ⟨_,_,_,_,_,hr,_,_,⟨M,hM⟩,_⟩ := hF
  let c := 1/2+max 0 M/Real.sin (phase F)^2
  let C := c*Real.pi^2
  have hc : 0<c := by dsimp [c]; positivity
  have hC : 0<C := mul_pos hc (sq_pos_of_pos Real.pi_pos)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*C)
  have hτ := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.eventually (Metric.ball_mem_nhds (0:ℂ) hr)
  refine ⟨C,hC,?_⟩
  filter_upwards [hτ,eventually_ge_atTop N,eventually_ge_atTop (1:ℕ)] with n htn hn hn1
  intro η hη
  let t := Real.pi/(n:ℝ)
  let B := F.chart (tau n:ℂ) η
  let h := modelH F η n
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn1
  have h2 : 0<(n:ℝ)^2 := by positivity
  have hB : ‖B‖≤max 0 M := (hM _ htn _ hη).trans (le_max_right _ _)
  have hcos : ‖(Real.cos t:ℂ)-1‖≤t^2/2 := by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    linarith only [Real.one_sub_sq_div_two_le_cos (x:=t)]
  have hcoeff : ‖B*(Real.cos (phase F):ℂ)/(Real.sin (phase F):ℂ)^2‖≤max 0 M/Real.sin (phase F)^2 := by
    rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hsin]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    calc ‖B‖*|Real.cos (phase F)| ≤ ‖B‖*1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (norm_nonneg _)
      _ ≤ _ := by simpa using hB
  have hadd : ‖h-1‖≤C/(n:ℝ)^2 := calc
    ‖h-1‖ = ‖((Real.cos t:ℂ)-1) - (B*(Real.cos (phase F):ℂ)/(Real.sin (phase F):ℂ)^2)*(Real.sin t:ℂ)^2‖ := by
      dsimp only [h,modelH,t,B];congr 1;ring
    _ ≤ _ := norm_sub_le _ _
    _ ≤ t^2/2 + (max 0 M/Real.sin (phase F)^2)*t^2 := by
      gcongr
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      exact mul_le_mul hcoeff Real.sin_sq_le_sq (sq_nonneg _) (by positivity)
    _ = C/(n:ℝ)^2 := by dsimp [C,c,t]; ring
  have hhalf : C/(n:ℝ)^2≤1/2 := by
    apply (div_le_iff₀ h2).mpr
    have hN' : (N:ℝ)≤n := by exact_mod_cast hn
    nlinarith only [hN,hN',mul_nonneg (sub_nonneg.mpr hn') (by positivity : 0≤(n:ℝ))]
  have hre := (Complex.abs_re_le_norm (h-1)).trans (hadd.trans hhalf)
  have him := (Complex.abs_im_le_norm (h-1)).trans hadd
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero] at hre him
  exact ⟨hadd,by linarith only [(abs_le.mp hre).1],him⟩

theorem physical_beta_majorant_cost_uniform {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ K>0, ∀ᶠ d : ℕ in atTop, ∀ η∈parameterSet F, ∀ j : ℕ, alpha (d+1)<(j:ℝ)+1 →
      ∃ L : ℝ, 0≤L ∧ L≤K/((d+1:ℕ):ℝ)^2 ∧
        (physicalBetaPeriod d j ((modelH F η (d+1)).re:ℂ)).re/‖physicalBetaPeriod d j (modelH F η (d+1))‖=Real.exp L := by
  obtain ⟨C,hC,hbound⟩ := hessian_close_uniform hF
  have hsucc : Tendsto (fun d : ℕ => d+1) atTop atTop := tendsto_add_atTop_nat 1
  refine ⟨C^2,sq_pos_of_pos hC,?_⟩
  filter_upwards [hsucc.eventually hbound,eventually_ge_atTop (1:ℕ)] with d hd hd1
  intro η hη j hj
  let n : ℝ := ((d+1:ℕ):ℝ)
  let h := modelH F η (d+1)
  obtain ⟨_,hre,him⟩ := hd η hη
  have hn : 1≤n := by dsimp [n];exact_mod_cast (by omega : 1≤d+1)
  have hn2 : 0<n^2 := by positivity
  have hh : 0<h.re := by linarith only [hre]
  have hα : 0≤alpha (d+1) := by change 0≤(n^2-1)/2; nlinarith
  have hα' : alpha (d+1)≤n^2/2 := by change (n^2-1)/2≤n^2/2;linarith
  obtain ⟨hlog0,hlog⟩ := log_norm_real_part hh
  have hfrac : |h.im/h.re|≤2*C/n^2 := by
    rw [abs_div,abs_of_pos hh]
    apply (div_le_iff₀ hh).mpr
    calc |h.im| ≤ C/n^2 := him
      _ ≤ _ := by nlinarith only [mul_nonneg (by positivity : 0≤C/n^2) (sub_nonneg.mpr hre),show (2*C/n^2)*h.re=2*(C/n^2)*h.re by ring]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hfrac 2
  rw [sq_abs] at hsq
  refine ⟨alpha (d+1)*Real.log (‖h‖/h.re),mul_nonneg hα hlog0,?_,?_⟩
  · calc alpha (d+1)*Real.log (‖h‖/h.re) ≤ (n^2/2)*((2*C/n^2)^2/2) :=
           mul_le_mul hα' (hlog.trans (by linarith only [hsq])) hlog0 (by positivity)
         _ = C^2/n^2 := by field_simp
  · rw [physical_beta_ratio (by omega) j hj hh, Real.rpow_def_of_pos (div_pos (hh.trans_le h.re_le_norm) hh),mul_comm]

end
end LinIsing.UISDC.Negative
