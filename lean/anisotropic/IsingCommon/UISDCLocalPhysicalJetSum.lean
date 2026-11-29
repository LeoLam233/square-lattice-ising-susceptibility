import IsingCommon.UISDCLocalParticleJets
import IsingCommon.UISDCLocalJetMajorants

/-! Identify the true susceptibility germs on the inward ray and take
their fixed-order derivatives to the physical boundary inside the full
absolutely convergent series. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric BoundaryJets.Tails
open scoped Topology BigOperators

theorem real_ray_neighborhood {s : ℕ} {F : Family s} (hF : Admissible F)
    {K : Set (Fin s→ℂ)} (hK : IsCompact K) (hsub : K⊆parameterSet F) :
    ∃ r>0,∀ η∈K,∀ e : ℝ,0<e → e≤r →
      (∀ᶠ z in 𝓝 (-(e:ℂ)),0<(F.chart z η*z).im ∧ (F.chart z η).im<0) := by
  obtain ⟨b,hb,R,hR,hh⟩ := compact_chart_imaginary_margin hF hK hsub
  have hdata := hF
  obtain ⟨_,_,_,_,_,hρ,_⟩ := hdata
  let r := min (R/2) (F.radius/2)
  refine ⟨r,lt_min (half_pos hR) (half_pos hρ),?_⟩
  intro η hη e he hcut
  let t := -(e:ℂ)
  let B := fun z=>F.chart z η
  have ht : ‖t‖=e := by dsimp only [t];rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
  have h₁ : t∈ball (0:ℂ) R := by rw [mem_ball,dist_zero_right,ht];exact (hcut.trans (min_le_left _ _)).trans_lt (half_lt_self hR)
  have h₂ : t∈ball (0:ℂ) F.radius := by rw [mem_ball,dist_zero_right,ht];exact (hcut.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)
  have hB : ContinuousAt B t := (chart_slice_differentiable hF (hsub hη) h₂).continuousAt
  have hi : (B t).im<0 := (hh η hη t h₁).trans_lt (neg_lt_zero.mpr hb)
  have hp : 0<(B t*t).im := by
    simp only [t,mul_neg,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,Complex.neg_im,neg_pos]
    exact mul_neg_of_neg_of_pos hi he
  have cg : ContinuousAt (fun z => (B z*z).im) t := Complex.continuous_im.continuousAt.comp (hB.mul continuousAt_id)
  have cb : ContinuousAt (fun z => (B z).im) t := Complex.continuous_im.continuousAt.comp hB
  exact (cg.eventually (Ioi_mem_nhds hp)).and (cb.eventually (Iio_mem_nhds hi))

theorem true_series_on_inward_germ {s : ℕ} (F : Family s) (η : Fin s→ℂ) {t : ℂ}
    (h : ∀ᶠ z in 𝓝 t,0<(F.chart z η*z).im ∧ (F.chart z η).im<0) :
    full F η=ᶠ[𝓝 t] fun z => ∑' m : ℕ, oddTorusTerm F η (2*m) z := by
  filter_upwards [h] with z hz
  unfold full Angular.negativeComplete
  exact tsum_congr (fun m => actual_odd_torus_term F η (2*m) hz.1 hz.2)

def normalizedParticleJet {s : ℕ} (F : Family s) (η : Fin s→ℂ) (m j : ℕ) (e : ℝ) : ℂ :=
  iteratedDeriv j (oddTorusTerm F η (2*m)) (-(e:ℂ))/(j.factorial:ℂ)

theorem actual_odd_particle_jet_sum {s : ℕ} {F : Family s} (hF : Admissible F)
    {K : Set (Fin s→ℂ)} (hK : IsCompact K) (hsub : K⊆parameterSet F) :
    ∃ r>0,∀ η∈K,∀ e : ℝ,0<e → e≤r → ∀ j : ℕ,
      jetAtRadius F η j e=∑' m : ℕ,normalizedParticleJet F η m j e := by
  obtain ⟨r,hr,hg⟩ := real_ray_neighborhood hF hK hsub
  obtain ⟨E,hE,a,ha,A,hA,κ,hκ,L,_,hterm⟩ := physical_particle_integral_disks hF hK hsub
  refine ⟨min r E,lt_min hr hE,?_⟩
  intro η hη e he he' j
  let ρ := a*e
  let c := -(e:ℂ)
  let g := fun m : ℕ => oddTorusTerm F η (2*m)
  let M := fun m : ℕ => L*((2*m+1:ℕ):ℝ)*(A^(2*m+1)*Real.exp (-κ*((2*m+1:ℕ):ℝ)^2))
  have hρ : 0<ρ := mul_pos ha he
  have hM : Summable M := by simpa only [particleJetMajorant,pow_zero,one_mul,M] using summable_odd_jet_majorant hA hκ 1 L 0
  have ht (m : ℕ) := hterm η hη (2*m) (show Odd (2*m+1) from ⟨m,rfl⟩) e ⟨he.le,he'.trans (min_le_right _ _)⟩
  have hsub' (m) : closedBall c ρ ⊆ ball c (a*(e+1/((2*m+1:ℕ):ℝ)^2)) :=
    closedBall_subset_ball (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (by positivity)) ha)
  have hd := uniform_disk_iteratedDeriv_tsum (f:=g) (M:=M) hρ hM
    (fun m => (ht m).1.mono (hsub' m)) (fun m u hu => (ht m).2 u (ball_subset_closedBall (hsub' m hu)))
    (mem_ball_self (half_pos hρ)) j
  have heq := (true_series_on_inward_germ F η (hg η hη e he (he'.trans (min_le_left _ _)))).iteratedDeriv_eq j
  change iteratedDeriv j (full F η) c/(j.factorial:ℂ)=_
  rw [heq,hd,←tsum_div_const]
  rfl

theorem analytic_iterated_particle {f : ℂ→ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (j : ℕ) :
    AnalyticAt ℂ (iteratedDeriv j f) z := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [iteratedDeriv_succ];exact ih.deriv

theorem physical_boundary_jet_series {s : ℕ} {F : Family s} (hF : Admissible F)
    {K : Set (Fin s→ℂ)} (hK : IsCompact K) (hsub : K⊆parameterSet F) :
    ∃ r>0,∀ η∈K,∀ j : ℕ,
      (∀ e∈Icc (0:ℝ) r,Summable (fun m : ℕ => ‖normalizedParticleJet F η m j e‖)) ∧
      ContinuousOn (fun e => ∑' m : ℕ,normalizedParticleJet F η m j e) (Icc (0:ℝ) r) ∧
      Tendsto (jetAtRadius F η j) (𝓝[>] 0) (𝓝 (∑' m : ℕ,normalizedParticleJet F η m j 0)) ∧
      boundaryJet F η j=∑' m : ℕ,normalizedParticleJet F η m j 0 := by
  obtain ⟨E,hE,B,_,A,hA,κ,hκ,L,_,hbound⟩ := physical_particle_jet_estimate hF hK hsub
  obtain ⟨R,hR,hfull⟩ := actual_odd_particle_jet_sum hF hK hsub
  let r := min E R
  have hr : 0<r := lt_min hE hR
  refine ⟨r,hr,?_⟩
  intro η hη j
  let f := fun m : ℕ => normalizedParticleJet F η m j
  let u := fun m : ℕ => particleJetMajorant A B κ L j (2*m+1)
  have hs : Summable u := summable_odd_jet_majorant hA hκ B L j
  have hbase (m : ℕ) (e : ℝ) (he : e∈Icc (0:ℝ) r) := hbound η hη (2*m) (show Odd (2*m+1) from ⟨m,rfl⟩) e ⟨he.1,he.2.trans (min_le_left _ _)⟩
  have hb (m : ℕ) (e : ℝ) (he : e∈Icc (0:ℝ) r) : ‖f m e‖≤u m := (hbase m e he).2 j
  have hm (m : ℕ) : ContinuousOn (f m) (Icc (0:ℝ) r) := by
    intro e he
    have hjet := (analytic_iterated_particle (hbase m e he).1 j).continuousAt
    exact ((hjet.comp (f:=fun e : ℝ => -(e:ℂ)) Complex.continuous_ofReal.neg.continuousAt).div_const _).continuousWithinAt
  have hc := continuousOn_tsum hm hs hb
  have hmem : Icc (0:ℝ) r∈𝓝[>] 0 := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with u hu hv
    exact ⟨le_of_lt hu,le_of_lt hv⟩
  have heq : jetAtRadius F η j=ᶠ[𝓝[>] (0:ℝ)] (fun e => ∑' m : ℕ,f m e) := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),hmem] with e he he'
    exact hfull η hη e he (he'.2.trans (min_le_right _ _)) j
  have hlim : Tendsto (jetAtRadius F η j) (𝓝[>] (0:ℝ)) (𝓝 (∑' m : ℕ,f m 0)) :=
    ((hc 0 (show (0:ℝ)∈Icc 0 r from ⟨le_rfl,hr.le⟩)).mono_left (nhdsWithin_le_of_mem hmem)).congr' heq.symm
  exact ⟨fun e he => hs.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => hb m e he),hc,hlim,hlim.limUnder_eq⟩

end
end LinIsing.UISDC.Negative
