import IsingCommon.UISDCMixedCauchy
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Normal convergence of every mixed derivative of the original full-lattice
series. The two radii are taken in the larger compact neighborhood. -/
noncomputable section
namespace LinIsing.UISDC.InteriorSite
open Set Metric Filter Complex
open scoped Topology BigOperators

theorem mixed_disk_estimate {f : Coupling → ℂ} {D : Set Coupling} (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) {K : Coupling} {r M : ℝ} (hr : 0<r)
    (hd : closedBall K r ⊆ D) (hb : ∀ J∈closedBall K r,‖f J‖≤M) (a b : ℕ) :
    ‖Targets.mixedDerivative a b f K‖ ≤ ((a.factorial:ℝ)/r^a)*(((b.factorial:ℝ)/r^b)*M) := by
  have hpair {u v : ℂ} (hu : u∈closedBall K.1 r) (hv : v∈closedBall K.2 r) : (u,v)∈closedBall K r :=
    mem_closedBall.mpr (by rw [Prod.dist_eq];exact max_le (mem_closedBall.mp hu) (mem_closedBall.mp hv))
  have hv (u : ℂ) (hu : u∈closedBall K.1 r) :
      ‖iteratedDeriv b (fun v => f (u,v)) K.2‖≤(b.factorial:ℝ)*M/r^b := by
    apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le b hr
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hr.ne']
      exact fun v h => (second_slice_analytic hD hf (hd (hpair hu h))).differentiableAt.differentiableWithinAt
    · exact fun v h => hb _ (hpair hu (sphere_subset_closedBall h))
  have hxy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le a hr
    (f:=fun u => iteratedDeriv b (fun v => f (u,v)) K.2) (c:=K.1)
    (C:=(b.factorial:ℝ)*M/r^b) (by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hr.ne']
      exact fun u h => (second_jet_first_analytic hD hf b (hd (hpair h (mem_closedBall_self hr.le)))).differentiableAt.differentiableWithinAt)
    (fun u h => hv u (sphere_subset_closedBall h))
  exact hxy.trans_eq (by ring)

theorem compact_mixed_majorant {ι : Type*} {f : ι → Coupling → ℂ} {D : Set Coupling}
    (hD : IsOpen D) (hf : ∀ i,DifferentiableOn ℂ (f i) D)
    (hmajor : ∀ L : Set Coupling,IsCompact L → L⊆D →
      ∃ M : ι→ℝ,Summable M ∧ (∀ i,0≤M i) ∧ ∀ i,∀ K∈L,‖f i K‖≤M i)
    (a b : ℕ) {L : Set Coupling} (hL : IsCompact L) (hs : L⊆D) :
    ∃ M : ι→ℝ,Summable M ∧ (∀ i,0≤M i) ∧ ∀ i,∀ K∈L,‖Targets.mixedDerivative a b (f i) K‖≤M i := by
  obtain ⟨r,hr,hR⟩ := hL.exists_cthickening_subset_open hD hs
  obtain ⟨M,hM,h₀,hb⟩ := hmajor (cthickening r L) hL.cthickening hR
  let A := (a.factorial:ℝ)/r^a
  let B := (b.factorial:ℝ)/r^b
  refine ⟨fun i => A*(B*M i),(hM.mul_left B).mul_left A,fun i => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.le _)) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.le _)) (h₀ i)),?_⟩
  intro i K hK
  have hsub := closedBall_subset_cthickening hK r
  exact mixed_disk_estimate hD (hf i) hr (hsub.trans hR) (fun J hJ => hb i J (hsub hJ)) a b

private theorem analytic_iterated_at {f : ℂ→ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih => rw [iteratedDeriv_succ];exact ih.deriv

theorem scalar_jet_series {ι : Type*} {g : ι → ℂ → ℂ} {U : Set ℂ} (ho : IsOpen U)
    (ha : ∀ i,∀ z∈U,AnalyticAt ℂ (g i) z)
    (hb : ∀ n : ℕ,∀ L : Set ℂ,IsCompact L → L⊆U →
      ∃ M : ι→ℝ,Summable M ∧ ∀ i,∀ z∈L,‖iteratedDeriv n (g i) z‖≤M i) :
    ∀ n : ℕ,∀ z∈U,HasSum (fun i => iteratedDeriv n (g i) z)
      (iteratedDeriv n (fun w => ∑' i,g i w) z) := by
  intro n
  induction n with
  | zero =>
    intro z hz
    obtain ⟨M,hM,hm⟩ := hb 0 {z} isCompact_singleton (singleton_subset_iff.mpr hz)
    simp only [iteratedDeriv_zero] at hm ⊢
    exact (Summable.of_norm_bounded hM (fun i => hm i z (mem_singleton z))).hasSum
  | succ n ih =>
    intro z hz
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
    let t := r/2
    have ht : 0<t := half_pos hr
    have hL : closedBall z t⊆U := (closedBall_subset_ball (half_lt_self hr)).trans hs
    obtain ⟨M,hM,hm⟩ := hb n _ (isCompact_closedBall z t) hL
    let d := fun i => iteratedDeriv n (g i)
    have hder := Complex.hasSum_deriv_of_summable_norm (F:=d) hM
      (U:=ball z t) (fun i u hu => (analytic_iterated_at (ha i u (hL (ball_subset_closedBall hu))) n).differentiableAt.differentiableWithinAt)
      isOpen_ball (fun i u hu => hm i u (ball_subset_closedBall hu)) (mem_ball_self ht)
    have he : (fun u => ∑' i,d i u) =ᶠ[𝓝 z] iteratedDeriv n (fun w => ∑' i,g i w) := by
      filter_upwards [ho.mem_nhds hz] with u hu using (ih u hu).tsum_eq
    rw [iteratedDeriv_succ]
    simpa only [d,iteratedDeriv_succ,he.deriv_eq] using hder

/-- The exact weighted physical mixed derivative series on both entire
phase domains, for every prescribed derivative pair and every compact. -/
theorem physical_mixed_series (phase : Phase) (a b : ℕ) {L : Set Coupling} (hL : IsCompact L)
    (hs : L⊆phaseDomain phase) :
    ∃ M : ℕ→ℝ,Summable M ∧ (∀ k,0≤M k) ∧
      (∀ k,∀ K∈L,‖Targets.mixedDerivative a b (globalParticle phase k) K‖≤M k) ∧
      ∀ K∈L,HasSum (fun k => Targets.mixedDerivative a b (globalParticle phase k) K)
        (Targets.mixedDerivative a b (susceptibility phase) K) := by
  let D := phaseDomain phase
  let f := globalParticle phase
  have hD : IsOpen D := by cases phase <;>
    first | exact Exhaustion.coupling_domains.1 | exact Exhaustion.coupling_domains.2.1
  have hf (i) : DifferentiableOn ℂ (f i) D := fun z hz => (global_particle_differentiable phase i hz).differentiableWithinAt
  have major := compact_mixed_majorant (f:=f) hD hf (fun _ => compact_global_particle phase)
  obtain ⟨M,hM,h₀,hb⟩ := major a b hL hs
  refine ⟨M,hM,h₀,hb,?_⟩
  intro K hK
  have vertical (u v : ℂ) (huv : (u,v)∈D) :
      HasSum (fun i => iteratedDeriv b (fun w => f i (u,w)) v)
        (iteratedDeriv b (fun w => ∑' i,f i (u,w)) v) := by
    let V := (fun w : ℂ => (u,w)) ⁻¹' D
    have ho : IsOpen V := hD.preimage (continuous_const.prodMk continuous_id)
    apply scalar_jet_series (g:=fun i w => f i (u,w)) (U:=V) ho
      (fun i w hw => second_slice_analytic hD (hf i) hw) _ b v huv
    intro m T hT hTV
    have hTD : ({u} : Set ℂ) ×ˢ T ⊆ D := by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      have hh : x=u := mem_singleton_iff.mp hx
      subst x
      exact hTV hy
    obtain ⟨N,hN,_,hbound⟩ := major 0 m (isCompact_singleton.prod hT) hTD
    refine ⟨N,hN,fun i w hw => ?_⟩
    simpa only [Targets.mixedDerivative,iteratedDeriv_zero] using hbound i (u,w) ⟨mem_singleton u,hw⟩
  let U := (fun x : ℂ => (x,K.2)) ⁻¹' D
  let g := fun i u => iteratedDeriv b (fun v => f i (u,v)) K.2
  have ho : IsOpen U := hD.preimage (continuous_id.prodMk continuous_const)
  have hku : K.1∈U := hs hK
  have hg (i) (u) (hu : u∈U) : AnalyticAt ℂ (g i) u := second_jet_first_analytic hD (hf i) b hu
  have hh := scalar_jet_series (g:=g) ho hg (by
    intro m T hT hTU
    have hTD : T ×ˢ ({K.2} : Set ℂ) ⊆ D := by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      have hh : y=K.2 := mem_singleton_iff.mp hy
      subst y
      exact hTU hx
    obtain ⟨N,hN,_,hbound⟩ := major m b (hT.prod isCompact_singleton) hTD
    exact ⟨N,hN,fun i w hw => hbound i (w,K.2) ⟨hw,mem_singleton _⟩⟩) a K.1 hku
  have he : (fun u => ∑' i,g i u) =ᶠ[𝓝 K.1] (fun u => iteratedDeriv b (fun v => susceptibility phase (u,v)) K.2) := by
    filter_upwards [ho.mem_nhds hku] with u hu using (vertical u K.2 hu).tsum_eq
  rw [he.iteratedDeriv_eq a] at hh
  exact hh

end LinIsing.UISDC.InteriorSite
