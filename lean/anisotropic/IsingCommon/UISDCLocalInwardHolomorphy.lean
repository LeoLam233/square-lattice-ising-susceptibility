import IsingCommon.UISDCLocalInwardSide

/-! The full negative-edge susceptibility is holomorphic on the entire
inward domain.  Every particle series there is absolutely convergent. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory BoundaryJets.Tails
open scoped Topology BigOperators

theorem side_density_and_integral {s : ℕ} (F : Family s) (η : Fin s→ℂ) {t : ℂ} {ρ b A κ : ℝ}
    (hb : 0<b) (hA : 0<A)
    (hg : ∀ q : ℝ,|q|≤Real.pi →
      let g := fun z : ℂ => edgeDispersion (phase F) (fun u => F.chart u η) z (q:ℂ)
      AnalyticOnNhd ℂ g (closedBall t ρ) ∧ ∀ z∈closedBall t ρ,b≤(g z).re)
    (hh : ∀ n : ℕ,∀ q : Fin n→ℝ,(∀ i,|q i|≤Real.pi) →
      let B := fun z : ℂ => F.chart z η
      let H := fun z : ℂ => edgeWeight (phase F) B (chosenLog F.logSheet (B z)) z (fun i => (q i:ℂ))
      AnalyticOnNhd ℂ H (closedBall t ρ) ∧ ∀ z∈closedBall t ρ,‖H z‖≤A^n*Real.exp (-κ*(n:ℝ)^2)) (d : ℕ) :
    let n : ℕ := d+1
    AnalyticOnNhd ℂ (oddTorusTerm F η d) (ball t ρ) ∧ ∀ z∈closedBall t ρ,
      ‖oddTorusTerm F η d z‖≤(1+2/b)*((A*(2*Real.pi))^n*Real.exp (-κ*(n:ℝ)^2)) := by
  let n := d+1
  let μ := volume.restrict (fundamentalCube d)
  let : IsFiniteMeasure μ := fundamentalCube_finite d
  let P := fun z (x : Fin d→ℝ) => oddTorusDensity F η z x
  let E := A^n*Real.exp (-κ*(n:ℝ)^2)
  let C := 1+2/b
  have hC : 0<C := by dsimp only [C];positivity
  have hE : 0≤E := by dsimp only [E];positivity
  have h (x : Fin d→ℝ) (z : ℂ) (hz : z∈closedBall t ρ) : AnalyticAt ℂ (fun u => P u x) z ∧ ‖P z x‖≤C*E := by
    let q := physicalShortDisplacements x
    let B := fun u => F.chart u η
    let g := fun i (u:ℂ) => edgeDispersion (phase F) B u (q i:ℂ)
    let G := fun u => ∑ i,g i u
    let H := fun u => edgeWeight (phase F) B (chosenLog F.logSheet (B u)) u (fun i => (q i:ℂ))
    have hq (i) : |q i|≤Real.pi := transferShortAngle_abs_le _
    have hi (i) := hg (q i) (hq i)
    obtain ⟨hH,hHb⟩ := hh n q hq
    have hG : AnalyticAt ℂ G z := Finset.analyticAt_fun_sum Finset.univ (fun i _ => (hi i).1 z hz)
    have hpos : b≤(G z).re := by
      have hi' := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hi i).2 z hz)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hi'
      change b≤(∑ i,g i z).re
      rw [Complex.re_sum]
      exact (le_mul_of_one_le_left hb.le (show (1:ℝ)≤d+1 by linarith only [Nat.cast_nonneg (α:=ℝ) d])).trans hi'
    obtain ⟨hne,hb'⟩ := coth_on_right_half (hb.trans_le hpos)
    have he := hG.neg.cexp
    refine ⟨((analyticAt_const.add he).div (analyticAt_const.sub he) hne).mul (hH z hz),?_⟩
    change ‖((1+exp (-G z))/(1-exp (-G z)))*H z‖≤_
    rw [norm_mul]
    exact mul_le_mul (hb'.trans (add_le_add_right (div_le_div_of_nonneg_left (by norm_num) hb hpos) 1)) (hHb z hz) (norm_nonneg _) hC.le
  constructor
  · exact analyticOn_integral_of_common_bounded_disk (mu:=μ) (F:=P) (M:=C*E)
      (fun z _ => (physical_torus_measurable F η z d).aestronglyMeasurable)
      (Eventually.of_forall (fun x z hz => (h x z hz).1))
      (Eventually.of_forall (fun x z hz => (h x z hz).2))
  · intro z hz
    have hn := norm_integral_le_of_norm_le_const (μ:=μ) (f:=P z) (C:=C*E) (Eventually.of_forall (fun x => (h x z hz).2))
    change ‖oddTorusTerm F η d z‖≤C*E*(volume.restrict (fundamentalCube d)).real univ at hn
    rw [angular_cube_volume] at hn
    have hv : 1≤2*Real.pi := by linarith only [Real.pi_gt_three]
    calc _≤C*E*(2*Real.pi)^d := hn
         _≤C*E*(2*Real.pi)^n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv (Nat.le_succ d)) (mul_nonneg hC.le hE)
         _=_ := by dsimp only [E,C,n];rw [mul_pow];ring

theorem physical_inward_holomorphy {s : ℕ} {F : Family s} (hF : Admissible F)
    {K : Set (Fin s→ℂ)} (hK : IsCompact K) (hsub : K⊆parameterSet F) :
    ∃ r>0,r≤F.radius ∧ ∀ η∈K,
      DifferentiableOn ℂ (full F η) (inwardDomain F η r) ∧
      (∀ t∈inwardDomain F η r,Summable (fun m : ℕ => ‖Angular.negativeCoefficient (2*m+1) (phase F)
        (fun z => F.chart z η) (fun z => chosenLog F.logSheet (F.chart z η)) t‖)) ∧
      (∀ᶠ e : ℝ in 𝓝[>] 0,-(e:ℂ)∈inwardDomain F η r) ∧
      ∀ j : ℕ,Tendsto (jetAtRadius F η j) (𝓝[>] 0) (𝓝 (boundaryJet F η j)) := by
  obtain ⟨R,hR,hFρ,hg⟩ := local_inward_angular_disk hF hK hsub
  obtain ⟨W,hW,A,hA,κ,hκ,hH⟩ := physical_negative_gaussian hF hK hsub
  obtain ⟨W₀,hW₀,hray⟩ := real_ray_neighborhood hF hK hsub
  obtain ⟨_,_,hjet⟩ := physical_boundary_jet_series hF hK hsub
  let r := min R W
  have hr : 0<r := lt_min hR hW
  refine ⟨r,hr,(min_le_left _ _).trans hFρ,?_⟩
  intro η hη
  have both {t : ℂ} (ht : t∈inwardDomain F η r) :
      DifferentiableAt ℂ (full F η) t ∧ Summable (fun m : ℕ => ‖Angular.negativeCoefficient (2*m+1) (phase F)
        (fun z => F.chart z η) (fun z => chosenLog F.logSheet (F.chart z η)) t‖) := by
    obtain ⟨ρ,hρ,b,hb,_,hside,hg'⟩ := hg η hη t ⟨ht.1.trans_le (min_le_left _ _),ht.2⟩
    let τ := min (ρ/2) ((W-‖t‖)/2)
    have hw : ‖t‖<W := ht.1.trans_le (min_le_right _ _)
    have hτ : 0<τ := lt_min (half_pos hρ) (half_pos (sub_pos.mpr hw))
    have hτ₁ : τ≤ρ := (min_le_left _ _).trans (half_le_self hρ.le)
    have hτ₂ : closedBall t τ⊆closedBall 0 W := by
      apply closedBall_subset_closedBall'
      rw [dist_zero_right]
      have h := min_le_right (ρ/2) ((W-‖t‖)/2)
      dsimp only [τ]
      linarith only [h,hw]
    have hh (d : ℕ) := side_density_and_integral F η (t:=t) (ρ:=τ) hb hA
      (fun q hq => ⟨(hg' q hq).1.mono (closedBall_subset_closedBall hτ₁),fun z hz => (hg' q hq).2 z (closedBall_subset_closedBall hτ₁ hz)⟩)
      (κ:=κ) (fun n q hq => ⟨(hH η hη n q hq).1.mono hτ₂,fun z hz => (hH η hη n q hq).2 z (hτ₂ hz)⟩) d
    let f := fun m : ℕ => oddTorusTerm F η (2*m)
    let M := fun m : ℕ => (1+2/b)*((A*(2*Real.pi))^(2*m+1)*Real.exp (-κ*((2*m+1:ℕ):ℝ)^2))
    have hs : Summable M := by
      have h := (summable_polynomial_gaussian (A:=A*(2*Real.pi)) (by positivity) hκ 0).comp_injective (show Function.Injective (fun m : ℕ => 2*m+1) from fun i j h => by change 2*i+1=2*j+1 at h;omega)
      simpa only [M,Function.comp_apply,pow_zero,one_mul] using h.mul_left (1+2/b)
    have hball : closedBall t (τ/2)⊆ball t τ := closedBall_subset_ball (half_lt_self hτ)
    have hd := uniform_disk_hasDerivAt_tsum (f:=f) (M:=M) (half_pos hτ) hs
      (fun m => (hh (2*m)).1.mono hball) (fun m u hu => (hh (2*m)).2 u (ball_subset_closedBall (hball hu)))
      (mem_ball_self (half_pos (half_pos hτ))) 0
    have hnear : ∀ᶠ z in 𝓝 t,0<(F.chart z η*z).im ∧ (F.chart z η).im<0 :=
      Filter.eventually_of_mem (closedBall_mem_nhds t hρ) (fun z hz => hside z hz)
    have heq := true_series_on_inward_germ F η hnear
    have hid (m : ℕ) := actual_odd_torus_term F η (2*m) hnear.self_of_nhds.1 hnear.self_of_nhds.2
    refine ⟨hd.differentiableAt.congr_of_eventuallyEq heq,?_⟩
    exact hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => (hid m) ▸ (hh (2*m)).2 t (mem_closedBall_self hτ.le))
  refine ⟨fun _ ht => (both ht).1.differentiableWithinAt,fun _ ht => (both ht).2,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hr hW₀))] with e he he'
    have hpos : 0<e := he
    refine ⟨?_,((hray η hη e hpos (he'.le.trans (min_le_right _ _))).self_of_nhds).1⟩
    rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
    exact he'.trans_le (min_le_left _ _)
  · intro j
    rw [(hjet η hη j).2.2.2]
    exact (hjet η hη j).2.2.1

end
end LinIsing.UISDC.Negative
