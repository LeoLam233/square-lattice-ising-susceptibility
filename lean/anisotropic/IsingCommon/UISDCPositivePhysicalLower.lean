import IsingCommon.UISDCFullEdgeResonance

/-! Lines 1741–1753: lower derivatives of the first singular particle
in its original physical integral along the same normal as the top limit. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Complex MeasureTheory Metric Negative Asymptotics
open IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.NegativeHT.Angular
open IsingBulk.AnisoF002.Isotropic BoundaryJets.Appendix
open scoped Topology BigOperators
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem positive_cutoff_lower_orders {m : ℕ} (hm : 0<m) {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi)
    (hp : exp (((m+1:ℕ):ℂ)*(φ:ℂ)*I)=1) {B logB : ℂ→ℂ}
    (hB : AnalyticAt ℂ B (Real.cos φ:ℂ)) (hL : AnalyticAt ℂ logB (Real.cos φ:ℂ))
    (hb : 0<(B (Real.cos φ)).im) :
    let n:=m+1
    let k:=⌊alpha n⌋₊
    let v:=(k:ℝ)+1-alpha n
    ∃ r>0,r<Real.pi ∧ ∀ chi : constrainedPlane m→ℂ,Measurable chi →
      (∃ M : ℝ,∀ x,‖chi x‖≤M) → (∀ᶠ x in 𝓝 0,chi x=1) →
      (∀ x∉closedBall (0:constrainedPlane m) r,chi x=0) →
      ∀ j : ℕ,j<k →
      (fun e : ℝ=>iteratedDeriv j (positiveCutoffCoefficient m φ B logB chi) ((e:ℂ)*I))=O[𝓝[>] 0]
        (fun e : ℝ=>if v=1 ∧ j+1=k then 1+|Real.log e| else (1:ℝ)) := by
  let n:=m+1
  let a:=alpha n
  let k:=⌊a⌋₊
  let v:=(k:ℝ)+1-a
  let b:ℂ:=Real.cos φ
  have hN : 0<n := Nat.succ_pos _
  have hn : (n:ℂ)≠0 := by exact_mod_cast hN.ne'
  have hnB : B b/2≠0 := div_ne_zero (fun e=>hb.ne' (congrArg Complex.im e)) (by norm_num)
  have hD : AnalyticAt ℂ (positiveDenominator (n:=n) φ B) (0,0) :=
    analyticAt_const.mul (phase_analytic_center h₀ hπ hB)
  obtain ⟨Lt,Lh,ht,hh,_,hlo,hhi,R,hR,H⟩:=LocalPeriod.manuscript_local_period hm
    (positiveAmplitude_analytic h₀ hπ hB hL) hD hn hnB (positiveDenominator_remainder m h₀ hπ hB)
    (positive_common_half_plane hN hb)
  let r:=min R (Real.pi/2)
  have hr:r>0 := lt_min hR (half_pos Real.pi_pos)
  have hrπ:r<Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  refine ⟨r,hr,hrπ,?_⟩
  intro chi hchi hbound hone hsupport
  obtain ⟨P,Q,u,δ,hP,hQ,hQ0,hδ,hu,hu',hdec,htop,hlow⟩:=H chi hchi hbound hone
    (fun x hx=>hsupport x (fun h=>hx (closedBall_subset_closedBall (min_le_left _ _) h)))
  intro j hj
  apply (hlow j hj).congr' _ (EventuallyEq.refl _ _)
  have hparam : Tendsto (fun e : ℝ=>b+(e:ℂ)*I) (𝓝[>] 0) (𝓝 b) :=
    by simpa using ((show ContinuousAt (fun e : ℝ=>b+(e:ℂ)*I) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
    hparam.eventually hB.eventually_analyticAt,
    hparam.eventually ((continuous_im.continuousAt.comp hB.continuousAt).eventually (Ioi_mem_nhds hb))] with e he ha hbe
  rw [physical_positive_cutoff_jets h₀ hπ hp logB (by simpa using he) ha.continuousAt hbe hrπ chi hsupport j,
    mul_comm I (e:ℂ)]

theorem positive_particle_lower_orders {m : ℕ} (hm : 0<m) {φ : ℝ}
    (h₀ : 0<φ) (hπ : φ<Real.pi) (hp : exp (((m+1:ℕ):ℂ)*(φ:ℂ)*I)=1)
    (s : ℤ) {B : ℂ→ℂ} (hB : AnalyticAt ℂ B (Real.cos φ:ℂ)) (hmarg : 0<(B (Real.cos φ)).im) :
    let b:=(Real.cos φ:ℂ)
    let k:=⌊alpha (m+1)⌋₊
    let v:=(k:ℝ)+1-alpha (m+1)
    let f:=fun z : ℂ=>Angular.noncollinearCoefficient (m+1) z (B z) (chosenLog s (B z)) false
    ∀ j : ℕ,j<k →
    (fun e : ℝ=>iteratedDeriv j f (b+(e:ℂ)*I))=O[𝓝[>] 0]
      (fun e : ℝ=>if v=1 ∧ j+1=k then 1+|Real.log e| else (1:ℝ)) := by
  let b:ℂ:=Real.cos φ
  let k:=⌊alpha (m+1)⌋₊
  let v:ℝ:=(k:ℝ)+1-alpha (m+1)
  let L:=fun z : ℂ=>chosenLog s (B z)
  let f:=fun z : ℂ=>Angular.noncollinearCoefficient (m+1) z (B z) (L z) false
  have hL : AnalyticAt ℂ L b := (hB.clog (Or.inr hmarg.ne')).add analyticAt_const
  obtain ⟨r,hr,_,H⟩:=positive_cutoff_lower_orders hm h₀ hπ hp hB hL hmarg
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
  change ∀ j : ℕ,j<k →
    (fun e : ℝ=>iteratedDeriv j f (b+(e:ℂ)*I))=O[𝓝[>] 0]
      (fun e : ℝ=>if v=1 ∧ j+1=k then 1+|Real.log e| else (1:ℝ))
  intro j hj
  have hsmall:=H χ hχ ⟨1,hbnd⟩ hone hsupp j hj
  have ht:=physical_ray_tendsto (Real.cos φ)
  have hc : ContinuousAt (iteratedDeriv j R) b := by
    simpa only [iteratedDeriv_eq_iterate] using (hR.iterated_deriv j).continuousAt
  have hreg : (fun e : ℝ=>iteratedDeriv j R (b+(e:ℂ)*I))=O[𝓝[>] 0] (fun _=>(1:ℝ)) :=
    (hc.tendsto.comp ht).isBigO_one ℝ
  have hweight : (fun _ : ℝ=>(1:ℝ))=O[𝓝[>] 0] (fun e : ℝ=>if v=1 ∧ j+1=k then 1+|Real.log e| else 1) := by
    apply isBigO_of_le
    intro e
    by_cases h : v=1 ∧ j+1=k
    · simp only [ite_eq_left h,Real.norm_of_nonneg (by positivity : 0≤1+|Real.log e|),norm_one]
      linarith [abs_nonneg (Real.log e)]
    · simp [h]
  apply (hsmall.add (hreg.trans hweight)).congr' _ (EventuallyEq.refl _ _)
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
  have hdk:iteratedDeriv j (positiveCutoffCoefficient m φ B L χ) u=
      iteratedDeriv j G (b+u)-iteratedDeriv j R (b+u) := by
    rw [(hCut.iteratedDeriv j).eq_of_nhds]
    have g : ContDiffAt ℂ j (fun q=>G (b+q)) u := (hG.comp (analyticAt_const.add analyticAt_id)).contDiffAt
    have h : ContDiffAt ℂ j (fun q=>R (b+q)) u := (hRe.comp (analyticAt_const.add analyticAt_id)).contDiffAt
    rw [iteratedDeriv_fun_sub g h]
    simp only [iteratedDeriv_comp_const_add]
  rw [←(hPhys.iteratedDeriv j).eq_of_nhds,hdk]
  ring

end
end LinIsing.UISDC.Noncollinear
