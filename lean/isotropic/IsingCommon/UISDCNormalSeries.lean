import IsingCommon.UISDCJointSite
import IsingCommon.UISDCParticleMajorants
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Joint complex differentiability of the full grid sum and the original
physical susceptibility. Interior derivative estimates use the Banach-space
Schwarz inequality on the larger compact neighborhood from the paper. -/
noncomputable section
namespace LinIsing.UISDC.InteriorSite
open Set Filter Metric
open scoped Topology BigOperators

theorem compact_series_differentiable {ι : Type*} {f : ι → Coupling → ℂ}
    {D : Set Coupling} (hD : IsOpen D) (hf : ∀ i,∀ K∈D,DifferentiableAt ℂ (f i) K)
    (hmajor : ∀ L : Set Coupling,IsCompact L → L⊆D →
       ∃ M : ι→ℝ,Summable M ∧ ∀ i,∀ K∈L,‖f i K‖≤M i) :
    ∀ K∈D,DifferentiableAt ℂ (fun z => ∑' i,f i z) K := by
  intro K hK
  obtain ⟨t,ht,hsub⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hK)
  let r := t/4
  have hr : 0<r := by dsimp [r]; positivity
  let L := closedBall K (2*r)
  have hLD : L⊆D := (closedBall_subset_ball (by dsimp [r];linarith : 2*r<t)).trans hsub
  obtain ⟨M,hM,hb⟩ := hmajor L (isCompact_closedBall _ _) hLD
  have hKL : K∈L := mem_closedBall_self (by positivity)
  have hbL : ball K r⊆L := (ball_subset_ball (by linarith : r≤2*r)).trans ball_subset_closedBall
  have hnear {v : Coupling} (hv : v∈ball K r) : ball v r⊆L := by
    intro w hw
    exact mem_closedBall.mpr ((dist_triangle w v K).trans ((add_lt_add (mem_ball.mp hw) (mem_ball.mp hv)).le.trans (by linarith)))
  have derbound (i) (v) (hv : v∈ball K r) : ‖fderiv ℂ (f i) v‖≤(2/r)*M i := by
    have hd : DifferentiableOn ℂ (f i) (ball v r) :=
      fun w hw => (hf i w (hLD (hnear hv hw))).differentiableWithinAt
    have hm : MapsTo (f i) (ball v r) (closedBall (f i v) (2*M i)) := by
      intro w hw
      apply mem_closedBall.mpr
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans ((add_le_add (hb i w (hnear hv hw)) (hb i v (hbL hv))).trans_eq (two_mul _).symm)
    have h := Complex.norm_fderiv_le_div_of_mapsTo_ball hd hm hr
    exact h.trans_eq (by ring)
  exact (hasFDerivAt_tsum_of_isPreconnected (hM.mul_left (2/r)) isOpen_ball
    (convex_ball K r).isPreconnected (fun i w hw => (hf i w (hLD (hbL hw))).hasFDerivAt)
    derbound (mem_ball_self hr) (Summable.of_norm_bounded hM (fun i => hb i K hKL)) (mem_ball_self hr)).differentiableAt

theorem compact_fixed_particle_sites (n : ℕ) (hn : 0<n) {L : Set Coupling}
    (hL : IsCompact L) (hs : L⊆spectrumᶜ) :
    ∃ M : ℤ × ℤ→ℝ,Summable M ∧ ∀ i,∀ K∈L, ‖doubleSiteAt K (circleRadius K) n i.1.natAbs i.2.natAbs‖≤M i := by
  obtain ⟨V,_,hLV,r,hr,hr',C,hC,κ,_,hb⟩ := compact_chosen_site hL hs
  let D := C^n/(n.factorial:ℝ)*Real.exp (-κ*(n:ℝ)^2)
  have hD : 0≤D := by dsimp [D]; positivity
  refine ⟨fun u => D*siteEnvelope r u,(site_envelope_summable hr.le hr').mul_left D,?_⟩
  intro u K hK
  apply (hb K (hLV hK) n _ _).trans (mul_le_mul_of_nonneg_left _ hD)
  rw [siteEnvelope,←pow_add]
  exact pow_le_pow_of_le_one hr.le hr'.le (Nat.le_mul_of_pos_left _ hn)

/-- Each physical full-lattice F_N is jointly holomorphic at every coupling
in the complement of the entire real spectrum, including the axes. -/
theorem full_site_differentiable (n : ℕ) (hn : 0<n) {K : Coupling} (hK : K∉spectrum) :
    DifferentiableAt ℂ (fun J => fullSiteSum J n) K :=
  compact_series_differentiable Frontier.spectrum_isClosed.isOpen_compl
    (f:=fun (u : ℤ × ℤ) J => doubleSiteAt J (circleRadius J) n u.1.natAbs u.2.natAbs)
    (fun _ _ hJ => chosen_site_differentiable hJ _ _ _) (fun _ => compact_fixed_particle_sites n hn) K hK

theorem global_particle_differentiable (phase : Phase) (k : ℕ) {K : Coupling} (hK : K∈phaseDomain phase) :
    DifferentiableAt ℂ (globalParticle phase k) K := by
  let n := particleIndex phase k
  have hn : 0<n := by cases phase <;> simp [n,particleIndex]
  exact ((Branches.prefix_analytic phase K hK).differentiableAt.mul
    ((Branches.product_analytic K).differentiableAt.pow _)).mul
    (full_site_differentiable n hn (phase_in_complement phase hK))

/-- The entire first conjunct of Theorem 2.1(ii), on both complete domains. -/
theorem susceptibility_differentiable (phase : Phase) :
    DifferentiableOn ℂ (susceptibility phase) (phaseDomain phase) := by
  have ho : IsOpen (phaseDomain phase) := by cases phase <;>
    first | exact Exhaustion.coupling_domains.1 | exact Exhaustion.coupling_domains.2.1
  intro K hK
  apply DifferentiableAt.differentiableWithinAt
  refine compact_series_differentiable ho (f:=globalParticle phase)
    (fun k _ h => global_particle_differentiable phase k h) ?_ K hK
  intro L hL hs
  obtain ⟨M,hM,_,hb⟩ := compact_global_particle phase hL hs
  exact ⟨M,hM,hb⟩

end LinIsing.UISDC.InteriorSite
