import IsingCommon.RealPeriodicComparison
import IsingCommon.RealHardPins
import IsingCommon.UISDCParticleMajorants
import IsingCommon.UISDCComponents
import Mathlib.Analysis.Normed.Group.Tannery
import IsingCommon.UISDCGibbsSeries
import IsingCommon.UISDCJointSite

/-! A consequence of the scalar expansion, independent of any boundary
identification: continuity of each periodic two-point limit at positive
noncritical couplings. We use the already established local normal
convergence estimates on the manuscript's complex contours. -/
namespace LinIsing.UISDC.RealSpin.Plane
noncomputable section
open RealPlane External Filter Set BoundaryJets.Physical Gibbs InteriorSite
open scoped BigOperators Topology

def seriesAt (q : Phase) (v : LatticeSite) (K : Coupling) (k : ℕ) :=
  globalPrefix q K * p K ^ (match q with | .high => k | .low => k+1) *
    doubleSiteAt K (circleRadius K) (particleIndex q k) v.1.natAbs v.2.natAbs

def sumAt (q : Phase) (v : LatticeSite) (K : Coupling) := ∑' k, seriesAt q v K k

theorem sumAt_continuous (q : Phase) (v : LatticeSite) {K : Coupling}
    (hK : K ∈ phaseDomain q) : ContinuousAt (sumAt q v) K := by
  have hk : K ∉ spectrum := phase_in_complement q hK
  obtain ⟨V,hV,hKV,r,hr,h1,C,hC,κ,hκ,hb⟩ :=
    compact_chosen_site isCompact_singleton (singleton_subset_iff.mpr hk)
  have hp := (Branches.product_analytic K).continuousAt
  have hu := (Branches.prefix_analytic q K hK).continuousAt
  let P := ‖p K‖+1
  let U := ‖globalPrefix q K‖+1
  have hP : 1 ≤ P := le_add_of_nonneg_left (norm_nonneg _)
  have hU : 0 ≤ U := add_nonneg (norm_nonneg _) zero_le_one
  have hP' : ∀ᶠ J in 𝓝 K, ‖p J‖ < P := hp.norm.eventually
    (gt_mem_nhds (show ‖p K‖ < P from lt_add_one _))
  have hU' : ∀ᶠ J in 𝓝 K, ‖globalPrefix q J‖ < U := hu.norm.eventually
    (gt_mem_nhds (show ‖globalPrefix q K‖ < U from lt_add_one _))
  let B := fun k => U * ((P*C)^particleIndex q k/((particleIndex q k).factorial:ℝ))
  have hs : Summable B := ((Real.summable_pow_div_factorial (P*C)).comp_injective
    (particle_injective q)).mul_left U
  have ht (k) : Tendsto (fun J => seriesAt q v J k) (𝓝 K) (𝓝 (seriesAt q v K k)) :=
    ((hu.mul (hp.pow _)).mul
      (chosen_site_differentiable hk (particleIndex q k) v.1.natAbs v.2.natAbs).continuousAt).tendsto
  apply tendsto_tsum_of_dominated_convergence hs ht
  filter_upwards [hP', hU', hV.mem_nhds (hKV (mem_singleton K))] with J hj hu' hJ k
  let n := particleIndex q k
  let j := match q with | .high => k | .low => k+1
  have hjn : j ≤ n := by cases q <;> dsimp [j,n,particleIndex] <;> omega
  have hpow : ‖p J‖^j ≤ P^n := (pow_le_pow_left₀ (norm_nonneg _) hj.le _).trans
    (pow_le_pow_right₀ hP hjn)
  have hg : Real.exp (-κ*(n:ℝ)^2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (sq_nonneg _))
  have hm : ‖doubleSiteAt J (circleRadius J) n v.1.natAbs v.2.natAbs‖ ≤ C^n/(n.factorial:ℝ) :=
    (hb J hJ n _ _).trans ((mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hr.le h1.le)).trans (mul_le_of_le_one_right (by positivity) hg))
  change ‖globalPrefix q J * p J ^ j *
    doubleSiteAt J (circleRadius J) n v.1.natAbs v.2.natAbs‖ ≤ _
  rw [norm_mul, norm_mul, norm_pow]
  apply (mul_le_mul (mul_le_mul hu'.le hpow (by positivity) hU) hm
    (norm_nonneg _) (mul_nonneg hU (pow_nonneg (zero_le_one.trans hP) _))).trans_eq
  dsimp only [B,n]
  rw [mul_pow]
  ring

theorem sumAt_real {q : Phase} {x y : ℝ} (h : realPhase q x y)
    (ff : PlaneFormFactorsAt q x y) (v : LatticeSite) :
    sumAt q v ((x:ℂ),(y:ℂ)) = ((planePair x y v - realSquaredMagnetization q (realP x y) : ℝ) : ℂ) := by
  have hs := Complex.hasSum_ofReal.mpr (ff v).2.2
  apply HasSum.tsum_eq
  apply hs.congr_fun
  intro k
  unfold seriesAt
  rw [Complex.ofReal_mul, ← PhysicalResidues.physical_real_site q h, ← mul_assoc,
    physical_series_prefix q h]
  rfl

theorem periodic_onsite (x y : ℝ) (w l : ℕ) : periodicPair x y 0 w l = 1 := by
  rw [Edges.periodic_eq, map_zero]
  have e : (fun σ : Rectangle w l → Bool => Graph.sgn σ 0 * Graph.sgn σ 0) =
      fun _ => (1:ℝ) := by
    funext σ
    cases h : σ 0 <;> simp [Graph.sgn,h]
  rw [e,Two.avg_const]

theorem plane_onsite {q : Phase} {x y : ℝ} (ff : PlaneFormFactorsAt q x y) :
    planePair x y 0 = 1 := by
  have e (w) : cylinderPair x y 0 w = 1 := by
    apply tendsto_nhds_unique ((ff 0).1 w)
    change Tendsto (fun l => periodicPair x y 0 w l) atTop (𝓝 1)
    simp_rw [periodic_onsite]
    exact tendsto_const_nhds
  apply tendsto_nhds_unique (ff 0).2.1
  change Tendsto (fun w => cylinderPair x y 0 w) atTop (𝓝 1)
  simp_rw [e]
  exact tendsto_const_nhds

theorem real_open (q : Phase) : IsOpen {r : ℝ × ℝ | realPhase q r.1 r.2} := by
  have c : Continuous (fun r : ℝ × ℝ => realP r.1 r.2) := by unfold realP; fun_prop
  have x : IsOpen {r : ℝ × ℝ | 0 < r.1} := isOpen_lt continuous_const continuous_fst
  have y : IsOpen {r : ℝ × ℝ | 0 < r.2} := isOpen_lt continuous_const continuous_snd
  cases q with
  | high => exact x.inter (y.inter ((isOpen_lt continuous_const c).inter (isOpen_lt c continuous_const)))
  | low => exact x.inter (y.inter (isOpen_lt continuous_const c))

theorem scalar_continuity {q : Phase} {x y : ℝ} (h : realPhase q x y)
    (ff : ∀ u v, realPhase q u v → PlaneFormFactorsAt q u v) (a : LatticeSite) :
    ContinuousAt (fun r : ℝ × ℝ => planePair r.1 r.2 a) (x,y) := by
  let K := fun r : ℝ × ℝ => ((r.1:ℂ),(r.2:ℂ))
  have hk : Continuous K := by unfold K; fun_prop
  let F := fun J => 1 + (sumAt q a J).re - (sumAt q 0 J).re
  have hc : ContinuousAt (fun r => F (K r)) (x,y) := by
    have hc' (v) : ContinuousAt (fun r => (sumAt q v (K r)).re) (x,y) :=
      Complex.continuous_re.continuousAt.comp
        ((sumAt_continuous q v (Components.real_point_mem q h)).comp (f:=K) (x:=(x,y)) hk.continuousAt)
    exact (continuousAt_const.add (hc' a)).sub (hc' 0)
  apply hc.congr_of_eventuallyEq
  filter_upwards [(real_open q).mem_nhds h] with r hr
  dsimp only [F,K]
  rw [sumAt_real hr (ff _ _ hr), sumAt_real hr (ff _ _ hr), plane_onsite (ff _ _ hr)]
  simp only [Complex.ofReal_re]
  ring

end
end LinIsing.UISDC.RealSpin.Plane
