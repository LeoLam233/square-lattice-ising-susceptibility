import IsingCommon.ManuscriptPeriodicModel
import IsingCommon.UISDCEqualProofPhysicalSeed
import IsingCommon.UISDCEqualProofExternalGraph
import IsingCommon.UISDCManuscriptFieldResponse
import IsingCommon.ISOPhysicalSum
import IsingCommon.ISOPhysicalMain

/-! The isotropic site and field identifications from statements concerning only
isotropic real couplings. The square-box field derivative is proved here from
finite-graph GHS and the zero-field spin moments. -/
noncomputable section
namespace LinIsing.UISDC.IsotropicResponse
open Filter Set RealPlane EqualRatio EnergyField BoundaryJets.Physical
open scoped Topology BigOperators

def PeriodicExpansion : Prop :=
  ∀ p : Phase, ∀ s : ℝ, s ∈ ISO.realInterval (shortPhase p) →
    OrderedPlaneSeries p (ISO.reducedCoupling s) (ISO.reducedCoupling s)

/-- Benettin--Gallavotti--Jona-Lasinio--Stella (1.1), (1.6), (3.1)--(3.5).
The finite-pair limit and the spontaneous magnetization have no field derivatives. -/
def IsotropicBoundaryValues : Prop :=
  ∀ p : ISO.Phase, ∀ s : ℝ, s ∈ ISO.realInterval p →
    let x := ISO.reducedCoupling s
    (∀ v, Tendsto (ISO.finitePair s v) atTop (𝓝 (planePair x x v))) ∧
    Tendsto (External.plusMean x x) atTop (𝓝 (Real.sqrt (ISO.magnetizationSquared p s)))

theorem isotropic_plane_series (ff : PeriodicExpansion) {p : Phase} {s : ℝ}
    (hs : s ∈ ISO.realInterval (shortPhase p)) :
    PlaneFormFactorsAt p (ISO.reducedCoupling s) (ISO.reducedCoupling s) := by
  apply unordered_plane_series (ff p s hs)
  let ν := shortPhase p
  let x := ISO.reducedCoupling s
  let E := ISO.energy (s:ℂ)
  have he : E = ((s+s⁻¹:ℝ):ℂ) := by simp [E,ISO.energy]
  have hreal := ISO.energy_real_gt_two hs
  have hslit : E ∈ ISO.slitEnergySet := by
    rw [he]
    exact Or.inr (hreal.trans_le (le_abs_self _))
  have ha := ISO.physical_order_site_absolute (ISO.particleNumber ν)
    (ISO.physical_phase_order_positive ν) (ISO.physical_phase_order_injective ν) hslit
  have hscaled := ha.of_norm.mul_left (ISO.prefactor ν (s:ℂ))
  have hp := (diagonal_spectral_data hs).2.2.2.1
  have hi (k : ℕ) : particleIndex p k = ISO.particleNumber ν k := by
    cases p <;> simp [ν,shortPhase,particleIndex,ISO.particleNumber,Nat.mul_add]
  intro v
  have inj : Function.Injective (fun k : ℕ => (k,v)) := fun _ _ h => congrArg Prod.fst h
  apply Complex.summable_ofReal.mp
  apply (hscaled.comp_injective inj).congr
  intro k
  change ISO.prefactor ν (s:ℂ)*ISO.siteCoefficient (ISO.particleNumber ν k) v.1.natAbs v.2 E = _
  rw [Complex.ofReal_mul,hp,diagonal_published_site hs,hi]
  change ISO.prefactor ν (s:ℂ) * ISO.siteCoefficient (ISO.particleNumber ν k) v.1.natAbs v.2 E =
    ISO.prefactor ν (s:ℂ) * ISO.cosineSite (ISO.particleNumber ν k) v.1.natAbs v.2 E
  rw [he,ISO.cosineSite_eq_siteCoefficient _ _ hreal]

theorem site_expansion (ff : PeriodicExpansion) (bc : IsotropicBoundaryValues) :
    ISO.PublishedSiteExpansion := by
  intro phase s hs v
  let ν : Phase := match phase with | .high => .high | .low => .low
  have hphase : shortPhase ν = phase := by cases phase <;> rfl
  have hs' : s ∈ ISO.realInterval (shortPhase ν) := by rwa [hphase]
  let x := ISO.reducedCoupling s
  obtain ⟨_,_,_,hp,hmag⟩ := diagonal_spectral_data hs'
  change (External.realPrefix ν (External.realP x x):ℂ)=ISO.prefactor (shortPhase ν) (s:ℂ) at hp
  change realSquaredMagnetization ν (External.realP x x)=ISO.magnetizationSquared (shortPhase ν) s at hmag
  have hi (m : ℕ) : particleIndex ν m = ISO.particleNumber phase m := by
    cases phase <;> simp [ν,particleIndex,ISO.particleNumber,Nat.mul_add]
  refine ⟨planePair x x v,(bc phase s hs).1 v,?_⟩
  have hsum := Complex.hasSum_ofReal.mpr ((isotropic_plane_series ff hs' v).2.2)
  rw [← hphase,← hmag,hphase]
  apply hsum.congr_fun
  intro m
  rw [Complex.ofReal_mul,hp,hphase,diagonal_published_site hs',hi]

theorem fixed_field_slope (ghs : Graph.publishedFiniteGraphGHS) {β J : ℝ} (hβ : 0<β) (hJ : 0<J)
    (sum : Summable (plusCovariance β J J (fun _=>0) 0)) :
    let m := fun u => plusMean β J J (fun _=>u) 0
    let L := β*∑' v,plusCovariance β J J (fun _=>0) 0 v
    HasDerivWithinAt m L (Ioi 0) 0 ∧ (m 0=0 → HasDerivAt m L 0) := by
  dsimp only
  have slopes : Tendsto (fun n=>β*∑ i:squareBox n,plusCovariance β J J (fun _=>0) 0 i) atTop
      (𝓝 (β*∑' v,plusCovariance β J J (fun _=>0) 0 v)) := by
    apply Filter.Tendsto.const_mul
    simp only [Finset.sum_coe_sort]
    exact sum.hasSum.comp (tendsto_atTop.mpr Gibbs.finite_in_box : Tendsto squareBox atTop atTop)
  have right : HasDerivWithinAt (fun u=>plusMean β J J (fun _=>u) 0)
      (β*∑' v,plusCovariance β J J (fun _=>0) 0 v) (Ioi 0) 0 := by
    apply IsingBulk.Anisotropic.FormFactors.uniform_field_right_derivative _
      (fun n=>changedMean β (β*J) (β*J) (squareBox n))
      (fun n=>β*∑ i:squareBox n,plusCovariance β J J (fun _=>0) 0 i) _
    · intro n
      simpa only [zero_mul] using (genuine_local_field ghs hβ hJ.le hJ.le (squareBox n) (u:=0) le_rfl).1
    · exact fun n u hu => (genuine_local_field ghs hβ hJ.le hJ.le (squareBox n) hu.le).2
    · exact fun n => genuine_local_slope ghs hβ hJ.le hJ.le _
    · exact slopes
    · exact fun _ hu => plus_uniform_secant ghs hβ hJ.le hJ.le hu sum
  refine ⟨right, fun hz => ?_⟩
  have flip (u : ℝ) : -plusMean β J J (fun _=>-u) 0 ≤ plusMean β J J (fun _=>u) 0 :=
    le_of_tendsto_of_tendsto' (signed_box_limit hβ hJ.le hJ.le (fun _=>-u) 0).neg
      (signed_box_limit hβ hJ.le hJ.le _ 0) (reflected_plus_order hβ.le hJ.le hJ.le u)
  apply two_sided_from_flip hz right flip (fun n=>changedMean β (β*J) (β*J) (squareBox n)) _ slopes
  intro n
  refine ⟨?_,genuine_local_slope ghs hβ hJ.le hJ.le _,fun u hu=>negative_local_upper hβ hJ.le hJ.le _ hu.le⟩
  simpa [hz] using (genuine_local_field ghs hβ hJ.le hJ.le (squareBox n) (u:=0) le_rfl).1

theorem energy_response (sites : ISO.PublishedSiteExpansion) (bc : IsotropicBoundaryValues)
    (source : Graph.publishedSimpleGraphGHS) : ISO.PublishedEnergyResponse := by
  let ghs := Graph.simpleGraph_iff_labelled.mp source
  intro J hJ p s hs
  let β := ISO.realBeta J s
  let x := ISO.reducedCoupling s
  have hspos : 0<s := by cases p with
                           | high => exact (show s∈Ioo (0:ℝ) 1 from hs).1
                           | low => exact zero_lt_one.trans (show 1<s from hs)
  have hβ : 0<β := div_pos (Real.arsinh_pos_iff.mpr hspos) (mul_pos two_pos hJ)
  have hex : β*J=x := by dsimp [β,x,ISO.realBeta,ISO.reducedCoupling]; field_simp
  have hx : 0≤x := hex ▸ (mul_pos hβ hJ).le
  let M := Real.sqrt (ISO.magnetizationSquared p s)
  have hm := (bc p s hs).2
  have hm2 : M*M=ISO.magnetizationSquared p s := by
    apply (pow_two M).symm.trans
    apply Real.sq_sqrt
    cases p with
    | high => exact le_rfl
    | low =>
      change 0 ≤ (1 - s⁻¹^4)^(1/4:ℝ)
      have hinv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt (show 1<s from hs))
      exact Real.rpow_nonneg (sub_nonneg.mpr (pow_le_one₀ (inv_nonneg.mpr hspos.le) hinv)) _
  have covar : plusCovariance β J J (fun _=>0) 0 = ISO.realConnected p s := by
    funext v
    apply tendsto_nhds_unique (boxCovariance_tendsto_plusCovariance (Graph.squareBox_GHS ghs)
      hβ hJ.le hJ.le (fun _=>0) (fun _=>le_rfl) 0 v)
    obtain ⟨c,ht,_⟩ := sites p s hs v
    have hpair : Tendsto (finiteTwoSpin x x v) atTop (𝓝 c) :=
      ht.congr (fun n => diagonal_finite_pair s v n)
    have hcoord (z : LatticeSite) := Gibbs.coordinate_mean_limit hx hx hm z
    have hcov := hpair.sub ((hcoord 0).mul (hcoord v))
    change Tendsto _ _ (𝓝 (c-M*M)) at hcov
    rw [hm2] at hcov
    simp only [ISO.realConnected,ISO.infinitePair,ht.limUnder_eq]
    apply hcov.congr
    intro n
    rw [physical_box_covariance,hex]
  have ha := (ISO.physical_reduced_identification sites p s hs).1
  have slopes := fixed_field_slope ghs hβ hJ (covar ▸ ha)
  have seq (u : ℝ) : boxMean β J J (fun _=>u) 0 = ISO.finiteMagnetization J s u :=
    funext fun n => (diagonal_finite_field s J u hJ.ne' n).symm
  have lims (u : ℝ) := (signed_box_limit hβ hJ.le hJ.le (fun _=>u) 0)
  have mfun : (fun u=>plusMean β J J (fun _=>u) 0) = ISO.infiniteMagnetization J s := by
    funext u
    exact ((lims u).limUnder_eq).symm.trans (congrArg (limUnder atTop) (seq u))
  have boxes (u : ℝ) : ∃ m, Tendsto (ISO.finiteMagnetization J s u) atTop (𝓝 m) :=
    ⟨_,(seq u) ▸ lims u⟩
  dsimp only at slopes
  rw [mfun,covar] at slopes
  cases p with
  | low => exact ⟨Eventually.of_forall boxes,slopes.1.Ici_of_Ioi⟩
  | high =>
    refine ⟨Eventually.of_forall boxes,slopes.2 ?_⟩
    have hspin (n : ℕ) : ISO.finiteMagnetization J s 0 n = External.plusMean x x n := by
      rw [diagonal_finite_field s J 0 hJ.ne' n,isingExpectation_beta_scaling]
      change isingExpectation _ 1 (β*J) (β*J) _ _=_
      simp only [hex,mul_zero]
      rfl
    have h := hm.congr (fun n => (hspin n).symm)
    simp only [ISO.magnetizationSquared,Real.sqrt_zero] at h
    exact (congrFun mfun 0).trans h.limUnder_eq

theorem physical_identifications (ff : PeriodicExpansion) (bc : IsotropicBoundaryValues)
    (source : Graph.publishedSimpleGraphGHS) : ISO.PublishedSiteExpansion ∧ ISO.PublishedEnergyResponse :=
  ⟨site_expansion ff bc, energy_response (site_expansion ff bc) bc source⟩

/-- The real physical identifications and the complex conclusions are read at
the same isotropic parameters and the same temperature and field normalizations. -/
theorem manuscript_from_sources (ff : PeriodicExpansion) (bc : IsotropicBoundaryValues)
    (source : Graph.publishedSimpleGraphGHS) :
    (∀ p s, s ∈ ISO.realInterval p → Summable (ISO.realConnected p s) ∧
      (ISO.realSusceptibility p s : ℂ) = ISO.reduced p s) ∧
    (∀ J : ℝ, 0<J → ∀ p s, s ∈ ISO.realInterval p →
      (ISO.realFieldResponse p J s : ℂ) = ISO.highBeta J s * ISO.reduced p s) ∧
    ISO.MainContract := by
  obtain ⟨sites,field⟩ := physical_identifications ff bc source
  exact ⟨ISO.physical_main.1 sites, ISO.physical_main.2.1 sites field, ISO.physical_main.2.2⟩

end LinIsing.UISDC.IsotropicResponse
