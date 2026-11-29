import IsingCommon.UISDCEqualHolomorphicSeries
import IsingCommon.UISDCGibbsSeries

/-! Analytic identification of the low-temperature onsite contribution using
the published positive-temperature single-site correlation input. -/
noncomputable section
namespace LinIsing.UISDC.EqualRatio
open Set Targets InteriorSite
open scoped Topology BigOperators

def onsiteParticle (k : ℕ) (K : Coupling) : ℂ :=
  p K^(k+1)*doubleSiteAt K (circleRadius K) (2*k+2) 0 0

theorem compact_onsite {L : Set Coupling} (hL : IsCompact L) (hs : L⊆domainL) :
    ∃ M : ℕ→ℝ,Summable M ∧ ∀ k,∀ K∈L,‖onsiteParticle k K‖≤M k := by
  obtain ⟨V,_,hLV,r,_,_,C,hC,κ,hκ,hb⟩ := compact_chosen_site hL (hs.trans (phase_in_complement .low))
  obtain ⟨P,hP⟩ := hL.exists_bound_of_continuousOn (show ContinuousOn p L from fun t _ =>
    (Branches.product_analytic t).continuousAt.continuousWithinAt)
  let A := max 1 P
  let n := fun k : ℕ=>2*k+2
  have hA : 1≤A := le_max_left _ _
  have hi : Function.Injective n := by intro k l h;dsimp [n] at h;omega
  refine ⟨fun k=>(A*C)^(n k)/((n k).factorial:ℝ),(Real.summable_pow_div_factorial _).comp_injective hi,?_⟩
  intro k K hK
  have hpow : ‖p K‖^(k+1)≤A^(n k) := (pow_le_pow_left₀ (norm_nonneg _)
    ((hP K hK).trans (le_max_right _ _)) _).trans (pow_le_pow_right₀ hA (by dsimp [n];omega))
  have hd := hb K (hLV hK) (n k) 0 0
  simp only [Nat.zero_add,Nat.mul_zero,pow_zero,mul_one] at hd
  have hexp : Real.exp (-κ*((n k:ℕ):ℝ)^2)≤1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (sq_nonneg _))
  have hden : 0≤C^n k/((n k).factorial:ℝ) := by positivity
  have hsite := hd.trans (mul_le_of_le_one_right hden hexp)
  rw [onsiteParticle,norm_mul,norm_pow]
  apply (mul_le_mul hpow hsite (norm_nonneg _) (by positivity)).trans_eq
  dsimp only
  rw [mul_pow]
  ring

theorem onsite_analytic : AnalyticOnNhd ℂ lowOnsite (sliceRegion .low 1) := by
  have ho : IsOpen domainL := DomainTopology.low_open
  have hd (K : Coupling) (hK : K∈domainL) : DifferentiableAt ℂ (fun J=>∑' k,onsiteParticle k J) K := by
    apply compact_series_differentiable ho _ (fun _ hc hs=>compact_onsite hc hs) K hK
    intro k z hz
    exact ((Branches.product_analytic z).differentiableAt.pow _).mul
      (chosen_site_differentiable (phase_in_complement .low hz) _ _ _)
  have hopen : IsOpen (sliceRegion .low 1) := by
    rw [←(Lines.slice_interior one_pos .low).1]
    exact ho.preimage (continuous_iff_continuousAt.mpr (fun t=>(Lines.slice_analytic 1 t).continuousAt))
  apply DifferentiableOn.analyticOnNhd _ hopen
  intro t ht
  have hK : slice 1 t∈domainL := (Set.ext_iff.mp (Lines.slice_interior one_pos .low).1 t).mpr ht
  exact ((((Branches.prefix_analytic .low _ hK).differentiableAt.mul (hd _ hK)).comp t
    (Lines.slice_analytic 1 t).differentiableAt).differentiableWithinAt)

theorem onsite_real (input : External.publishedONGP) {x : ℝ} (hr : realPhase .low x x) :
    lowOnsite (2*(x:ℂ))=1-globalPrefix .low ((x:ℂ),(x:ℂ)) := by
  let K : Coupling := ((x:ℂ),(x:ℂ))
  let R := External.realP x x
  have hK : slice 1 (2*(x:ℂ))=K := by ext <;> simp [slice,K]
  have hp : p K=(R:ℂ) := by unfold K R p S T z w External.realP;push_cast;rfl
  have hR : 1<R := hr.2.2
  have hb : 0<1-(R^2)⁻¹ := by
    have h1 := one_lt_pow₀ hR (by decide : 2≠0)
    have hi := inv_lt_one_of_one_lt₀ h1
    linarith
  have hmag : (realSquaredMagnetization .low R:ℂ)=globalPrefix .low K := by
    unfold realSquaredMagnetization globalPrefix
    rw [Complex.ofReal_cpow hb.le]
    push_cast
    rw [hp]
  have h := Complex.hasSum_ofReal.mpr (External.ongp_origin input .low x x hr)
  have H : HasSum (fun k => globalPrefix .low K*onsiteParticle k K) (1-globalPrefix .low K) := by
    have hv : (1:ℂ)-globalPrefix .low K=((1-realSquaredMagnetization .low R:ℝ):ℂ) := by rw [Complex.ofReal_sub,Complex.ofReal_one,hmag]
    rw [hv]
    apply h.congr_fun
    intro k
    have hsite := PhysicalResidues.physical_real_site .low hr (particleIndex .low k) (0,0)
    have hpre := Gibbs.physical_series_prefix .low hr k
    change globalPrefix .low K*(p K^(k+1)*doubleSiteAt K (circleRadius K) (2*k+2) 0 0)=_
    rw [←mul_assoc,←hpre,Complex.ofReal_mul,mul_assoc]
    exact congrArg (_*·) hsite
  rw [lowOnsite,hK]
  rw [←tsum_mul_left]
  exact H.tsum_eq

theorem manuscript_low_onsite (input : External.publishedONGP) :
    ∀ t∈sliceRegion .low 1,lowOnsite t=1-(1-((Complex.sinh t)^4)⁻¹)^(1/4:ℂ) := by
  let L := sliceRegion .low 1
  let P := fun t : ℂ => 1-globalPrefix .low (slice 1 t)
  have map (t : ℂ) (ht : t∈L) : slice 1 t∈domainL :=
    (Set.ext_iff.mp (Lines.slice_interior one_pos .low).1 t).mpr ht
  have hP : AnalyticOnNhd ℂ P L := fun t ht=>analyticAt_const.sub
    ((Branches.prefix_analytic .low _ (map t ht)).comp_of_eq (Lines.slice_analytic 1 t) rfl)
  have hreal {x : ℝ} (hx : x∈Ioo (2:ℝ) 3) : realPhase .low (x/2) (x/2) := by
    have hx' : 0<x := by linarith [hx.1]
    have hsin : 1<Real.sinh x := by linarith [Real.self_le_sinh_iff.mpr hx'.le,hx.1]
    exact ⟨half_pos hx',half_pos hx',by rw [show 2*(x/2)=x by ring];nlinarith [mul_lt_mul_of_pos_left hsin (zero_lt_one.trans hsin)]⟩
  have eK (x : ℝ) : slice 1 (x:ℂ)=(((x/2:ℝ):ℂ),((x/2:ℝ):ℂ)) := by simp [slice]
  have hI : ∀ x∈Ioo (2:ℝ) 3,(x:ℂ)∈L := by
    intro x hx
    apply (Set.ext_iff.mp (Lines.slice_interior one_pos .low).1 x).mp
    change slice 1 (x:ℂ)∈domainL
    rw [eK]
    exact (Components.real_point_mem .low (hreal hx))
  have hR : ∀ x∈Ioo (2:ℝ) 3,lowOnsite (x:ℂ)=P (x:ℂ) := by
    intro x hx
    have h := onsite_real input (hreal hx)
    have he : 2*((x/2:ℝ):ℂ)=(x:ℂ) := by push_cast;ring
    simpa only [he,P,eK] using h
  have he := IsingBulk.Anisotropic.analytic_eqOn_of_real_interval onsite_analytic hP
    (Lines.slice_topology one_pos .low).1.isPreconnected (by norm_num : (2:ℝ)<3) hI hR
  intro t ht
  rw [he ht]
  dsimp only [P,globalPrefix]
  rw [(diagonal_coefficients t).2.2.2,←pow_mul]

end LinIsing.UISDC.EqualRatio
