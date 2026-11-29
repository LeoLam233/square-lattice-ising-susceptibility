import IsingCommon.UISDCGibbsClustering
import IsingCommon.UISDCBranches

/-! The susceptibility of the same homogeneous Gibbs state as the published
seed. The identification with the fixed-plus finite-volume limit is separate. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Set Filter MeasureTheory BoundaryJets.Physical
open scoped Topology BigOperators

theorem physical_series_prefix (phase : Phase) {x y : ℝ} (h : realPhase phase x y) (k : ℕ) :
    let K : Coupling := ((x:ℂ),(y:ℂ))
    (External.realPrefix phase (External.realP x y):ℂ) * p K^((particleIndex phase k:ℂ)/2) =
      globalPrefix phase K * p K^(match phase with | .high => k | .low => k+1) := by
  let P := External.realP x y
  let K : Coupling := ((x:ℂ),(y:ℂ))
  have hp : p K=(P:ℂ) := by
    unfold p S T z w K P External.realP
    push_cast
    rfl
  have hP : 0<P := mul_pos (Real.sinh_pos_iff.mpr (by linarith [h.1])) (Real.sinh_pos_iff.mpr (by linarith [h.2.1]))
  obtain ⟨b,_,hr,hb,_⟩ := Branches.positive_restriction phase h
  change Branches.radicand phase K=(b:ℂ) at hr
  change ((External.realPrefix phase P):ℂ)*p K^((particleIndex phase k:ℂ)/2)=globalPrefix phase K*p K^_
  rw [hb,hp,show (particleIndex phase k:ℂ)/2=(((particleIndex phase k:ℝ)/2:ℝ):ℂ) by push_cast; rfl,
    ←Complex.ofReal_cpow hP.le,←Complex.ofReal_mul,←Complex.ofReal_pow,←Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  cases phase with
  | high =>
    have e : 1-P^2=b := by
      apply Complex.ofReal_injective
      simpa only [Branches.radicand,←hp,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow] using hr
    simp only [External.realPrefix,particleIndex,e,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    rw [mul_assoc,←Real.rpow_add hP]
    ring_nf
    rw [Real.rpow_natCast]
  | low =>
    have e : 1-P⁻¹^2=b := by
      apply Complex.ofReal_injective
      simpa only [Branches.radicand,hp,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_inv,inv_pow] using hr
    simp only [External.realPrefix,particleIndex,e,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    rw [show (2*(k:ℝ)+2)/2=(↑(k+1:ℕ):ℝ) by push_cast;ring,Real.rpow_natCast]

theorem homogeneous_susceptibility (phase : Phase) {x y : ℝ} (h : realPhase phase x y)
    {μ : Measure External.Configuration}
    (hs : ∀ v,HasSum (fun k : ℕ => External.realPrefix phase (External.realP x y)*
      External.publishedSiteParticle x y v (particleIndex phase k)) (connectedValue phase x y μ v)) :
    Summable (fun v => |connectedValue phase x y μ v|) ∧
    susceptibility phase ((x:ℂ),(y:ℂ))=((∑' v,connectedValue phase x y μ v:ℝ):ℂ) := by
  let K : Coupling := ((x:ℂ),(y:ℂ))
  let f := fun t : ℕ×LatticeSite => External.realPrefix phase (External.realP x y)*
    External.publishedSiteParticle x y t.2 (particleIndex phase t.1)
  obtain ⟨r,hr,h1,M,hM,hM₀,hb⟩ := real_site_majorant phase h
  have hz := InteriorSite.site_envelope_summable hr.le h1
  have he := hM.mul_of_nonneg hz hM₀ (fun v => mul_nonneg (pow_nonneg hr.le v.1.natAbs) (pow_nonneg hr.le v.2.natAbs))
  have hnorm : Summable (fun t => ‖f t‖) := by
    apply he.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro t
    simpa only [f,Real.norm_eq_abs,InteriorSite.siteEnvelope,distanceIndex,pow_add] using hb t.1 t.2
  have hf := hnorm.of_norm
  have hswap : HasSum (fun t : LatticeSite×ℕ => f (t.2,t.1)) (∑' t,f t) :=
    (Equiv.prodComm LatticeSite ℕ).hasSum_iff.mpr hf.hasSum
  have hsite := hswap.prod_fiberwise hs
  refine ⟨hsite.summable.abs,?_⟩
  let g := fun t : ℕ×LatticeSite => (f t:ℂ)
  have hg : HasSum g ((∑' t,f t:ℝ):ℂ) := Complex.hasSum_ofReal.mpr hf.hasSum
  have hord (k : ℕ) : HasSum (fun v => g (k,v)) (globalParticle phase k K) := by
    let n := particleIndex phase k
    let a := fun v : LatticeSite => doubleSiteAt K (circleRadius K) n v.1.natAbs v.2.natAbs
    let c := globalPrefix phase K * p K^(match phase with | .high => k | .low => k+1)
    have ha : Summable (fun v => ‖a v‖) := InteriorSite.chosen_site_summable (K:=K) (n:=n) (Components.real_point_out phase h) (particle_positive phase k).ne'
    have ht : HasSum a (fullSiteSum K n) := ha.of_norm.hasSum
    have heq (v : LatticeSite) : g (k,v)=(globalPrefix phase K * p K^(match phase with | .high => k | .low => k+1))*
        doubleSiteAt K (circleRadius K) n v.1.natAbs v.2.natAbs := by
      change ((External.realPrefix phase (External.realP x y)*External.publishedSiteParticle x y v n:ℝ):ℂ)=_
      rw [Complex.ofReal_mul,←PhysicalResidues.physical_real_site phase h n v,←mul_assoc]
      exact congrArg (fun z : ℂ => z*a v) (physical_series_prefix phase h k)
    exact (ht.mul_left c).congr_fun heq
  exact (hg.prod_fiberwise hord).tsum_eq.trans (congrArg Complex.ofReal hsite.tsum_eq.symm)

end LinIsing.UISDC.Gibbs
