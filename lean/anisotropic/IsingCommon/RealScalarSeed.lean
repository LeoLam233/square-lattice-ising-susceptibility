import IsingCommon.RealPairEquality
import IsingCommon.RealFiniteGHS
import IsingCommon.UISDCManuscriptFieldResponse

/-! Both manuscripts reduced to ONE scalar periodic expansion. The axis
limit proof is reproduced from this project's ManuscriptPlaneIdentification
so the shorter paper need not depend on the long paper's proof graph. -/
namespace LinIsing.UISDC.RealSpin
noncomputable section
open RealPlane BoundaryJets.Physical Filter External MeasureTheory
open scoped BigOperators Topology


theorem scalar_axis_limit {phase : Phase} {x y : ℝ} (h : realPhase phase x y)
    (ff : PlaneFormFactorsAt phase x y) :
    Tendsto (fun n : ℕ => planePair x y ((n : ℤ),0)) atTop
      (𝓝 (realSquaredMagnetization phase (realP x y))) := by
  obtain ⟨r,hr,h1,M,hM,hM₀,hb⟩ := Gibbs.real_site_majorant phase h
  let d := realSquaredMagnetization phase (realP x y)
  have estimate (v : LatticeSite) : ‖planePair x y v - d‖ ≤ (∑' k,M k)*r^(Gibbs.distanceIndex v) := by
    let f := fun k : ℕ => realPrefix phase (realP x y)*publishedSiteParticle x y v (particleIndex phase k)
    have hm := hM.mul_right (r^(Gibbs.distanceIndex v))
    have hn : Summable (fun k => ‖f k‖) := hm.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by simpa [f,Real.norm_eq_abs] using hb k v)
    have hv : ∑' k,f k=planePair x y v-d := (ff v).2.2.tsum_eq
    rw [← hv]
    apply (norm_tsum_le_tsum_norm hn).trans
    rw [←tsum_mul_right]
    exact hn.tsum_le_tsum (fun k => by simpa [f,Real.norm_eq_abs] using hb k v) hm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun n => by simpa [Gibbs.distanceIndex,d] using estimate ((n:ℤ),0))
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le h1).const_mul (∑' k,M k)

def ScalarExpansion : Prop := ∀ q x y, realPhase q x y → OrderedPlaneSeries q x y

theorem scalar_ff (F : ScalarExpansion) (q : Phase) (x y : ℝ) (h : realPhase q x y) :
    PlaneFormFactorsAt q x y := by
  apply unordered_plane_series (F q x y h)
  obtain ⟨r,_,_,M,hM,_,hb⟩ := Gibbs.real_site_majorant q h
  intro v
  apply Summable.of_norm
  exact (hM.mul_right (r^Gibbs.distanceIndex v)).of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun k=>by simpa only [Real.norm_eq_abs] using hb k v)

theorem physical_seed (F : ScalarExpansion) : publishedONGP := by
  intro q x y h
  have ff := scalar_ff F q x y h
  have he := Edges.all_pairs h (scalar_ff F q)
  obtain ⟨μ,hp,hμ,_,m,hm,hmt,hct⟩ := Plus.state_and_cluster h.1.le h.2.1.le
  let _ := hp.1
  have e (v) : planePair x y v = correlation μ v := (he v).trans (hμ.pair_eq h.1.le h.2.1.le v).symm
  have ha := scalar_axis_limit h ff
  simp_rw [e] at ha
  have hm2 := tendsto_nhds_unique hct ha
  refine ⟨?_,μ,hp,fun v => ?_⟩
  · rwa [← hm2, Real.sqrt_sq hm]
  · simpa only [e] using (ff v).2.2

open EnergyField Set

theorem field_of_scalar (F : ScalarExpansion)
    (phase : Phase) {β Jx Jy : ℝ} (hβ : 0<β) (hx : 0<Jx) (hy : 0<Jy)
    (hph : realPhase phase (β*Jx) (β*Jy)) :
    let m:=thermalMagnetization β Jx Jy
    let χ:=β*(∑' v,realConnected phase (β*Jx) (β*Jy) v)
    (∀ u,Tendsto (boxMean β Jx Jy (fun _=>u) 0) atTop (𝓝 (m u))) ∧
    susceptibility phase (((β*Jx:ℝ):ℂ),((β*Jy:ℝ):ℂ)) =
      ((∑' v,realConnected phase (β*Jx) (β*Jy) v:ℝ):ℂ) ∧
    match phase with
    | .high => HasDerivAt m χ 0
    | .low => HasDerivWithinAt m χ (Ici 0) 0 :=
  EnergyField.energy_field_derivative (physical_seed F) Four.finite_graph_ghs phase hβ hx hy hph

theorem slice_of_scalar (F : ScalarExpansion)
    (phase : Phase) {t J r : ℝ} (ht : 0<t) (hJ : 0<J) (hr : 0<r)
    (hph : realPhase phase (t/2) (r*t/2)) :
    let β:=t/(2*J)
    let m:=thermalMagnetization β J (r*J)
    let χ:=β*∑' v,realConnected phase (t/2) (r*t/2) v
    (∀ u,Tendsto (boxMean β J (r*J) (fun _=>u) 0) atTop (𝓝 (m u))) ∧
      energySusceptibility phase r J (t:ℂ)=(χ:ℂ) ∧
      match phase with
      | .high => HasDerivAt m χ 0
      | .low => HasDerivWithinAt m χ (Ici 0) 0 :=
  EnergyField.temperature_slice_energy (physical_seed F) Four.finite_graph_ghs phase ht hJ hr hph

end
end LinIsing.UISDC.RealSpin
