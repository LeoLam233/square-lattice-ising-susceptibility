import IsingCommon.UISDCLocalWindingPairRelative
import IsingCommon.UISDCLocalUniformMiddle

/-! Specialize the true two-winding relative estimate to every large
middle jet and to each member of the prescribed particle sequence at
its single original nearest-saddle derivative order. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular BoundaryJets.NegativeEdge
open scoped Topology

def realWindingContribution {s d : ℕ} (F : Family s) (η : Fin s→ℂ) (j : ℕ) (σ : ℝ)
    (q : ℂ) (T : complexPlane (d+1)→ℂ) : ℂ :=
  ∫ v in windingRegion d σ,windingDensity F η j q T v ∂independentMeasure d

theorem actual_middle_winding_pair {s : ℕ} {F : Family s} (hF : Admissible F)
    {η : Fin s→ℂ} (hη : η∈parameterSet F) {θ : ℝ} (hθ : 0<θ) :
    ∃ σ>0,∃ C>0,∀ᶠ j : ℕ in atTop,∀ d : ℕ,Odd (d+1) → middle θ (d+1) j →
      ∃ T : complexPlane (d+1)→ℂ,AnalyticOnNhd ℂ T (shapeBall (d+1) σ) ∧
        (∀ v∈windingRegion d σ,windingField F η (complexify v:Fin (d+1)→ℂ) (T (complexify v))=0) ∧
        IntegrableOn (windingDensity F η j (windingCenter (d+1)) T) (windingRegion d σ) (independentMeasure d) ∧
        IntegrableOn (windingDensity F η j (-windingCenter (d+1)) (fun w => T (-w))) (windingRegion d σ) (independentMeasure d) ∧
        model F η (d+1) j≠0 ∧ ∃ E : ℂ,
          realWindingContribution F η j σ (windingCenter (d+1)) T+
            realWindingContribution F η j σ (-windingCenter (d+1)) (fun w => T (-w))=model F η (d+1) j*(1+E) ∧
          ‖E‖≤C*((d+1:ℕ):ℝ)/Real.sqrt j := by
  obtain ⟨σ,hσ,κ,hκ,C,hC,h⟩ := physical_winding_pair_relative hF hη
  obtain ⟨d₀,h₀⟩ := eventually_atTop.mp h
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ((d₀+1:ℕ):ℝ)
  refine ⟨σ,hσ,C,hC,?_⟩
  filter_upwards [middle_winding_scales hθ hκ,hlog] with j hj hlog d ho hmid
  obtain ⟨hs,hl⟩ := hj.2 _ hmid
  have hd : d₀≤d := by
    have hh : ((d₀+1:ℕ):ℝ)<((d+1:ℕ):ℝ) := lt_of_le_of_lt hlog hl
    exact Nat.le_of_lt (Nat.lt_of_succ_lt_succ (Nat.cast_lt.mp hh))
  obtain ⟨T,ha,hr,H⟩ := h₀ d hd ho
  obtain ⟨hi,hi',hne,E,he,_,hE⟩ := H j hj.1 hs
  exact ⟨T,ha,hr,hi,hi',hne,E,he,(hE hl).trans_eq (by rw [mul_div_assoc])⟩

theorem prescribed_pair_comparison {s : ℕ} {F : Family s} (hF : Admissible F)
    {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    let n := resonantParticle F.denominator
    let J := fun k => nearestSaddleOrder (centerConstant F η) (n k)
    Tendsto (fun k => (n k:ℝ)/Real.sqrt (J k)) atTop (𝓝 0) ∧
    ∃ σ>0,∃ C>0,∀ᶠ k : ℕ in atTop,∃ d : ℕ,d+1=n k ∧
      ∃ T : complexPlane (d+1)→ℂ,AnalyticOnNhd ℂ T (shapeBall (d+1) σ) ∧
        (∀ v∈windingRegion d σ,windingField F η (complexify v:Fin (d+1)→ℂ) (T (complexify v))=0) ∧
        IntegrableOn (windingDensity F η (J k) (windingCenter (d+1)) T) (windingRegion d σ) (independentMeasure d) ∧
        IntegrableOn (windingDensity F η (J k) (-windingCenter (d+1)) (fun w => T (-w))) (windingRegion d σ) (independentMeasure d) ∧
        model F η (n k) (J k)≠0 ∧ ∃ e : ℂ,
          realWindingContribution F η (J k) σ (windingCenter (d+1)) T+
            realWindingContribution F η (J k) σ (-windingCenter (d+1)) (fun w => T (-w))=model F η (n k) (J k)*(1+e) ∧
          ‖e‖≤C*(n k:ℝ)/Real.sqrt (J k) := by
  let n := resonantParticle F.denominator
  let J := fun k => nearestSaddleOrder (centerConstant F η) (n k)
  obtain ⟨hJ,hM,_⟩ := prescribed_order_on_every_odd_multiple F hF η
  have θpos : 0<(1/16:ℝ) := by norm_num
  constructor
  · apply tendsto_order.mpr
    constructor
    · intro a ha;exact Eventually.of_forall (fun k => ha.trans_le (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
    · intro b hb
      filter_upwards [hJ.eventually (middle_winding_scales θpos (half_pos hb)),hM] with k hs hmid
      exact ((hs.2 _ hmid.2.2.2).1).trans_lt (half_lt_self hb)
  · obtain ⟨σ,hσ,C,hC,hpair⟩ := actual_middle_winding_pair hF hη θpos
    refine ⟨σ,hσ,C,hC,?_⟩
    filter_upwards [hJ.eventually hpair,hM] with k hp hmid
    have ho : Odd (n k) := resonant_odd hF.2.1 k
    have hpos : 0<n k := by obtain ⟨l,hl⟩ := ho;omega
    let d := n k-1
    have hd : d+1=n k := Nat.sub_add_cancel hpos
    have H := hp d (by rw [hd];exact ho) (by rw [hd];exact hmid.2.2.2)
    refine ⟨d,hd,?_⟩
    simpa only [hd] using H

end
end LinIsing.UISDC.Negative
