import IsingCommon.UISDCLocalParameterIntegral
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Manuscript 2206–2216. Auxiliary derivatives of every normalized
physical particle coefficient obey the same Gaussian bound up to a fixed
Cauchy constant. The differentiated series converges to the actual
derivative of the full one-sided jet. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Complex Filter Metric
open scoped Topology BigOperators

theorem auxiliary_cauchy {s : ℕ} {D : Set (Fin s→ℂ)} (hD : IsOpen D)
    {f : (Fin s→ℂ)→ℂ} (hf : DifferentiableOn ℂ f D) (I : List (Fin s))
    {η : Fin s→ℂ} {r M : ℝ} (hr : 0<r) (hsub : closedBall η r⊆D)
    (hb : ∀ ξ∈closedBall η r,‖f ξ‖≤M) :
    ‖Collar.parameterDerivative I f η‖≤Noncollinear.cauchyCost I.length r*M := by
  let U : Set (Noncollinear.ParameterPoint s) := univ×ˢD
  let g := fun p : Noncollinear.ParameterPoint s=>f p.2
  let p : Noncollinear.ParameterPoint s := (0,η)
  have hU : IsOpen U := isOpen_univ.prod hD
  have hg : DifferentiableOn ℂ g U := hf.comp differentiableOn_snd (fun _ hz=>hz.2)
  have hy {z : Noncollinear.ParameterPoint s} (hz : z∈closedBall p r) : z.2∈closedBall η r := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff] at hz
    exact mem_closedBall.mpr hz.2
  have h := Noncollinear.mixed_cauchy_holomorphic hU hg I 0 hr
    (fun z hz=>show z∈U from ⟨mem_univ _,hsub (hy hz)⟩) (fun z hz=>hb z.2 (hy hz))
  simpa only [Noncollinear.mixedDirections,List.replicate_zero,List.nil_append,List.length_map,
    Collar.mixedDerivative,iteratedDeriv_zero,g,p] using h

theorem auxiliary_differentiable {s : ℕ} {D : Set (Fin s→ℂ)} (hD : IsOpen D)
    {f : (Fin s→ℂ)→ℂ} (hf : DifferentiableOn ℂ f D) (I : List (Fin s)) :
    DifferentiableOn ℂ (Collar.parameterDerivative I f) D := by
  let U : Set (Noncollinear.ParameterPoint s) := univ×ˢD
  let g := fun p : Noncollinear.ParameterPoint s=>f p.2
  let v := fun η : Fin s→ℂ=>((0:ℂ),η)
  have hU : IsOpen U := isOpen_univ.prod hD
  have hg : DifferentiableOn ℂ g U := hf.comp differentiableOn_snd (fun _ hz=>hz.2)
  have hv : DifferentiableOn ℂ v D := by
    intro z _
    exact ((differentiableAt_const (0:ℂ)).prodMk (differentiableAt_id (𝕜:=ℂ))).differentiableWithinAt
  have hG := (Noncollinear.jets_holomorphic hU hg (I.map Noncollinear.parameterDirection)
    (Noncollinear.parameter_list_norm I)).comp hv (fun _ h=>⟨mem_univ _,h⟩)
  apply hG.congr
  intro η hη
  exact (Noncollinear.parameter_jet_holomorphic hU hg (p:=v η) ⟨mem_univ _,hη⟩ I).symm

theorem physical_auxiliary_particle_estimate {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) :
    ∃ r>0,∃ B>0,∃ A>0,∃ κ>0,∃ L>0,∀ (I : List (Fin s)) (j m : ℕ),∀ η∈V,
      ‖Collar.parameterDerivative I (fun ξ=>normalizedParticleJet F ξ m j 0) η‖≤
        Noncollinear.cauchyCost I.length r*particleJetMajorant A B κ L j (2*m+1) := by
  obtain ⟨r,hr,hR⟩ := hV.exists_cthickening_subset_open (parameterSet_isOpen F) hsub
  obtain ⟨E,hE,B,hB,A,hA,κ,hκ,L,hL,H⟩ := physical_particle_jet_estimate hF hV.cthickening hR
  refine ⟨r,hr,B,hB,A,hA,κ,hκ,L,hL,?_⟩
  intro I j m η hη
  have hball := closedBall_subset_cthickening hη r
  apply auxiliary_cauchy (parameterSet_isOpen F) (particle_parameter_jet_holomorphic hF m j) I hr (hball.trans hR)
  intro ξ hξ
  exact (H ξ (hball hξ) (2*m) (show Odd (2*m+1) from ⟨m,rfl⟩)
    0 ⟨le_rfl,hE.le⟩).2 j

theorem auxiliary_particle_uniform_sum {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F)
    (I : List (Fin s)) (j : ℕ) :
    ∃ M : ℕ→ℝ,Summable M ∧ ∀ m,∀ η∈V,
      ‖Collar.parameterDerivative I (fun ξ=>normalizedParticleJet F ξ m j 0) η‖≤M m := by
  obtain ⟨r,_,B,_,A,hA,κ,hκ,L,_,H⟩ := physical_auxiliary_particle_estimate hF hV hsub
  let u := fun m : ℕ=>particleJetMajorant A B κ L j (2*m+1)
  let C := Noncollinear.cauchyCost I.length r
  exact ⟨fun m=>C*u m,(summable_odd_jet_majorant hA hκ B L j).mul_left C,H I j⟩

/-- Every auxiliary derivative of the real physical inward coefficient is
the absolutely convergent sum of the same derivatives of all odd terms. -/
theorem physical_auxiliary_particle_series {s : ℕ} {F : Family s} (hF : Admissible F)
    (j : ℕ) (I : List (Fin s)) : ∀ η∈parameterSet F,
    let f := fun m : ℕ=>Collar.parameterDerivative I (fun ξ=>normalizedParticleJet F ξ m j 0) η
    Summable (fun m=>‖f m‖) ∧ HasSum f (Collar.parameterDerivative I (fun ξ=>boundaryJet F ξ j) η) := by
  let D := parameterSet F
  let f := fun (m : ℕ) (ξ : Fin s→ℂ)=>normalizedParticleJet F ξ m j 0
  have hD : IsOpen D := parameterSet_isOpen F
  have habs (J : List (Fin s)) (η : Fin s→ℂ) (hη : η∈D) :
      Summable (fun m : ℕ=>‖Collar.parameterDerivative J (f m) η‖) := by
    obtain ⟨M,hM,H⟩ := auxiliary_particle_uniform_sum hF isCompact_singleton (singleton_subset_iff.mpr hη) J j
    exact hM.of_nonneg_of_le (fun _=>norm_nonneg _) (fun m=>H m η (mem_singleton _))
  induction I with
  | nil =>
    intro η hη
    obtain ⟨_,_,H⟩ := physical_boundary_jet_series hF isCompact_singleton (singleton_subset_iff.mpr hη)
    have h := habs [] η hη
    have heq := (H η (mem_singleton _) j).2.2.2
    refine ⟨h,?_⟩
    change HasSum (fun m=>normalizedParticleJet F η m j 0) (boundaryJet F η j)
    rw [heq]
    exact h.of_norm.hasSum
  | cons i I ih =>
    intro η hη
    let u := Function.update η i
    let z₀ := η i
    have hu₀ : u z₀=η := Function.update_eq_self i η
    have hu : Continuous u := continuous_iff_continuousAt.mpr (fun z=>(hasDerivAt_update η i z).continuousAt)
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hu.continuousAt.preimage_mem_nhds (hu₀.symm ▸ hD.mem_nhds hη))
    let K := u '' closedBall z₀ (r/2)
    have hK : IsCompact K := (isCompact_closedBall _ _).image hu
    have hKD : K⊆D := by
      rintro _ ⟨z,hz,rfl⟩
      exact hball (closedBall_subset_ball (half_lt_self hr) hz)
    obtain ⟨M,hM,HM⟩ := auxiliary_particle_uniform_sum hF hK hKD (i::I) j
    let g := fun (m : ℕ) (z : ℂ)=>Collar.parameterDerivative I (f m) (u z)
    let g' := fun (m : ℕ) (z : ℂ)=>Collar.parameterDerivative (i::I) (f m) (u z)
    have hsmall {z : ℂ} (hz : z∈ball z₀ (r/2)) : u z∈K := ⟨z,ball_subset_closedBall hz,rfl⟩
    have hd (m : ℕ) (z : ℂ) (hz : z∈ball z₀ (r/2)) : HasDerivAt (g m) (g' m z) z := by
      have df := (auxiliary_differentiable hD (particle_parameter_jet_holomorphic hF m j) I).differentiableAt
        (hD.mem_nhds (hKD (hsmall hz)))
      have dd : HasDerivAt (g m) (deriv (g m) z) z :=
        (df.comp z (hasDerivAt_update η i z).differentiableAt).hasDerivAt
      have hdg : g' m z=deriv (g m) z := by
        change deriv (fun x=>Collar.parameterDerivative I (f m) (Function.update (Function.update η i z) i x)) ((Function.update η i z) i)=_
        rw [Function.update_self]
        simp only [Function.update_idem,g,u]
      rw [hdg]
      exact dd
    have hj₀ := ih η hη
    have hsum₀ : Summable (fun m=>g m z₀) := by
      simpa only [g,hu₀,f] using hj₀.2.summable
    have h₀ : z₀∈ball z₀ (r/2) := mem_ball_self (half_pos hr)
    have hsum := hasDerivAt_tsum_of_isPreconnected hM isOpen_ball (convex_ball z₀ (r/2)).isPreconnected hd
      (fun m z hz=>HM m (u z) (hsmall hz)) h₀ hsum₀ h₀
    have hloc : (fun z=>Collar.parameterDerivative I (fun ξ=>boundaryJet F ξ j) (u z))=ᶠ[𝓝 z₀]
        (fun z=>∑' m,g m z) := by
      filter_upwards [ball_mem_nhds z₀ (half_pos hr)] with z hz
      exact (ih (u z) (hKD (hsmall hz))).2.tsum_eq.symm
    have hb : Collar.parameterDerivative (i::I) (fun ξ=>boundaryJet F ξ j) η=
        ∑' m,Collar.parameterDerivative (i::I) (f m) η := by
      have hh := hloc.deriv_eq.trans hsum.deriv
      simpa only [Collar.parameterDerivative,u,z₀,g',Function.update_eq_self] using hh
    have h := habs (i::I) η hη
    refine ⟨h,?_⟩
    change HasSum (fun m=>Collar.parameterDerivative (i::I) (f m) η) (Collar.parameterDerivative (i::I) (fun ξ=>boundaryJet F ξ j) η)
    rw [hb]
    exact h.of_norm.hasSum

end
end LinIsing.UISDC.Negative
