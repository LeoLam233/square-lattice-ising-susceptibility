import IsingCommon.UISDCLocalParameterCauchy
import IsingCommon.UISDCLocalUniformJetBound
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Topology.MetricSpace.Thickening

/-! Fixed-order auxiliary jets on compact families (2625–2627).
The zeroth coefficient is the actual sum of normalized integrals.
A finite list of auxiliary derivatives costs a constant on a larger compact
parameter neighborhood, independently of the index of the transverse jet. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Complex Filter Metric BoundaryJets.Tails
open scoped Topology BigOperators

theorem parameter_series_differentiable {d : ℕ} {ι : Type*} {f : ι → (Fin d→ℂ) → ℂ}
    {D : Set (Fin d→ℂ)} (hD : IsOpen D) (hf : ∀ i,∀ K∈D,DifferentiableAt ℂ (f i) K)
    (hmajor : ∀ L : Set (Fin d→ℂ),IsCompact L → L⊆D →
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
  have hnear {v : (Fin d→ℂ)} (hv : v∈ball K r) : ball v r⊆L := by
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

theorem physical_parameter_series {s : ℕ} {F : Family s} (hF : Admissible F) (j : ℕ) :
    DifferentiableOn ℂ (fun η=>boundaryJet F η j) (parameterSet F) := by
  let U := parameterSet F
  let f := fun (m : ℕ) (η : Fin s→ℂ)=>normalizedParticleJet F η m j 0
  have ho : IsOpen U := parameterSet_isOpen F
  have heq : EqOn (fun η=>boundaryJet F η j) (fun η=>∑' m,f m η) U := by
    intro η hη
    obtain ⟨_,_,hh⟩ := physical_boundary_jet_series hF (K:={η}) isCompact_singleton (singleton_subset_iff.mpr hη)
    exact (hh η (mem_singleton _) j).2.2.2
  apply DifferentiableOn.congr _ heq
  intro η hη
  apply DifferentiableAt.differentiableWithinAt
  refine parameter_series_differentiable ho
    (fun m ξ hξ=>(particle_parameter_jet_holomorphic hF m j).differentiableAt (ho.mem_nhds hξ)) ?_ η hη
  intro K hK hsub
  obtain ⟨E,hE,B,_,A,hA,κ,hκ,L,_,H⟩ := physical_particle_jet_estimate hF hK hsub
  let M := fun m : ℕ=>particleJetMajorant A B κ L j (2*m+1)
  refine ⟨M,summable_odd_jet_majorant hA hκ B L j,?_⟩
  intro m ξ hξ
  exact (H ξ hξ (2*m) (show Odd (2*m+1) from ⟨m,rfl⟩) 0 ⟨le_rfl,hE.le⟩).2 j

/-- Cauchy in the larger parameter polydisk, for any prescribed finite
list of auxiliary directions, gives precisely the same all-index upper type. -/
theorem compact_parameter_jet_upper {s : ℕ} {F : Family s} (hF : Admissible F)
    {V : Set (Fin s→ℂ)} (hV : IsCompact V) (hsub : V⊆parameterSet F) (I : List (Fin s)) {e : ℝ} (he : 0<e) :
    ∀ᶠ j : ℕ in atTop,∀ η∈V,‖Collar.parameterDerivative I (fun ξ=>boundaryJet F ξ j) η‖≤
      Real.exp (upperLogScale j+e*(j:ℝ)) := by
  obtain ⟨r,hr,houtside⟩ := hV.exists_cthickening_subset_open (parameterSet_isOpen F) hsub
  let K := cthickening r V
  have hK : IsCompact K := hV.cthickening
  let C := Noncollinear.cauchyCost I.length r
  have hC : 0<C := Noncollinear.cauchyCost_pos _ hr
  let a := e/2
  have ha : 0<a := half_pos he
  have hx := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hmul : Tendsto (fun j : ℕ=>a*(j:ℝ)) atTop atTop := hx.const_mul_atTop ha
  have hscale := (Real.tendsto_exp_atTop.comp hmul).eventually_ge_atTop C
  filter_upwards [compact_physical_jet_upper hF hK houtside ha,hscale] with j hbound hcost η hη
  have hball := closedBall_subset_cthickening hη r
  have hM := auxiliary_cauchy (parameterSet_isOpen F) (physical_parameter_series hF j) I hr
    (hball.trans houtside) (fun z hz=>hbound z (hball hz))
  exact hM.trans ((mul_le_mul_of_nonneg_right hcost (Real.exp_nonneg _)).trans_eq (by
    change Real.exp (a*(j:ℝ))*Real.exp (upperLogScale j+a*(j:ℝ))=_
    rw [←Real.exp_add];congr 1;dsimp only [a];ring))

end
end LinIsing.UISDC.Negative
