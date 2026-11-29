import IsingCommon.UISDCLocalWindingPartition
import IsingCommon.UISDCLocalTransferAnalytic

/-! Exact finite disintegration of the original torus Haar integral,
with no numerical multiplicity or assumed winding decomposition. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set MeasureTheory Real BoundaryJets.Tails LinIsing.UISDC.Periods
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped BigOperators

def realWindingAngles {d : ℕ} (k : ℤ) (v : constrainedPlane d) (i : Fin (d+1)) :=
  (v:Ambient d) i+(oddLift k:ℝ)*π/((d+1:ℕ):ℝ)

def windingMass (d : ℕ) (k : ℤ) : ℝ := π^2*(oddLift k:ℝ)^2/((d+1:ℕ):ℝ)

def realWindingRegion (d : ℕ) (σ : ℝ) (k : ℤ) := {v : constrainedPlane d | ‖v‖^2<σ-windingMass d k}

theorem real_winding_energy {d : ℕ} (k : ℤ) (v : constrainedPlane d) :
    (∑ i,realWindingAngles k v i^2)=‖v‖^2+windingMass d k := by
  let c := (oddLift k:ℝ)*π/((d+1:ℕ):ℝ)
  have he (a : ℝ) : (a+c)^2=a^2+2*c*a+c^2 := by ring
  change (∑ i,((v:Ambient d) i+c)^2)=_
  simp only [he,Finset.sum_add_distrib,←Finset.mul_sum,constrained_sum,mul_zero,add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←constrained_norm_sq]
  unfold c windingMass
  push_cast
  field_simp

theorem winding_mass_pos (d : ℕ) (k : ℤ) : 0<windingMass d k := by
  have he : oddLift k≠0 := by unfold oddLift;omega
  unfold windingMass
  exact div_pos (mul_pos (sq_pos_of_pos pi_pos) (sq_pos_of_ne_zero (by exact_mod_cast he))) (by positivity)

theorem small_real_winding {d : ℕ} (k : ℤ) (v : constrainedPlane d) (σ : ℝ) :
    realWindingAngles k v∈smallConfigurations (d+1) σ ↔ v∈realWindingRegion d σ k := by
  change (_ ∧ _) ↔ ‖v‖^2<σ-windingMass d k
  rw [real_winding_energy]
  constructor
  · rintro ⟨_,h⟩;linarith
  · intro h;exact ⟨add_pos_of_nonneg_of_pos (sq_nonneg _) (winding_mass_pos _ _),by linarith⟩

theorem winding_coordinates_measurable (d : ℕ) (k : ℤ) : Measurable (windingCoordinates d k) := by
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · change Measurable (fun x : Fin d→ℝ=>planeCoordinates d _ x (Fin.last d))
    simp only [planeCoordinates,Fin.snoc_last]
    exact measurable_const.sub (Finset.measurable_sum _ (fun j _=>measurable_pi_apply j))
  · simpa only [windingCoordinates,planeCoordinates,Fin.snoc_castSucc] using measurable_pi_apply j

theorem torus_winding_integrals {d : ℕ} (ho : Odd (d+1)) {σ : ℝ} (hσ : σ≤π^2)
    (P : (Fin (d+1)→ℝ)→ℂ)
    (hm : Measurable ((smallConfigurations (d+1) σ).indicator P))
    (hi : IntegrableOn (fun x => (smallConfigurations (d+1) σ).indicator P (physicalShortDisplacements x)) (fundamentalCube d)) :
    (∫ x in fundamentalCube d,(smallConfigurations (d+1) σ).indicator P (physicalShortDisplacements x))=
      ∑ k∈transferLiftIndices d,∫ v in realWindingRegion d σ k,P (realWindingAngles k v) ∂independentMeasure d := by
  classical
  let U := smallConfigurations (d+1) σ
  let Q := U.indicator P
  let f := fun x : Fin d→ℝ=>Q (transferConstrainedAngles d π x)
  let g := fun (k : ℤ) (x : Fin d→ℝ)=>Q (windingCoordinates d k x)
  let μ := volume.restrict (fundamentalCube d)
  have hm' : Measurable f := hm.comp (transferConstrainedAngles_measurable d π)
  have hcomp (x : Fin d→ℝ) : Q (physicalShortDisplacements x)=f (independentHalfTurn x) := by rw [physical_short_rotated ho]
  have hif : Integrable f μ := ((independentHalfTurn_preserving d).integrable_comp hm'.aestronglyMeasurable).mp (by
    change IntegrableOn (fun x=>f (independentHalfTurn x)) (fundamentalCube d)
    simpa only [←hcomp] using hi)
  have hkg (k : ℤ) : Integrable (g k) μ := by
    apply hif.norm.mono' (hm.comp (winding_coordinates_measurable d k)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (fundamentalCube_measurable d)] with x hx
    change ‖Q (windingCoordinates d k x)‖≤‖Q (transferConstrainedAngles d π x)‖
    by_cases hk : windingCoordinates d k x∈U
    · rw [only_selected_winding hσ hk,selected_winding_coordinates]
    · change ‖U.indicator P _‖≤_
      rw [indicator_of_notMem hk,norm_zero]
      exact norm_nonneg _
  have he (k : ℤ) : (∫ x in fundamentalCube d,g k x)=
      ∫ v in realWindingRegion d σ k,P (realWindingAngles k v) ∂independentMeasure d := by
    have hvol : (∫ x in fundamentalCube d,g k x)=∫ x,g k x := setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>indicator_of_notMem (fun hk=>hx (lift_small_subcube hσ hk)) _)
    have hs : MeasurableSet (realWindingRegion d σ k) := measurableSet_lt (continuous_norm.pow 2).measurable measurable_const
    let ν := independentMeasure d
    calc
      _ = ∫ x,g k x := hvol
      _ = ∫ v : constrainedPlane d,Q (realWindingAngles k v) ∂ν := independent_affine_integral d ((oddLift k:ℝ)*π) Q
      _ = ∫ v : constrainedPlane d,(realWindingRegion d σ k).indicator (fun y=>P (realWindingAngles k y)) v ∂ν := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall (fun v=>?_ )
        by_cases hv : v∈realWindingRegion d σ k
        · simp only [Q,U,indicator_of_mem ((small_real_winding k v σ).mpr hv),indicator_of_mem hv]
        · simp only [Q,U,indicator_of_notMem (fun h=>(hv ((small_real_winding k v σ).mp h))),indicator_of_notMem hv]
      _ = _ := integral_indicator hs
  calc
    _ = ∫ x in fundamentalCube d,f (independentHalfTurn x) := integral_congr_ae (Filter.Eventually.of_forall hcomp)
    _ = ∫ x in fundamentalCube d,f x := independentHalfTurn_integral hm'
    _ = ∫ x in fundamentalCube d,∑ k∈transferLiftIndices d,g k x := setIntegral_congr_fun (fundamentalCube_measurable _) (fun x hx=>all_windings_partition hσ P hx)
    _ = ∑ k∈transferLiftIndices d,∫ x in fundamentalCube d,g k x := integral_finsetSum _ (fun k _=>hkg k)
    _ = _ := Finset.sum_congr rfl (fun k _=>he k)

end
end LinIsing.UISDC.Negative
