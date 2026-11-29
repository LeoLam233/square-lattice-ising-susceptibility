import IsingCommon.UISDCLocalTorusRotation
import IsingCommon.UISDCLocalPoleSelection

/-! The true constrained last angle in an odd particle sector produces
exactly one affine odd winding. On S < pi² the other affine lifts can
contribute no spurious image, including at the angular cut. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set MeasureTheory Real BoundaryJets.Tails LinIsing.UISDC.Periods
open scoped BigOperators

def oddLift (k : ℤ) : ℤ := 2*k+1

def windingCoordinates (d : ℕ) (k : ℤ) (x : Fin d→ℝ) :=
  planeCoordinates d ((oddLift k:ℝ)*π) x

theorem short_of_mem {x : ℝ} (hx : x∈Ioc (-π) π) : transferShortAngle x=x := by
  exact (toIocMod_eq_self two_pi_pos).mpr (by simpa only [show -π+2*π=π by ring] using hx)

theorem short_odd_lift {x : ℝ} (k : ℤ) : transferShortAngle (((oddLift k:ℝ)*π)-x)=transferShortAngle (π-x) := by
  have he : ((oddLift k:ℝ)*π)-x=(π-x)+k • (2*π) := by simp [oddLift,zsmul_eq_mul];ring
  rw [he,transferShortAngle,toIocMod_add_zsmul];rfl

theorem selected_winding_coordinates (d : ℕ) (x : Fin d→ℝ) :
    transferConstrainedAngles d π x=windingCoordinates d (transferLiftIndex π x) x := by
  rw [transferConstrainedAngles_lift]
  unfold windingCoordinates transferAffineAngles
  congr 1
  simp [oddLift]
  ring

theorem physical_short_rotated {d : ℕ} (ho : Odd (d+1)) (x : Fin d→ℝ) :
    physicalShortDisplacements x=transferConstrainedAngles d π (independentHalfTurn x) := by
  let δ := physicalShortDisplacements x
  let y := independentHalfTurn x
  let w := physicalWindingNumber x
  have hi (i : Fin d) : δ i.castSucc=y i := by simp [δ,y,physicalShortDisplacements,independentHalfTurn,halfTurn,Angular.constrainedAngles]
  obtain ⟨hbox,hsum,hw⟩ := actual_shortest_winding x
  obtain ⟨k,hk⟩ := hw ho
  have hlast : δ (Fin.last d)=(w:ℝ)*π-∑ i,y i := by
    change (∑ i,δ i)=(w:ℝ)*π at hsum
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [hi] at hsum
    linarith only [hsum]
  have hwk : w=oddLift k := hk
  have hr := short_of_mem (hbox (Fin.last d))
  change transferShortAngle (δ (Fin.last d))=δ (Fin.last d) at hr
  rw [hlast,hwk,short_odd_lift] at hr
  funext i
  refine Fin.lastCases ?_ (fun a=>?_) i
  · change δ (Fin.last d)=_
    rw [hlast,hwk]
    simpa only [transferConstrainedAngles,Fin.snoc_last] using hr.symm
  · simpa only [transferConstrainedAngles,Fin.snoc_castSucc] using hi a

theorem coord_small_angle {n : ℕ} {σ : ℝ} (hσ : σ≤π^2) {q : Fin n→ℝ}
    (hq : q∈smallConfigurations n σ) (i : Fin n) : q i∈Ioc (-π) π := by
  have hs : (q i)^2≤∑ l,q l^2 := Finset.single_le_sum (f:=fun l=>q l^2) (fun l _=>sq_nonneg (q l)) (Finset.mem_univ i)
  have habs : |q i|<π := (sq_lt_sq₀ (abs_nonneg _) pi_pos.le).mp (by rw [sq_abs];exact hs.trans_lt (hq.2.trans_le hσ))
  exact ⟨(abs_lt.mp habs).1,(abs_lt.mp habs).2.le⟩

theorem only_selected_winding {d : ℕ} {σ : ℝ} (hσ : σ≤π^2)
    {x : Fin d→ℝ} {k : ℤ} (hk : windingCoordinates d k x∈smallConfigurations (d+1) σ) :
    k=transferLiftIndex π x := by
  let h := transferLiftIndex π x
  have hlast := short_of_mem (coord_small_angle hσ hk (Fin.last d))
  change transferShortAngle (windingCoordinates d k x (Fin.last d))=windingCoordinates d k x (Fin.last d) at hlast
  simp only [windingCoordinates,planeCoordinates,Fin.snoc_last,short_odd_lift] at hlast
  have hlh := congrFun (selected_winding_coordinates d x) (Fin.last d)
  change _=windingCoordinates d h x (Fin.last d) at hlh
  simp only [transferConstrainedAngles,windingCoordinates,planeCoordinates,Fin.snoc_last] at hlh
  have he : (oddLift k:ℝ)*π=(oddLift h:ℝ)*π := by linarith only [hlast,hlh]
  have he' : oddLift k=oddLift h := by exact_mod_cast (mul_right_cancel₀ pi_ne_zero he)
  change 2*k+1=2*h+1 at he'
  omega

theorem all_windings_partition {d : ℕ} {σ : ℝ} (hσ : σ≤π^2) (P : (Fin (d+1)→ℝ)→ℂ)
    {x : Fin d→ℝ} (hx : x∈fundamentalCube d) :
    (smallConfigurations (d+1) σ).indicator P (transferConstrainedAngles d π x)=
      ∑ k∈transferLiftIndices d,(smallConfigurations (d+1) σ).indicator P (windingCoordinates d k x) := by
  classical
  let h := transferLiftIndex π x
  have hm : h∈transferLiftIndices d := transferLiftIndex_mem (by simp [abs_of_pos pi_pos]) x
    (fun i=>abs_le.mpr ⟨(hx i (mem_univ i)).1.le,(hx i (mem_univ i)).2⟩)
  rw [Finset.sum_eq_single h,selected_winding_coordinates]
  · intro k _ hk
    exact indicator_of_notMem (fun hq=>hk (only_selected_winding hσ hq)) _
  · exact fun hh=>(hh hm).elim

theorem lift_small_subcube {d : ℕ} {σ : ℝ} (hσ : σ≤π^2) {k : ℤ} {x : Fin d→ℝ}
    (hk : windingCoordinates d k x∈smallConfigurations (d+1) σ) : x∈fundamentalCube d := by
  intro i _
  simpa only [windingCoordinates,planeCoordinates,Fin.snoc_castSucc] using coord_small_angle hσ hk i.castSucc

end
end LinIsing.UISDC.Negative
