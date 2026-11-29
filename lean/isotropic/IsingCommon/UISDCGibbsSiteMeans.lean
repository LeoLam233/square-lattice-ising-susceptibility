import IsingCommon.UISDCGibbsShiftBoxes

/-! Positive boundary mean at every fixed site. Squeeze the actual square
between two squares centered at that site and use the published origin
order parameter only after translating all finite weights. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Set Filter MeasureTheory BoundaryJets.Physical
open scoped Topology BigOperators

def plusCoordinate (x y : ℝ) (V : Finset LatticeSite) (i : LatticeSite) :=
  isingExpectation V 1 x y (fun _ => 0) (fun a => plusSpin a i)

theorem plus_coordinate_inside (x y : ℝ) (V : Finset LatticeSite) {i : LatticeSite} (hi : i∈V) :
    plusCoordinate x y V i=boundaryMean x y V (fun _ => true) (localSpin ⟨i,hi⟩) := by
  rw [plus_boundaryMean]
  unfold plusCoordinate
  apply congrArg (isingExpectation V 1 x y (fun _ => 0))
  funext a
  simp [plusSpin,localSpin,hi]

theorem nested_coordinate {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    {V W : Finset LatticeSite} (h : V⊆W) {i : LatticeSite} (hi : i∈V) :
    plusCoordinate x y W i≤plusCoordinate x y V i := by
  rw [plus_coordinate_inside x y W (h hi),plus_coordinate_inside x y V hi]
  exact upper_bound_in_larger_volume hx hy h (fun _ => true) (localSpin ⟨i,hi⟩) (localSpin_monotone _)

theorem moving_coordinate (v : LatticeSite) (x y : ℝ) (V : Finset LatticeSite) {i : LatticeSite} (hi : i∈V) :
    plusCoordinate x y (move v V) (i+v)=plusCoordinate x y V i := by
  have hh : i+v∈move v V := in_move.mpr (by simpa using hi)
  rw [plus_coordinate_inside x y (move v V) hh,plus_coordinate_inside x y V hi]
  have h := moving_mean v x y V (fun _ => true) (localSpin ⟨i+v,hh⟩)
  refine h.trans ?_
  apply congrArg (boundaryMean x y V (fun _ => true))
  funext a
  unfold localSpin
  have he : (movingSite v V).symm ⟨i+v,hh⟩=⟨i,hi⟩ := Subtype.ext (add_sub_cancel_right _ _)
  change (if a ((movingSite v V).symm _) then _ else _) = _
  rw [he]

theorem moved_origin (v : LatticeSite) (x y : ℝ) (L : ℕ) :
    plusCoordinate x y (move v (squareBox L)) v=External.plusMean x y L := by
  change plusCoordinate x y (move v (squareBox L)) v=plusCoordinate x y (squareBox L) 0
  simpa only [zero_add] using moving_coordinate v x y (squareBox L) (square_origin L)

theorem forward_box (v : LatticeSite) (L : ℕ) : move v (squareBox L)⊆squareBox (L+distanceIndex v) := by
  intro i hi
  have hh := in_move.mp hi
  rcases v with ⟨a,b⟩
  rcases i with ⟨c,d⟩
  simp only [squareBox,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Icc,Prod.sub_def,distanceIndex,Nat.cast_add] at hh ⊢
  omega

theorem backward_box (v : LatticeSite) (L : ℕ) : squareBox L⊆move v (squareBox (L+distanceIndex v)) := by
  intro i hi
  apply in_move.mpr
  rcases v with ⟨a,b⟩
  rcases i with ⟨c,d⟩
  simp only [squareBox,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Icc,Prod.sub_def,distanceIndex,Nat.cast_add] at hi ⊢
  omega

set_option maxHeartbeats 550000 in
theorem coordinate_mean_limit {x y M : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hM : Tendsto (External.plusMean x y) atTop (𝓝 M)) (v : LatticeSite) :
    Tendsto (fun L => plusCoordinate x y (squareBox L) v) atTop (𝓝 M) := by
  let d := distanceIndex v
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun L : ℕ => External.plusMean x y (L+d))
    (h:=fun L : ℕ => External.plusMean x y (L-d)) (hM.comp (tendsto_add_atTop_nat d)) (hM.comp (tendsto_sub_atTop_nat d))
  · filter_upwards [eventually_ge_atTop d] with L hL
    have hv₀ : v∈move v (squareBox 0) := in_move.mpr (by simpa using square_origin 0)
    have hstart : v∈squareBox d := by simpa only [Nat.zero_add] using forward_box v 0 hv₀
    have hv := box_mono hL hstart
    change External.plusMean x y (L+d)≤_
    exact (moved_origin v x y (L+d)).symm.le.trans (nested_coordinate hx hy (backward_box v L) hv)
  · filter_upwards [eventually_ge_atTop d] with L hL
    have hh : move v (squareBox (L-d))⊆squareBox L := by
      simpa only [←show d=distanceIndex v from rfl,Nat.sub_add_cancel hL] using forward_box v (L-d)
    have hv : v∈move v (squareBox (L-d)) := in_move.mpr (by simpa using square_origin (L-d))
    exact (nested_coordinate hx hy hh hv).trans_eq (moved_origin v x y (L-d))

end LinIsing.UISDC.Gibbs
