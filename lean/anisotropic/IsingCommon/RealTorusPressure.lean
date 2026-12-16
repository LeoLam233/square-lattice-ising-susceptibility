import IsingCommon.RealPlusBounds

/-! Compare the infinite plus nearest-neighbour correlation with the
slightly strengthened periodic one, at explicit boundary-to-volume cost. -/
namespace LinIsing.UISDC.RealSpin.Edges
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory
open scoped BigOperators Topology

variable {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]

def tShift (z : W) : (W → Bool) ≃ (W → Bool) where
  toFun σ i := σ (i+z)
  invFun σ i := σ (i-z)
  left_inv σ := funext fun i => by simp
  right_inv σ := funext fun i => by simp

omit [DecidableEq W] in
theorem translate_dir (d z : W) (σ : W → Bool) : dir d (tShift z σ) = dir d σ := by
  unfold dir
  rw [← Equiv.sum_comp (Equiv.addRight z) (fun i => bond d i σ)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Equiv.coe_addRight, bond, sgn, tShift, Equiv.coe_fn_mk, add_right_comm i d z]
  rfl

omit [DecidableEq W] in
theorem translate_periodic (φ : Λ →+ W) (x y : ℝ) (z : W) (σ : W → Bool) :
    periodic φ x y (tShift z σ) = periodic φ x y σ := by simp only [periodic, translate_dir]

theorem avg_twoAt (φ : Λ →+ W) (x y : ℝ) (i j : W) :
    avg (periodic φ x y) (twoAt i j) = avg (periodic φ x y) (twoAt 0 (j-i)) := by
  rw [avg_eq, avg_eq]
  apply congrArg (· / partition _)
  unfold numerator
  rw [← (tShift i).sum_comp (fun σ => Real.exp (periodic φ x y σ) * twoAt 0 (j-i) σ)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [translate_periodic]
  simp [twoAt,sgn,tShift]

theorem avg_dir (φ : Λ →+ W) (x y : ℝ) (d : Λ) :
    avg (periodic φ x y) (dir (φ d)) =
      Fintype.card W * avg (periodic φ x y) (twoAt 0 (φ d)) := by
  unfold dir
  rw [avg_sum Finset.univ _ (bond (φ d))]
  have e (i : W) : avg (periodic φ x y) (bond (φ d) i) =
      avg (periodic φ x y) (twoAt 0 (φ d)) := by
    change avg _ (twoAt i (i+φ d)) = _
    rw [avg_twoAt, add_sub_cancel_left]
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

def direction (d : Λ) := d = east ∨ d = north

theorem collar_next {D : Finset Λ} {i d : Λ} (hi : i ∈ D) (hd : direction d) :
    i+d ∈ collar D := by
  have he : i+d ∈ surround D d :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_anchors.mpr (Or.inl hi)))
  rcases hd with rfl | rfl
  · exact Finset.mem_union_left _ he
  · exact Finset.mem_union_right _ he

theorem outside_card (D : Finset Λ) (φ : Λ →+ W) (h : Set.InjOn φ (↑D : Set Λ)) :
    ((outside (incl D φ h)).card : ℝ) = (Fintype.card W : ℝ) - D.card := by
  classical
  have e : outside (incl D φ h) = Finset.univ \ D.image φ := by
    ext i
    simp only [outside, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range,
      Finset.mem_sdiff, Finset.mem_image, Subtype.exists, incl]
    apply not_congr
    constructor <;> rintro ⟨a,ha,he⟩ <;> exact ⟨a,ha,he⟩
  have hn := Finset.card_le_univ (D.image φ)
  rw [e, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Nat.cast_sub hn, Finset.card_image_of_injOn h]

theorem total_lower (D : Finset Λ) (φ : Λ →+ W)
    (hc : Set.InjOn φ (↑(collar D) : Set Λ)) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {d : Λ} (hd : direction d) :
    D.card * Plus.pair x y d ≤ tilted (periodic φ x y)
      (pin (outside (incl D φ (hc.mono (inside_collar D))))) (dir (φ d)) := by
  let S := outside (incl D φ (hc.mono (inside_collar D)))
  let F := fun i => tilted (periodic φ x y) (pin S) (bond (φ d) i)
  have he : (∑ _i ∈ D.image φ, Plus.pair x y d) = D.card * Plus.pair x y d := by
    rw [Finset.sum_const, Finset.card_image_of_injOn (hc.mono (inside_collar D)), nsmul_eq_mul]
  unfold dir
  rw [← he, tilt_sum Finset.univ _ _ (bond (φ d))]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (f:=F) (Finset.subset_univ (D.image φ))
    (fun i _ _ => tilted_nonneg (periodic_pos φ hx hy) (bond_pos _ _) S))
  apply Finset.sum_le_sum
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  have hj := collar_next hi hd
  have g := pinned_twoAt D φ hc x y (inside_collar D hi) hj
  rw [map_add] at g
  have h := pair_le_atPlus hx hy D (inside_collar D hi) hj
  rw [add_sub_cancel_left] at h
  exact h.trans_eq g.symm

theorem torus_pressure (D : Finset Λ) (φ : Λ →+ W)
    (hc : Set.InjOn φ (↑(collar D) : Set Λ)) {x y u v δ : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hδ : 0 < δ) {d : Λ} (hd : direction d)
    (he : ∀ σ, periodic φ u v σ = periodic φ x y σ + δ * dir (φ d) σ) :
    δ * ((D.card:ℝ)/Fintype.card W) * Plus.pair x y d ≤
      δ * avg (periodic φ u v) (twoAt 0 (φ d)) +
        (1 - (D.card:ℝ)/Fintype.card W) * Real.log 2 := by
  let S := outside (incl D φ (hc.mono (inside_collar D)))
  have h := (mul_le_mul_of_nonneg_left (total_lower D φ hc hx hy hd) hδ.le).trans
    (pressure_sandwich (periodic_pos φ hx hy) S δ he)
  dsimp only [S] at h
  rw [avg_dir, outside_card] at h
  have hw : 0 < (Fintype.card W:ℝ) := by positivity
  field_simp
  linarith only [h]

end
end LinIsing.UISDC.RealSpin.Edges
