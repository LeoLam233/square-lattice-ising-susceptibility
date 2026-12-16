import IsingCommon.RealPeriodicEdges
import IsingCommon.UISDCGibbsTail

/-! Exact free / periodic / plus inequalities, including the repository's
finite periods 2l+4 and 2w+4. The proof uses only GKS on finite replicas. -/
namespace LinIsing.UISDC.RealSpin.Edges
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter
open scoped BigOperators Topology

def reduce (w l : ℕ) : Λ →+ Rectangle w l where
  toFun v := ((v.1 : Side l),(v.2 : Side w))
  map_zero' := by simp
  map_add' _ _ := by simp

theorem periodic_eq (x y : ℝ) (v : Λ) (w l : ℕ) :
    periodicPair x y v w l = avg (periodic (reduce w l) x y)
      (fun σ => sgn σ 0 * sgn σ (reduce w l v)) := by
  rw [avg_eq]
  simp only [periodicPair, numerator, partition, periodic, dir, bond, Graph.sgn, reduce,
    east,north, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.add_def, Int.cast_one,
    Int.cast_zero, add_zero, mul_assoc]
  rfl

theorem plus_eq (x y : ℝ) (v : Λ) (R : ℕ) :
    finiteTwoSpin x y v R = avg (fixed (squareBox R) x y)
      (fun σ => plusSpin σ 0 * plusSpin σ v) := by
  simp only [finiteTwoSpin, avg, isingExpectation, IsingBulk.Anisotropic.PhysicalField.mean,
    Graph.weights, isingWeight, isingPartition, fixed_eq]
  rfl

theorem cast_eq_small {u v : ℤ} {n : ℕ} (h : (u : Side n) = (v : Side n))
    (hu : -(n : ℤ) - 1 ≤ u ∧ u ≤ n + 1) (hv : -(n : ℤ) - 1 ≤ v ∧ v ≤ n + 1) :
    u = v := by
  have hz : ((u - v : ℤ) : Side n) = 0 := by rw [Int.cast_sub, h, sub_self]
  have hd : ((2*n+4:ℕ):ℤ) ∣ u-v := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  by_contra hne
  have hh := Int.le_of_dvd (show 0 < |u-v| from abs_pos.mpr (sub_ne_zero.mpr hne))
    ((dvd_abs _ _).mpr hd)
  have hb : |u-v| ≤ 2*(n:ℤ)+2 := abs_le.mpr ⟨by omega,by omega⟩
  omega

def window (w l : ℕ) : Finset Λ :=
  Finset.Icc (-(l:ℤ)) l ×ˢ Finset.Icc (-(w:ℤ)) w

theorem inj_window (w l : ℕ) :
    Set.InjOn (reduce w l) (↑(window (w+1) (l+1)) : Set Λ) := by
  intro a ha b hb h
  simp only [Finset.mem_coe, window, Finset.mem_product, Finset.mem_Icc,
    Nat.cast_add, Nat.cast_one, neg_add] at ha hb
  exact Prod.ext (cast_eq_small (congrArg Prod.fst h) (by obtain ⟨_,_⟩ := ha; constructor <;> omega)
    (by obtain ⟨_,_⟩ := hb; constructor <;> omega))
    (cast_eq_small (congrArg Prod.snd h) (by obtain ⟨_,_⟩ := ha; constructor <;> omega)
    (by obtain ⟨_,_⟩ := hb; constructor <;> omega))

theorem eventual_collar (D : Finset Λ) :
    ∀ᶠ w : ℕ in atTop, ∀ᶠ l : ℕ in atTop, Set.InjOn (reduce w l) (↑(collar D) : Set Λ) := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (finite_in_box (collar D))
  filter_upwards [eventually_ge_atTop n] with w hw
  filter_upwards [eventually_ge_atTop n] with l hl
  apply (inj_window w l).mono
  intro i hi
  have hv := hn n le_rfl hi
  simp only [Finset.mem_coe, squareBox, window, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_Icc, Nat.cast_add, Nat.cast_one] at hv ⊢
  omega

theorem periodic_bounds (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ∀ v : Λ, ∀ R : ℕ, v ∈ squareBox R →
      ∀ᶠ w : ℕ in atTop, ∀ᶠ l : ℕ in atTop,
      avg (free (squareBox R) x y) (fun σ => plusSpin σ 0 * plusSpin σ v) ≤ periodicPair x y v w l ∧
      periodicPair x y v w l ≤ finiteTwoSpin x y v R := by
  intro v R hv
  let D := squareBox R
  filter_upwards [eventual_collar D] with w hw
  filter_upwards [hw] with l hl
  let φ := reduce w l
  have h : Set.InjOn φ (↑D : Set Λ) := hl.mono (inside_collar D)
  let i := incl D φ h
  let F := fun σ : D → Bool => plusSpin σ 0 * plusSpin σ v
  have he : (fun σ => F (σ ∘ i)) = fun σ => sgn σ 0 * sgn σ (φ v) := by
    funext σ
    dsimp only [F,i]
    rw [pull_spin _ _ _ _ _ (square_origin R), pull_spin _ _ _ _ _ hv, map_zero]
  have hf : Positive (fun σ => F (σ ∘ i)) := by
    rw [he]
    exact (Positive.spin _).mul (Positive.spin _)
  have hm := subsystem i (periodic φ x y) (free D x y) (fixed D x y) F _
    (free_pos D φ h hx.le hy.le) hf (extra_pos D φ h hx.le hy.le) (pinned_periodic D φ h hl x y)
  rw [he] at hm
  rw [periodic_eq,plus_eq]
  exact hm

end
end LinIsing.UISDC.RealSpin.Edges
