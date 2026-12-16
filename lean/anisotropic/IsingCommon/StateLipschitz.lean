import IsingCommon.StateSystem

/-! Comparison of finite-volume tangents with a surface error. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open IsingBulk.Anisotropic.PhysicalField
variable {V : Type} [Fintype V] [DecidableEq V] {H K F G : Obs V}

theorem avg_le (H : Obs V) (h : ∀ σ,F σ≤G σ) : avg H F ≤ avg H G := by
  rw [avg_eq,avg_eq]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun σ _=>
    mul_le_mul_of_nonneg_left (h σ) (Real.exp_pos _).le)) (partition_pos H).le

theorem avg_neg (H F : Obs V) : avg H (fun σ=> -F σ) = -avg H F := by
  simpa only [neg_one_mul] using avg_scale H F (-1)

theorem tangent_comparison (H K F : Obs V) {δ c : ℝ}
    (h : ∀ σ, |K σ-H σ-δ*F σ|≤c) :
    δ * avg H F ≤ δ * avg K F + 2*c := by
  have g := pressure_tangent H K ∅
  have k := pressure_tangent K H ∅
  rw [tilt_empty] at g k
  have g₁ : avg H (fun σ=>δ*F σ+(-c)) ≤ avg H (fun σ=>K σ-H σ) :=
    avg_le _ (fun σ=>by linarith [(abs_le.mp (h σ)).1])
  have k₁ : avg K (fun σ=> -δ*F σ+(-c)) ≤ avg K (fun σ=>H σ-K σ) :=
    avg_le _ (fun σ=>by linarith [(abs_le.mp (h σ)).2])
  rw [avg_add',avg_scale,avg_const] at g₁ k₁
  linarith

def band (n : ℕ) : ℝ := ((squareBox (n+2)).card:ℝ)-((squareBox n).card:ℝ)
def bulk (n : ℕ) (d : Λ) : Obs (squareBox (n+1)) :=
  fun σ=>∑ i∈squareBox n, link (squareBox (n+1)) top i d σ

theorem interior {i d : Λ} {n : ℕ} (hi : i∈squareBox n) (hd : direction d) :
    i+d∈squareBox (n+1) := by
  rcases hd with rfl|rfl <;> simp only [squareBox,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Icc,
    east,north,Prod.add_def,Nat.cast_add,Nat.cast_one] at hi ⊢ <;> omega

theorem anchors_subset {d : Λ} (hd : direction d) (n : ℕ) :
    anchors (squareBox n) d ⊆ squareBox (n+1) := by
  intro i hi
  rcases mem_anchors.mp hi with h|h
  · exact box_mono (Nat.le_succ _) h
  rcases hd with rfl|rfl <;> simp only [squareBox,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Icc,
    east,north,Prod.add_def,Nat.cast_add,Nat.cast_one] at h ⊢ <;> omega

theorem strip_bound {d : Λ} (hd : direction d) (n : ℕ) (b : Exterior)
    (σ : squareBox (n+1)→Bool) :
    |strand (squareBox (n+1)) b d σ-bulk n d σ| ≤ band n := by
  let D:=squareBox (n+1)
  have he : squareBox n ⊆ anchors D d := fun _ hi=>mem_anchors.mpr
    (.inl (box_mono (Nat.le_succ _) hi))
  have eq : bulk n d σ = ∑ i∈squareBox n,link D b i d σ := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i∈D := box_mono (Nat.le_succ _) hi
    have hj' : i+d∈D := interior hi hd
    simp only [D] at hi' hj' ⊢
    simp only [link,site_inside hi',site_inside hj']
  rw [eq,strand,←Finset.sum_sdiff_eq_sub he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have g : ∀ i,|link D b i d σ|≤1 := by
    intro i
    rw [link,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (site_abs b i σ)).trans (site_abs b _ σ)
  refine (Finset.sum_le_sum (s:=anchors D d \ squareBox n) (fun i _=>g i)).trans ?_
  have h := Finset.card_le_card (anchors_subset hd (n+1))
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_sdiff_of_subset he,
    Nat.cast_sub (Finset.card_le_card he),band]
  exact sub_le_sub (by exact_mod_cast h) le_rfl

end
end LinIsing.UISDC.RealSpin.Equality

