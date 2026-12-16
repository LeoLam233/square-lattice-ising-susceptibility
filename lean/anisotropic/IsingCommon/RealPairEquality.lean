import IsingCommon.RealEdgePropagation

/-! Iterated limits of the cut-edge comparison and propagation to every
lattice displacement. -/
namespace LinIsing.UISDC.RealSpin.Edges
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory
open scoped BigOperators Topology

def cutIneq (J a b c A B C : ℝ) : Prop :=
  (alpha J * a - beta J * b) * (alpha J - beta J * C) ≤
    (alpha J * A - beta J * B) * (alpha J - beta J * c)

theorem pass_cut {J a b c A B C : ℝ} {u v w U V W : ℕ → ℝ}
    (ha : Tendsto u atTop (𝓝 a)) (hb : Tendsto v atTop (𝓝 b)) (hc : Tendsto w atTop (𝓝 c))
    (hA : Tendsto U atTop (𝓝 A)) (hB : Tendsto V atTop (𝓝 B)) (hC : Tendsto W atTop (𝓝 C))
    (h : ∀ᶠ n in atTop, cutIneq J (u n) (v n) (w n) (U n) (V n) (W n)) :
    cutIneq J a b c A B C :=
  le_of_tendsto_of_tendsto
    (((ha.const_mul (alpha J)).sub (hb.const_mul (beta J))).mul
      ((hC.const_mul (beta J)).const_sub (alpha J)))
    (((hA.const_mul (alpha J)).sub (hB.const_mul (beta J))).mul
      ((hc.const_mul (beta J)).const_sub (alpha J))) h

variable {q : Phase} {x y : ℝ}

theorem cut_limit (h : realPhase q x y) (ff : PlaneFormFactorsAt q x y)
    {d : Λ} (hd : direction d) (v : Λ) :
    cutIneq (strength x y d) (planePair x y v) (planePair x y (v+d)) (planePair x y d)
      (Plus.pair x y v) (Plus.pair x y (v+d)) (Plus.pair x y d) := by
  have ht (i j) := atPlus_tendsto h.1.le h.2.1.le i j
  have h₁ := ht d (v+d)
  have h₂ := ht 0 (v+d)
  have h₃ := ht 0 d
  rw [add_sub_cancel_right] at h₁
  rw [sub_zero] at h₂ h₃
  apply pass_cut tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds h₁ h₂ h₃
  filter_upwards [finite_in_box {d,v+d}] with R hR
  have direct := cut_bound h.1 h.2.1 hd v R (hR (by simp)) (hR (by simp))
  apply pass_cut (ff v).2.1 (ff (v+d)).2.1 (ff d).2.1 tendsto_const_nhds
    tendsto_const_nhds tendsto_const_nhds
  filter_upwards [direct] with w hw
  exact pass_cut ((ff v).1 w) ((ff (v+d)).1 w) ((ff d).1 w) tendsto_const_nhds
    tendsto_const_nhds tendsto_const_nhds hw

theorem pair_le_one (h : realPhase q x y) (v : Λ) : Plus.pair x y v ≤ 1 := by
  obtain ⟨μ,hp,hμ,_⟩ := Plus.state_and_cluster h.1.le h.2.1.le
  let _ := hp.1
  rw [← hμ.pair_eq h.1.le h.2.1.le]
  have h₁ : Integrable (fun σ => spin σ 0 * spin σ v) μ := by
    obtain ⟨V,g,hg⟩ := Plus.pair_cylinder 0 v
    rw [funext hg]
    exact integrable_cylinder μ V g
  have h₂ (σ : Configuration) : spin σ 0 * spin σ v ≤ 1 := by
    cases ha : σ 0 <;> cases hb : σ v <;> simp [spin,ha,hb]
  have he := integral_mono h₁ (integrable_const _) h₂
  rw [integral_const, probReal_univ, one_smul] at he
  exact he

theorem plane_neg (ff : PlaneFormFactorsAt q x y) (v : Λ) :
    planePair x y (-v) = planePair x y v := by
  have e (w l : ℕ) : periodicPair x y (-v) w l = periodicPair x y v w l := by
    have h := periodic_twoAt x y v 0 w l
    rw [zero_sub, map_zero] at h
    have f : twoAt (reduce w l v) 0 = twoAt 0 (reduce w l v) := by
      funext σ; unfold twoAt; ring
    rw [← h, f, periodic_eq]
    rfl
  have g (w) : cylinderPair x y (-v) w = cylinderPair x y v w := by
    apply tendsto_nhds_unique ((ff (-v)).1 w)
    exact ((ff v).1 w).congr' (Eventually.of_forall (fun l => (e w l).symm))
  apply tendsto_nhds_unique (ff (-v)).2.1
  exact (ff v).2.1.congr' (Eventually.of_forall (fun w => (g w).symm))

theorem pair_neg (h : realPhase q x y) (v : Λ) :
    Plus.pair x y (-v) = Plus.pair x y v := by
  have g := atPlus_tendsto h.1.le h.2.1.le v 0
  rw [zero_sub] at g
  have g' := atPlus_tendsto h.1.le h.2.1.le 0 v
  rw [sub_zero] at g'
  apply tendsto_nhds_unique g
  exact g'.congr' (Eventually.of_forall (fun n => by
    unfold atPlus
    apply congrArg (Plus.extMean x y (squareBox n))
    funext σ
    ring))

theorem all_pairs (h : realPhase q x y) (ff : ∀ u v, realPhase q u v → PlaneFormFactorsAt q u v)
    (v : Λ) : planePair x y v = Plus.pair x y v := by
  let Good := fun w => planePair x y w = Plus.pair x y w
  have f := ff x y h
  have hg : Good 0 := by
    have ht := Plus.plus_pair_limit h.1.le h.2.1.le 0
    have et : finiteTwoSpin x y 0 = fun _ => 1 := funext (finiteTwoSpin_origin x y)
    rw [et] at ht
    exact (Plane.plane_onsite f).trans (tendsto_nhds_unique tendsto_const_nhds ht)
  have neg {w} (hw : Good w) : Good (-w) :=
    (plane_neg f w).trans (hw.trans (pair_neg h w).symm)
  have step {w d} (hw : Good w) (hd : direction d) : Good (w+d) := by
    have he := edge_eq h ff hd
    have g := cut_limit h f hd w
    change planePair x y w = Plus.pair x y w at hw
    rw [he,hw] at g
    have hj : 0 < strength x y d := by unfold strength; split <;> first | exact h.1 | exact h.2.1
    exact cut_equality hj (pair_le_one h d) (plane_le_plus h f _) g
  have back {w d} (hw : Good w) (hd : direction d) : Good (w-d) := by
    simpa only [neg_add_rev, neg_neg, sub_eq_add_neg, add_comm] using neg (step (neg hw) hd)
  have row (m : ℤ) : Good (m,0) := by
    induction m using Int.induction_on with
    | zero => exact hg
    | succ n ih => simpa [east,Prod.add_def] using step ih (d:=east) (.inl rfl)
    | pred n ih => simpa [east,Prod.sub_def] using back ih (d:=east) (.inl rfl)
  obtain ⟨m,n⟩ := v
  change Good (m,n)
  induction n using Int.induction_on with
  | zero => exact row m
  | succ n ih => simpa [north,Prod.add_def] using step ih (d:=north) (.inr rfl)
  | pred n ih => simpa [north,Prod.sub_def] using back ih (d:=north) (.inr rfl)

end
end LinIsing.UISDC.RealSpin.Edges
