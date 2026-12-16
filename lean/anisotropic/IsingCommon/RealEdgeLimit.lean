import IsingCommon.RealTorusPressure
import IsingCommon.RealPeriodicContinuity

/-! Taking the two thermodynamic limits and only then the one-sided
coupling increment proves saturation of each nearest bond. -/
namespace LinIsing.UISDC.RealSpin.Edges
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory
open scoped BigOperators Topology

def density (n : ℕ) : ℝ := (2*n+1 : ℝ) / (2*n+4 : ℝ)

theorem density_limit : Tendsto density atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 2*(n:ℝ)+4) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    linarith [(Nat.cast_nonneg (α:=ℝ) n)]
  have ht : Tendsto (fun n : ℕ => 3 / (2*(n:ℝ)+4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  have he := ht.const_sub 1
  rw [sub_zero] at he
  apply he.congr'
  exact Eventually.of_forall (fun n => by unfold density; field_simp; ring)

theorem density_window (w l : ℕ) :
    ((window w l).card : ℝ) / Fintype.card (Rectangle w l) = density l * density w := by
  have e (n : ℕ) : (Finset.Icc (-(n:ℤ)) n).card = 2*n+1 := by rw [Int.card_Icc]; omega
  simp only [window,Finset.card_product,e,Rectangle,Fintype.card_prod,Side,ZMod.card,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,density]
  rw [div_mul_div_comm]

theorem collar_in_window (w l : ℕ) :
    collar (window w l) ⊆ window (w+1) (l+1) := by
  intro i hi
  have hs (d : Λ) (hd : direction d) (h : i ∈ surround (window w l) d) :
      i ∈ window (w+1) (l+1) := by
    have hg : i ∈ window w l ∨ i+d ∈ window w l ∨ i-d ∈ window w l := by
      rcases Finset.mem_union.mp h with h'|h'
      · exact (mem_anchors.mp h').imp_right Or.inl
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h'
      rw [add_sub_cancel_right]
      rcases mem_anchors.mp hj with hh|hh
      · exact Or.inr (Or.inr hh)
      · exact Or.inl hh
    rcases hd with rfl|rfl <;>
      simp only [east,north,window,Finset.mem_product,Finset.mem_Icc,
        Prod.add_def,Prod.sub_def,Nat.cast_add,Nat.cast_one] at hg ⊢ <;> omega
  rcases Finset.mem_union.mp hi with h|h
  · exact hs east (.inl rfl) h
  · exact hs north (.inr rfl) h

def increased (d : Λ) (x y δ : ℝ) : ℝ × ℝ :=
  if d = east then (x+δ,y) else (x,y+δ)

theorem increased_periodic {d : Λ} (hd : direction d) (x y δ : ℝ) (w l : ℕ)
    (σ : Rectangle w l → Bool) :
    periodic (reduce w l) (increased d x y δ).1 (increased d x y δ).2 σ =
      periodic (reduce w l) x y σ + δ * dir (reduce w l d) σ := by
  have hn : north ≠ east := by simp [north,east]
  rcases hd with rfl | rfl <;> simp [periodic, increased,hn] <;> ring

theorem comparison_at_increased {x y δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hδ : 0 < δ) {d : Λ} (hd : direction d) {q : Phase} {u v : ℝ}
    (huv : (u,v) = increased d x y δ) (ff : PlaneFormFactorsAt q u v) :
    Plus.pair x y d ≤ planePair u v d := by
  have h (w l : ℕ) : δ * (density l * density w) * Plus.pair x y d ≤
      δ * periodicPair u v d w l + (1-density l*density w) * Real.log 2 := by
    have he := torus_pressure (window w l) (reduce w l)
      ((inj_window w l).mono (collar_in_window w l)) hx hy hδ hd (increased_periodic hd x y δ w l)
    rw [← huv, density_window] at he
    rw [periodic_eq]
    exact he
  have hc (w : ℕ) : δ * density w * Plus.pair x y d ≤
      δ * cylinderPair u v d w + (1-density w) * Real.log 2 := by
    have ht := density_limit.mul_const (density w)
    rw [one_mul] at ht
    exact le_of_tendsto_of_tendsto ((ht.const_mul δ).mul_const (Plus.pair x y d))
      ((((ff d).1 w).const_mul δ).add ((ht.const_sub 1).mul_const (Real.log 2)))
      (Eventually.of_forall (h w))
  have g := le_of_tendsto_of_tendsto ((density_limit.const_mul δ).mul_const (Plus.pair x y d))
    (((ff d).2.1.const_mul δ).add ((density_limit.const_sub 1).mul_const (Real.log 2)))
    (Eventually.of_forall hc)
  simp only [mul_one, sub_self, zero_mul, add_zero] at g
  exact le_of_mul_le_mul_left g hδ

theorem plane_le_plus {q : Phase} {x y : ℝ} (h : realPhase q x y)
    (ff : PlaneFormFactorsAt q x y) (v : Λ) : planePair x y v ≤ Plus.pair x y v := by
  apply ge_of_tendsto (Plus.plus_pair_limit h.1.le h.2.1.le v)
  filter_upwards [finite_in_box {v}] with R hR
  apply le_of_tendsto (ff v).2.1
  filter_upwards [periodic_bounds x y h.1 h.2.1 v R (hR (Finset.mem_singleton_self v))] with w hw
  exact le_of_tendsto ((ff v).1 w) (hw.mono (fun _ hz => hz.2))

theorem edge_eq {q : Phase} {x y : ℝ} (h : realPhase q x y)
    (ff : ∀ u v, realPhase q u v → PlaneFormFactorsAt q u v)
    {d : Λ} (hd : direction d) : planePair x y d = Plus.pair x y d := by
  refine le_antisymm (plane_le_plus h (ff x y h) d) ?_
  have ht : Tendsto (increased d x y) (𝓝[>] (0:ℝ)) (𝓝 (x,y)) := by
    have he : increased d x y 0 = (x,y) := by simp [increased]
    have hc : Continuous (increased d x y) := by
      unfold increased
      by_cases hd' : d = east <;> simp only [hd', ite_true, ite_false] <;> fun_prop
    exact he ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ((Plane.scalar_continuity h ff d).tendsto.comp ht)
  filter_upwards [self_mem_nhdsWithin, ht.eventually ((Plane.real_open q).mem_nhds h)]
    with δ hδ hh
  exact comparison_at_increased h.1.le h.2.1.le hδ hd rfl (ff _ _ hh)

end
end LinIsing.UISDC.RealSpin.Edges
