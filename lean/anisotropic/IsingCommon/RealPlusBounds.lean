import IsingCommon.RealStationary
import IsingCommon.RealPeriodicComparison
import IsingCommon.RealPressure

/-! Pair monotonicity in a finite plus volume, derived by embedding both
volumes into an auxiliary torus and using nested hard pins. Each endpoint
is allowed to lie on the outer collar. -/
namespace LinIsing.UISDC.RealSpin.Edges
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory
open scoped BigOperators Topology

variable {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]

def twoAt (i j : W) (σ : W → Bool) := sgn σ i * sgn σ j

omit [AddCommGroup W] in
theorem twoAt_pos (i j : W) : Positive (twoAt i j) := (Positive.spin i).mul (Positive.spin j)

def atPlus (x y : ℝ) (D : Finset Λ) (i j : Λ) :=
  Plus.extMean x y D (fun σ => spin σ i * spin σ j)

theorem atPlus_eq (x y : ℝ) (D : Finset Λ) (i j : Λ) :
    atPlus x y D i j = avg (fixed D x y) (fun σ => plusSpin σ i * plusSpin σ j) := by
  unfold atPlus Plus.extMean
  rw [plus_boundaryMean]
  simp only [plus_splice, avg, isingExpectation, IsingBulk.Anisotropic.PhysicalField.mean,
    Graph.weights, isingWeight, isingPartition, fixed_eq]

omit [AddCommGroup W] in
theorem pinned_observable {V : Type} [Fintype V] [DecidableEq V] (e : V ↪ W)
    (H A : Obs W) (G : Obs V) (c : ℝ)
    (h : ∀ a, H (paste e a (fun _ => true)) = G a + c) :
    tilted H (pin (outside e)) A = avg G (fun a => A (paste e a (fun _ => true))) := by
  classical
  rw [tilted_eq, avg_eq]
  unfold numerator partition
  simp only [← mul_assoc]
  rw [pinned_sum e (fun σ => Real.exp (H σ) * A σ), pinned_sum e (fun σ => Real.exp (H σ))]
  simp only [h, Real.exp_add]
  have he (a : V → Bool) : Real.exp (G a) * Real.exp c * A (paste e a (fun _ => true)) =
      Real.exp (G a) * A (paste e a (fun _ => true)) * Real.exp c := by ring
  simp_rw [he, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero _)

theorem pinned_twoAt (D : Finset Λ) (φ : Λ →+ W) (hc : Set.InjOn φ (↑(collar D) : Set Λ))
    (x y : ℝ) {i j : Λ} (hi : i ∈ collar D) (hj : j ∈ collar D) :
    tilted (periodic φ x y) (pin (outside (incl D φ (hc.mono (inside_collar D)))))
      (twoAt (φ i) (φ j)) = atPlus x y D i j := by
  let h : Set.InjOn φ (↑D : Set Λ) := hc.mono (inside_collar D)
  rw [pinned_observable _ _ _ _ _ (pinned_periodic D φ h hc x y), atPlus_eq]
  apply congrArg (avg _)
  funext a
  unfold twoAt
  rw [paste_value D φ h a i (fun _ hk e => hc (inside_collar D hk) hi e),
    paste_value D φ h a j (fun _ hk e => hc (inside_collar D hk) hj e)]

theorem outside_anti {D E : Finset Λ} (φ : Λ →+ W) (h : D ⊆ E)
    (hd : Set.InjOn φ (↑D : Set Λ)) (he : Set.InjOn φ (↑E : Set Λ)) :
    outside (incl E φ he) ⊆ outside (incl D φ hd) := by
  classical
  intro z hz
  simp only [outside, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  rintro ⟨i,hi⟩
  exact hz ⟨⟨i,h i.property⟩,hi⟩

theorem atPlus_anti {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {D E : Finset Λ}
    (h : D ⊆ E) {i j : Λ} (hi : i ∈ collar D) (hj : j ∈ collar D) (hi' : i ∈ E) (hj' : j ∈ E) :
    atPlus x y E i j ≤ atPlus x y D i j := by
  obtain ⟨w,hw,hw'⟩ := ((eventual_collar D).and (eventual_collar E)).exists
  obtain ⟨l,hl,hl'⟩ := (hw.and hw').exists
  let φ := reduce w l
  rw [← pinned_twoAt D φ hl _ _ hi hj,
    ← pinned_twoAt E φ hl' _ _ (inside_collar E hi') (inside_collar E hj')]
  exact pin_mono (periodic_pos φ hx hy) (twoAt_pos _ _) (outside_anti φ h _ _)

theorem atPlus_tendsto {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (i j : Λ) :
    Tendsto (fun n => atPlus x y (squareBox n) i j) atTop (𝓝 (Plus.pair x y (j-i))) := by
  obtain ⟨μ,hp,hμ,_⟩ := Plus.state_and_cluster hx hy
  let _ := hp.1
  let f := fun σ => spin σ 0 * spin σ (j-i)
  have ha := hμ _ ((Plus.pair_cylinder 0 (j-i)).shift i)
  have he : (∫ σ, f (latticeShift i σ) ∂μ) = correlation μ (j-i) := by
    have hm := (hμ.stationary hx hy) i
    rw [← integral_map hm.measurable.aemeasurable
      ((Plus.pair_cylinder 0 (j-i)).cont.aestronglyMeasurable), hm.map_eq]
    rfl
  have e (σ : Configuration) : f (latticeShift i σ) = spin σ i * spin σ j := by
    simp [f,spin,latticeShift]
  change Tendsto (fun n => Plus.extMean x y (squareBox n) (fun σ => f (latticeShift i σ)))
    atTop (𝓝 (∫ σ, f (latticeShift i σ) ∂μ)) at ha
  rw [he, hμ.pair_eq hx hy] at ha
  simp_rw [e] at ha
  exact ha

theorem pair_le_atPlus {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (D : Finset Λ)
    {i j : Λ} (hi : i ∈ collar D) (hj : j ∈ collar D) :
    Plus.pair x y (j-i) ≤ atPlus x y D i j := by
  apply le_of_tendsto (atPlus_tendsto hx hy i j)
  filter_upwards [finite_in_box (collar D)] with n hn
  exact atPlus_anti hx hy ((inside_collar D).trans hn) hi hj (hn hi) (hn hj)

end
end LinIsing.UISDC.RealSpin.Edges
