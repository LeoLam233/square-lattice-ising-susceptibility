import IsingCommon.ISOTorusResidue
import IsingCommon.ManuscriptContours

/-! All outer circles in ISO 195–198 can be moved together from an
inner radius to one if the canceled amplitude is holomorphic on the
closed polyannulus. The scalar annular Cauchy theorem is used in each
individual variable, with the others fixed. -/
namespace LinIsing.ISO

noncomputable section
open Set Metric MeasureTheory
open scoped Topology BigOperators

def closedPolyannulus (n : ℕ) (r R : ℝ) : Set (Fin n → ℂ) := {v | ∀ i,r≤‖v i‖ ∧ ‖v i‖≤R}

theorem snoc_mem_polyannulus {n : ℕ} {r R : ℝ} {v : Fin n → ℂ} {w : ℂ} :
    Fin.snoc v w∈closedPolyannulus (n+1) r R ↔ v∈closedPolyannulus n r R ∧ r≤‖w‖ ∧ ‖w‖≤R := by
  simp only [closedPolyannulus,mem_ofPred_eq,Fin.forall_iff_castSucc,Fin.snoc_last,Fin.snoc_castSucc]
  tauto

theorem circle_torus_interchange {n : ℕ} (r R : ℝ) (G : (Fin n → ℂ) → ℂ → ℂ)
    (hc : Continuous (fun x : ℝ × (Fin n → ℝ) => G (fun i => siteCirclePoint r (x.2 i)) (siteCirclePoint R x.1))) :
    Real.circleAverage (fun w => torusMean r (fun z => G z w)) 0 R =
      torusMean r (fun z => Real.circleAverage (G z) 0 R) := by
  let F := fun x : ℝ × (Fin n → ℝ) => G (fun i => siteCirclePoint r (x.2 i)) (siteCirclePoint R x.1)
  have hi : IntegrableOn F (angleWindow ×ˢ angularCube n) volume :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod (cube_compact n))
  rw [Measure.volume_eq_prod,IntegrableOn,←Measure.prod_restrict] at hi
  have hf : (∫ t in angleWindow, ∫ a in angularCube n,F (t,a)) = ∫ a in angularCube n, ∫ t in angleWindow,F (t,a) :=
    integral_integral_swap hi
  simp_rw [circleMean_window,torusMean,integral_const_mul]
  dsimp only [F] at hf
  rw [hf]
  ring

theorem torusMean_congr {n : ℕ} {r : ℝ} (hr : 0≤r) {F G : (Fin n → ℂ) → ℂ}
    (h : ∀ v,(∀ i, ‖v i‖=r) → F v=G v) : torusMean r F=torusMean r G := by
  unfold torusMean
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun a => h _ (fun i => norm_siteCirclePoint hr (a i))

theorem torusMean_annular {r R : ℝ} (hr : 0<r) (hR : r≤R) (n : ℕ) :
    ∀ G : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ G (closedPolyannulus n r R) →
      torusMean R G=torusMean r G := by
  induction n with
  | zero =>
    intro G _
    rw [torusMean_zero,torusMean_zero]
  | succ n ih =>
    intro G hG
    let H := fun (v : Fin n → ℂ) (w : ℂ) => G (Fin.snoc v w)
    have hr0 := hr.le
    have hR0 := hr0.trans hR
    have hcircle {s} (hs : r≤s ∧ s≤R) (a : Fin (n+1) → ℝ) :
        (fun i => siteCirclePoint s (a i))∈closedPolyannulus (n+1) r R := fun i => by
      rw [norm_siteCirclePoint (hr0.trans hs.1)]; exact hs
    have hc {s} (hs : r≤s ∧ s≤R) : Continuous (fun a : Fin (n+1) → ℝ => G (fun i => siteCirclePoint s (a i))) := by
      have hpoint : Continuous (fun a : Fin (n+1) → ℝ => fun i => siteCirclePoint s (a i)) := by
        unfold siteCirclePoint anglePoint
        fun_prop
      exact continuous_iff_continuousAt.mpr fun a => (hG _ (hcircle hs a)).continuousAt.comp hpoint.continuousAt
    have hmix {s} (hs : r≤s ∧ s≤R) :
        Continuous (fun x : ℝ × (Fin n → ℝ) => H (fun i => siteCirclePoint r (x.2 i)) (siteCirclePoint s x.1)) := by
      let f := fun x : ℝ × (Fin n → ℝ) => (Fin.snoc (fun i => siteCirclePoint r (x.2 i)) (siteCirclePoint s x.1) : Fin (n+1) → ℂ)
      have hfc : Continuous f := by unfold f siteCirclePoint anglePoint; fun_prop
      have hf (x) : f x∈closedPolyannulus (n+1) r R := by
        apply snoc_mem_polyannulus.mpr
        constructor
        · intro i; rw [norm_siteCirclePoint hr0]; exact ⟨le_rfl,hR⟩
        · rw [norm_siteCirclePoint (hr0.trans hs.1)]; exact hs
      exact continuous_iff_continuousAt.mpr fun x => (hG _ (hf x)).continuousAt.comp hfc.continuousAt
    have hfixed (w : ℂ) (hw : r≤‖w‖ ∧ ‖w‖≤R) :
        AnalyticOnNhd ℂ (fun v : Fin n → ℂ => H v w) (closedPolyannulus n r R) := by
      let f := fun v : Fin n → ℂ => (Fin.snoc v w : Fin (n+1) → ℂ)
      intro v hv
      exact (hG (f v) (snoc_mem_polyannulus.mpr ⟨hv,hw⟩)).comp (f:=f) (snoc_analytic_left v w)
    have hlast (v : Fin n → ℂ) (hv : ∀ i,‖v i‖=r) :
        Real.circleAverage (H v) 0 R=Real.circleAverage (H v) 0 r := by
      have hvin : v∈closedPolyannulus n r R := fun i => by rw [hv i]; exact ⟨le_rfl,hR⟩
      have han (w : ℂ) (hw : r≤‖w‖ ∧ ‖w‖≤R) : AnalyticAt ℂ (H v) w := by
        let f := fun z : ℂ => (Fin.snoc v z : Fin (n+1) → ℂ)
        exact (hG (f w) (snoc_mem_polyannulus.mpr ⟨hvin,hw⟩)).comp (f:=f) (snoc_analytic_right v w)
      apply LinIsing.ManuscriptContours.annular_circle_average hr hR
      · intro w hw
        exact (han w ⟨by simpa using hw.2,by simpa using hw.1⟩).continuousAt.continuousWithinAt
      · intro w hw
        exact (han w ⟨(show r<‖w‖ by simpa using hw.2).le,(show ‖w‖<R by simpa using hw.1).le⟩).differentiableAt
    rw [torusMean_snoc R G (hc ⟨hR,le_rfl⟩),torusMean_snoc r G (hc ⟨le_rfl,hR⟩)]
    change Real.circleAverage (fun w => torusMean R (fun v => H v w)) 0 R=Real.circleAverage (fun w => torusMean r (fun v => H v w)) 0 r
    calc
      _ = Real.circleAverage (fun w => torusMean r (fun v => H v w)) 0 R := by
        apply Real.circleAverage_congr_sphere
        intro w hw
        have hw' : ‖w‖=R := by simpa [abs_of_nonneg hR0] using hw
        exact ih _ (hfixed w ⟨hR.trans hw'.ge,hw'.le⟩)
      _ = torusMean r (fun v => Real.circleAverage (H v) 0 R) := circle_torus_interchange r R H (hmix ⟨hR,le_rfl⟩)
      _ = torusMean r (fun v => Real.circleAverage (H v) 0 r) := torusMean_congr hr0 hlast
      _ = _ := (circle_torus_interchange r r H (hmix ⟨le_rfl,hR⟩)).symm

end
end LinIsing.ISO
