import IsingCommon.ISOTorusResidue

/-! Adding π to every angular coordinate preserves the normalized
product Haar measure in the independent coordinates of ISO 225–229. -/
namespace LinIsing.ISO

noncomputable section
open Set Metric
open scoped Topology BigOperators

def unitTuple {n : ℕ} (v : Fin n → ℂ) : Prop := ∀ i, ‖v i‖=1

theorem siteCircle_abs_norm (r t : ℝ) : ‖siteCirclePoint r t‖=|r| := by simp [siteCirclePoint,anglePoint,Complex.norm_exp]

theorem snoc_unitTuple {m : ℕ} {z : Fin m → ℂ} {w : ℂ} : unitTuple (Fin.snoc z w) ↔ unitTuple z ∧ ‖w‖=1 := by
  simp only [unitTuple,Fin.forall_iff_castSucc,Fin.snoc_last,Fin.snoc_castSucc]
  tauto

theorem angular_continuous_unit {n : ℕ} {r : ℝ} (hr : |r|=1) {G : (Fin n → ℂ) → ℂ}
    (hG : ∀ z,unitTuple z → ContinuousAt G z) :
    Continuous (fun a : Fin n → ℝ => G (fun i => siteCirclePoint r (a i))) := by
  have hF : Continuous (fun a : Fin n → ℝ => fun i => siteCirclePoint r (a i)) := by unfold siteCirclePoint anglePoint; fun_prop
  exact continuous_iff_continuousAt.mpr fun a => (hG _ (fun i => (siteCircle_abs_norm r (a i)).trans hr)).comp hF.continuousAt

theorem torusMean_neg_radius (n : ℕ) : ∀ G : (Fin n → ℂ) → ℂ, (∀ z,unitTuple z → ContinuousAt G z) →
    torusMean (-1) G=torusMean 1 G := by
  induction n with
  | zero => intro G _; rw [torusMean_zero,torusMean_zero]
  | succ m ih =>
    intro G hG
    have reserv (w : ℂ) (hw : ‖w‖=1) : ∀ z : Fin m → ℂ, unitTuple z → ContinuousAt (fun v => G (Fin.snoc v w)) z := by
      intro z hz
      let f := fun v : Fin m → ℂ => (Fin.snoc v w : Fin (m+1) → ℂ)
      exact (hG (f z) (snoc_unitTuple.mpr ⟨hz,hw⟩)).comp (f:=f) (snoc_analytic_left z w).continuousAt
    rw [torusMean_snoc (-1) G (angular_continuous_unit (by norm_num) hG),
      torusMean_snoc 1 G (angular_continuous_unit (by norm_num) hG),Real.circleAverage_neg_radius]
    apply Real.circleAverage_congr_sphere
    intro w hw
    exact ih _ (reserv w (by simpa using hw))

theorem torusMean_pi_shift {n : ℕ} (G : (Fin n → ℂ) → ℂ) (hG : ∀ z,unitTuple z → ContinuousAt G z) :
    torusMean 1 (fun v => G (-v))=torusMean 1 G := by
  rw [←torusMean_neg_radius n G hG]
  unfold torusMean
  simp [siteCirclePoint,Pi.neg_def,anglePoint]

end
end LinIsing.ISO
