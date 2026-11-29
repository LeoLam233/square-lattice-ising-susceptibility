import IsingCommon.ISODoubleCircle
import IsingCommon.ISOCircleAverage

/-! After the inner residues in 195–198, the actual outer amplitude
extends across reciprocal angular pairs through its canceled expression.
The whole closed polyannulus, including the final unit torus, is covered. -/
namespace LinIsing.ISO

noncomputable section
open scoped Topology BigOperators

def annulusRoot (E w : ℂ) : ℂ := diskRoot (E-spectralTrace w)

def siteOuterDensity {n : ℕ} (A B : ℕ) (E : ℂ) (w : Fin n → ℂ) : ℂ :=
  pairProduct (fun i j => pairSquared (annulusRoot E (w i)) (annulusRoot E (w j)) (w i) (w j)) *
    ∏ i, annulusRoot E (w i)^A * w i^B * oneBody (annulusRoot E (w i))

theorem annulusRoot_spec {E ρ : ℝ} (hρ : 0<ρ) (h1 : ρ<1) (hE : ρ+ρ⁻¹<E)
    {w : ℂ} (hw : ρ≤‖w‖) (hup : ‖w‖≤1) :
    solvesDispersion ((E:ℂ)-spectralTrace w) (annulusRoot E w) ∧ ‖annulusRoot E w‖<ρ :=
  let h := real_circle_root hρ h1 hE hw hup
  ⟨(diskRoot_spec h.1).1,h.2⟩

theorem annulusRoot_analytic {E ρ : ℝ} (hρ : 0<ρ) (h1 : ρ<1) (hE : ρ+ρ⁻¹<E)
    {w : ℂ} (hw : ρ≤‖w‖) (hup : ‖w‖≤1) : AnalyticAt ℂ (annulusRoot E) w := by
  have hw0 := norm_pos_iff.mp (hρ.trans_le hw)
  have hz : AnalyticAt ℂ spectralTrace w := (analyticAt_id.add (analyticAt_id.inv hw0)).div_const
  exact (diskRoot_analytic_offSegment (real_circle_root hρ h1 hE hw hup).1).comp
    (f:=fun z => (E:ℂ)-spectralTrace z) (analyticAt_const.sub hz)

theorem siteOuterDensity_analytic {n A B : ℕ} {E ρ : ℝ} (hρ : 0<ρ) (h1 : ρ<1)
    (hE : ρ+ρ⁻¹<E) {w : Fin n → ℂ} (hw : ∀ i, ρ≤‖w i‖ ∧ ‖w i‖≤1) :
    AnalyticAt ℂ (siteOuterDensity A B (E:ℂ)) w := by
  let U := fun (i : Fin n) (z : Fin n → ℂ) => annulusRoot E (z i)
  have hz (i : Fin n) : AnalyticAt ℂ (fun z : Fin n → ℂ => z i) w :=
    (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin n => ℂ) i).analyticAt w
  have hU (i : Fin n) : AnalyticAt ℂ (U i) w :=
    (annulusRoot_analytic hρ h1 hE (hw i).1 (hw i).2).comp (f:=fun z : Fin n → ℂ => z i) (hz i)
  have hz0 (i) : w i≠0 := norm_pos_iff.mp (hρ.trans_le (hw i).1)
  have hgap (i j) : 1-U i w*U j w≠0 := reciprocal_gap_in_disk
    ((annulusRoot_spec hρ h1 hE (hw i).1 (hw i).2).2.trans h1) ((annulusRoot_spec hρ h1 hE (hw j).1 (hw j).2).2.trans h1)
  unfold siteOuterDensity pairProduct
  apply AnalyticAt.mul
  · apply Finset.analyticAt_fun_prod
    intro j _
    apply Finset.analyticAt_fun_prod
    intro i _
    let a : Fin n := ⟨i.val,i.isLt.trans j.isLt⟩
    exact canceled_pair_analyticAt (hU a) (hU j) (hz a) (hz j) (hz0 a) (hz0 j) (hgap a j)
  · apply Finset.analyticAt_fun_prod
    intro i _
    exact (((hU i).pow A).mul ((hz i).pow B)).mul <|
      (analyticAt_const.mul (hU i)).div (analyticAt_const.sub ((hU i).pow 2)) (by simpa only [pow_two] using hgap i i)

theorem outer_pair_inner_circle {E ρ : ℝ} (hρ : 0<ρ) (h1 : ρ<1) (hE : ρ+ρ⁻¹<E)
    {z w : ℂ} (hz : ‖z‖=ρ) (hw : ‖w‖=ρ) :
    pairH (annulusRoot E z) (annulusRoot E w)*pairH z w =
      pairSquared (annulusRoot E z) (annulusRoot E w) z w := by
  have hz' := annulusRoot_spec hρ h1 hE hz.ge (hz.le.trans h1.le)
  have hw' := annulusRoot_spec hρ h1 hE hw.ge (hw.le.trans h1.le)
  rw [mul_comm]
  symm
  apply canceled_pair_eq_H (dispersion_ne_zero hz'.1) (dispersion_ne_zero hw'.1)
    (norm_pos_iff.mp (hz ▸ hρ)) (norm_pos_iff.mp (hw ▸ hρ))
    (reciprocal_gap_in_disk (hz'.2.trans h1) (hw'.2.trans h1))
    (reciprocal_gap_in_disk (hz ▸ h1) (hw ▸ h1))
  rw [dispersion_sum hz'.1,dispersion_sum hw'.1]
  dsimp [spectralTrace]
  ring

theorem siteOuter_unit {n A B : ℕ} (E : ℂ) :
    (n.factorial:ℂ)⁻¹ * torusMean 1 (siteOuterDensity (n:=n) A B E)=siteCoefficient n A (B:ℤ) E := by
  have hu (t : ℝ) : annulusRoot E (siteCirclePoint 1 t)=angleRoot E t := by
    unfold annulusRoot spectralTrace siteCirclePoint angleRoot
    rw [Complex.ofReal_one,one_mul,anglePoint_trace]
    ring_nf
  unfold torusMean siteOuterDensity siteCoefficient actualPairs
  simp_rw [hu]
  simp only [siteCirclePoint,Complex.ofReal_one,one_mul,zpow_natCast,mul_inv_rev]
  ring

end
end LinIsing.ISO
