import IsingCommon.ISOSiteFourier
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! Holomorphy of the actual, uniquely selected open-unit-disk root
at every parameter off the segment, without a principal-cut assumption
on the unnormalized quadratic discriminant. -/
namespace LinIsing.ISO

noncomputable section
open Filter Set
open scoped Topology BigOperators

theorem offSegment_open : IsOpen {w : ℂ | offSegment w} :=
  (isOpen_ne_fun Complex.continuous_im continuous_const).union (isOpen_lt continuous_const Complex.continuous_re.abs)

theorem diskRoot_analytic_offSegment {W : ℂ} (hW : offSegment W) : AnalyticAt ℂ diskRoot W := by
  obtain ⟨hs,hn⟩ := diskRoot_spec hW
  let b := diskRoot W-W
  have hb2 : b^2=W^2-1 := by dsimp [b]; unfold solvesDispersion at hs; linear_combination hs
  have hb : b≠0 := by
    intro h
    have hd : W^2=1 := by rw [h,zero_pow (by decide : 2≠0)] at hb2; linear_combination -hb2
    have hnorm : ‖W‖^2=1 := by rw [←norm_pow,hd,norm_one]
    have hroot : diskRoot W=W := sub_eq_zero.mp h
    rw [hroot] at hn
    nlinarith [norm_nonneg W]
  let D := fun z : ℂ => (z^2-1)/b^2
  let F := fun z : ℂ => z+b*(D z)^(2⁻¹:ℂ)
  have hD : D W=1 := by dsimp [D]; rw [←hb2,div_self (pow_ne_zero 2 hb)]
  have hF : F W=diskRoot W := by simp [F,hD,b]
  have hsD : D W∈Complex.slitPlane := by rw [hD]; exact Or.inl (by norm_num)
  have haD : AnalyticAt ℂ D W := by dsimp [D]; fun_prop (disch := exact pow_ne_zero 2 hb)
  have ha : AnalyticAt ℂ F W := analyticAt_id.add (analyticAt_const.mul (haD.cpow analyticAt_const hsD))
  have hinside : ∀ᶠ z in 𝓝 W, ‖F z‖<1 := ha.continuousAt.norm.eventually_lt continuousAt_const (by rwa [hF])
  apply ha.congr
  filter_upwards [hinside,offSegment_open.mem_nhds hW] with z hz hzo
  symm
  apply diskRoot_unique hzo _ hz
  have hsq := Complex.cpow_nat_inv_pow (D z) (n:=2) (by decide)
  have he : b^2*(D z) = z^2-1 := by dsimp [D]; field_simp [hb]
  unfold solvesDispersion
  dsimp only [F]
  linear_combination b^2*hsq + he

theorem physical_root_angle_analytic {E : ℂ} (hE : E.im≠0 ∨ 2 < |E.re|) (q : ℝ) :
    AnalyticAt ℂ (angleRoot E) (q:ℂ) := by
  have h := energy_angle_offSegment hE q
  rw [Complex.ofReal_cos] at h
  exact (diskRoot_analytic_offSegment h).comp (f:=fun z : ℂ => E-Complex.cos z) (analyticAt_const.sub Complex.analyticAt_cos)

theorem physical_root_joint_analytic {E q : ℂ} (h : offSegment (E-Complex.cos q)) :
    AnalyticAt ℂ (fun x : ℂ × ℂ => angleRoot x.1 x.2) (E,q) := by
  have hg : AnalyticAt ℂ (fun x : ℂ × ℂ => x.1-Complex.cos x.2) (E,q) :=
    analyticAt_fst.sub (Complex.analyticAt_cos.comp (f:=fun x : ℂ × ℂ => x.2) analyticAt_snd)
  exact (diskRoot_analytic_offSegment h).comp (f:=fun x : ℂ × ℂ => x.1-Complex.cos x.2) hg

theorem siteBase_continuous_slit {n : ℕ} (A : ℕ) {E : ℂ} (hE : E.im≠0 ∨ 2 < |E.re|) :
    Continuous (siteBase (N:=n) A E) := by
  have hu (q : Fin n → ℝ) (i : Fin n) : ‖angleRoot E (q i)‖ < 1 := by
    unfold angleRoot
    rw [← Complex.ofReal_cos]
    exact (diskRoot_spec (energy_angle_offSegment hE (q i))).2
  have h1 : Continuous (fun q : ℝ => angleRoot E q) := continuous_iff_continuousAt.mpr fun q =>
    (physical_root_angle_analytic hE q).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hroot (i : Fin n) : Continuous (fun q : Fin n → ℝ => angleRoot E (q i)) := h1.comp (continuous_apply i)
  have hangle (i : Fin n) : Continuous (fun q : Fin n → ℝ => anglePoint (q i)) := by unfold anglePoint; fun_prop
  unfold siteBase actualPairs pairProduct
  apply Continuous.mul
  · apply continuous_finsetProd
    intro j _
    apply continuous_finsetProd
    intro i _
    let a : Fin n := ⟨i.val,i.isLt.trans j.isLt⟩
    unfold pairSquared
    have hnum := ((hroot a).mul (hroot j)).neg.div ((hangle a).mul (hangle j))
      (fun _ => mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    have hquot := ((hangle a).sub (hangle j)).div (continuous_const.sub ((hroot a).mul (hroot j)))
      (fun q => reciprocal_gap_in_disk (hu q a) (hu q j))
    exact hnum.mul (hquot.pow 2)
  · apply continuous_finsetProd
    intro i _
    apply (hroot i).pow A |>.mul
    unfold oneBody
    exact (continuous_const.mul (hroot i)).div (continuous_const.sub ((hroot i).pow 2))
      (fun q => by rw [pow_two]; exact reciprocal_gap_in_disk (hu q i) (hu q i))

end
end LinIsing.ISO
