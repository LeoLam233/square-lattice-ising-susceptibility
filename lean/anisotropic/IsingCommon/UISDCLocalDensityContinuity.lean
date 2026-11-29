import IsingCommon.UISDCLocalMovingAnalytic
import IsingCommon.UISDCLocalWindingReflection

/-! Continuous physical residue as a function of the original real
shape. The nonzero divided weight recovers all one- and two-body gaps.
The derivative of the complete dispersion is re-evaluated locally as
the sum of the true analytic temperature partials. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric MeasureTheory
open IsingBulk.AnisoF002.Isotropic IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators

theorem complexify_continuous (d : ℕ) : Continuous (complexify (d:=d)) := by
  apply Continuous.subtype_mk
  exact continuous_pi (fun i => Complex.continuous_ofReal.comp ((by fun_prop : Continuous (fun x : Ambient d => x i)).comp continuous_subtype_val))

theorem winding_coords_continuous {d : ℕ} (c : ℂ) (i : Fin (d+1)) : Continuous (fun v : constrainedPlane d => shapeAngles c v i) :=
  continuous_const.add (Complex.continuous_ofReal.comp ((by fun_prop : Continuous (fun x : Ambient d => x i)).comp continuous_subtype_val))

theorem temperature_derivative_continuousAt {Y : Type*} [TopologicalSpace Y] {y : Y} {n : ℕ} {g : ℂ × ℂ → ℂ}
    {t : Y→ℂ} {q : Y→Fin n→ℂ} (ht : ContinuousAt t y) (hq : ∀ i,ContinuousAt (fun z => q z i) y)
    (hg : ∀ i,AnalyticAt ℂ g (t y,q y i)) :
    ContinuousAt (fun z => deriv (fun τ => ∑ i,g (τ,q z i)) (t z)) y := by
  let D := fun z => ∑ i,fderiv ℂ g (t z,q z i) (1,0)
  have hD : ContinuousAt D y := by
    apply tendsto_finsetSum
    intro i _
    have hA := phaseTemperatureDerivative_analyticAt (hg i)
    exact hA.continuousAt.comp (f:=fun z : Y => (t z,q z i)) (ht.prodMk (hq i))
  have hbox (i : Fin n) : ∀ᶠ z in 𝓝 y,AnalyticAt ℂ g (t z,q z i) :=
    (ht.prodMk (hq i)).eventually (hg i).eventually_analyticAt
  apply hD.congr
  filter_upwards [Filter.eventually_all.mpr hbox] with z hz
  have h (i : Fin n) : HasDerivAt (fun τ => g (τ,q z i)) (fderiv ℂ g (t z,q z i) (1,0)) (t z) :=
    (hz i).differentiableAt.hasFDerivAt.comp_hasDerivAt (t z) ((hasDerivAt_id (t z)).prodMk (hasDerivAt_const (t z) _))
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => h i)).deriv.symm

set_option maxHeartbeats 900000 in
theorem raw_oriented_density_continuousAt {Y : Type*} [TopologicalSpace Y] {y : Y} {n j : ℕ}
    (φ : ℝ) (B l : ℂ → ℂ) {t : Y→ℂ} {q : Y→Fin n→ℂ}
    (ht : ContinuousAt t y) (hl : ContinuousAt l (t y)) (hq : ∀ i,ContinuousAt (fun z => q z i) y)
    (hg : ∀ i,AnalyticAt ℂ (fun p : ℂ × ℂ => edgeDispersion φ B p.1 p.2) (t y,q y i))
    (hW : edgeDividedWeight φ B (l (t y)) (t y) (q y)≠0)
    (hD : deriv (fun τ => edgeGamma φ B τ (q y)) (t y)≠0) (ht' : t y≠0) :
    ContinuousAt (fun z => orientedDensity φ B l (q z) (t z) j) y := by
  obtain ⟨hs,hp⟩ := divided_weight_nonzero_factors _ _ _ _ _ hW
  let g := fun z i => edgeDispersion φ B (t z) (q z i)
  have hgi (i : Fin n) : ContinuousAt (fun z => g z i) y := (hg i).continuousAt.comp (f:=fun z : Y => (t z,q z i)) (ht.prodMk (hq i))
  have hnorm : ContinuousAt (fun z => particleNormalization n (l (t z))) y := by
    unfold particleNormalization
    have hArg : ContinuousAt (fun z : Y => (n:ℂ)^2*l (t z)/2) y := (continuousAt_const.mul (hl.comp ht)).div_const _
    exact (Complex.continuous_exp.continuousAt.comp hArg).div_const _
  have hOne : ContinuousAt (fun z => ∏ i,(sinh (g z i))⁻¹) y := tendsto_finsetProd Finset.univ (fun i _ => (Complex.continuous_sinh.continuousAt.comp (hgi i)).inv₀ (hs i))
  have hPair (p : Fin n×Fin n) (hp' : p∈indexPairs n) : ContinuousAt (fun z => sin ((q z p.1-q z p.2)/2)^2/sinh ((g z p.1+g z p.2)/2)^2) y :=
    ((Complex.continuous_sin.continuousAt.comp (((hq p.1).sub (hq p.2)).div_const _)).pow 2).div
      ((Complex.continuous_sinh.continuousAt.comp (((hgi p.1).add (hgi p.2)).div_const _)).pow 2) (pow_ne_zero _ (hp p hp'))
  have hsum : ContinuousAt (fun z => deriv (fun τ => edgeGamma φ B τ (q z)) (t z)) y := temperature_derivative_continuousAt ht hq hg
  have hP : ContinuousAt (fun z => ∏ p∈indexPairs n,sin ((q z p.1-q z p.2)/2)^2/sinh ((g z p.1+g z p.2)/2)^2) y := tendsto_finsetProd _ hPair
  exact ((continuousAt_const.mul ((hnorm.mul hOne).mul hP)).div hsum hD).div (ht.pow _) (pow_ne_zero _ ht')

end
end LinIsing.UISDC.Negative
