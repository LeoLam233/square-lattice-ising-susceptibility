import IsingCommon.UISDCMainTargets
import IsingCommon.UISDCLocalCollarTargets

/-! Main theorem 2.1(vi)–(vii). Locally a one-sided collar is given by a
conformal chart taking an open real interval to the actual frontier and the
open upper half-disk to the physical side. The arc may depend on the order. -/

namespace LinIsing.UISDC.Quantitative
noncomputable section
open Set Filter Complex
open scoped Topology

def circleArcJets (f : ℂ → ℂ) (D : Set ℂ) (r : Nat) : Prop :=
  ∃ a > (0:ℝ), ∃ ψ : ℂ → ℂ,
    let U := Metric.ball (0:ℂ) a
    let P := {z ∈ U | 0 < z.im}
    let C := {z ∈ U | 0 ≤ z.im}
    let I := {z ∈ U | z.im = 0}
    AnalyticOnNhd ℂ ψ U ∧ InjOn ψ U ∧ (∀ z ∈ U, deriv ψ z ≠ 0) ∧
    IsOpen (ψ '' U) ∧ ψ '' P = D ∩ ψ '' U ∧ ψ '' I = frontier D ∩ ψ '' U ∧
    ∀ j ≤ r, ∃ g : ℂ → ℂ, ContinuousOn g (ψ '' C) ∧ EqOn g (iteratedDeriv j f) (ψ '' P)

/-- Inward jets of the full functions in their own temperature or disk
variables. A new nonempty boundary arc may be chosen for every r. -/
def finitePhysicalJetsTarget : Prop :=
  (∀ (phase : Phase) (ratio : ℝ), 0 < ratio → ∀ r : Nat,
    circleArcJets (lineSusceptibility phase ratio) (Targets.sliceRegion phase ratio) r ∧
    ∀ Jx : ℝ, 0 < Jx →
      circleArcJets (energySusceptibility phase ratio Jx) (Targets.sliceRegion phase ratio) r) ∧
  ∀ (phase : Phase) (r : Nat), circleArcJets (Targets.isoReduced phase)
    (if phase = .high then Targets.disk else Targets.exterior) r

def unifiedVITarget : Prop :=
  Collar.noncollinearBudgetTarget ∧ Collar.isotropicBudgetTarget ∧ finitePhysicalJetsTarget

def transportedJet (f : ℂ → ℂ) (D : Set ℂ) (z₀ : ℂ) (j : Nat) : ℂ :=
  Filter.limUnder (𝓝[D] z₀) (fun z => iteratedDeriv j f z / (j.factorial : ℂ))

def transportedPhysical (f pref ψ reg : ℂ → ℂ) (z : ℂ) : ℂ :=
  pref z * f (ψ z) + reg z

/-- Local coordinate formula at the negative edge, including an analytic
unit multiplying the complete physical angular sum and an analytic additive
term; the latter includes zero as in (2665–2678). -/
def physicalTransportTarget : Prop :=
  ∀ (d : Nat) (F : Negative.Family d), Negative.Admissible F →
  ∀ η ∈ Negative.parameterSet F, ∀ (z₀ : ℂ) (B C pref reg : ℂ → ℂ),
    AnalyticAt ℂ B z₀ → AnalyticAt ℂ C z₀ → AnalyticAt ℂ pref z₀ →
    pref z₀ ≠ 0 → AnalyticAt ℂ reg z₀ →
    B z₀ = F.chart 0 η → C z₀ + B z₀ = (Real.cos (Negative.phase F) : ℂ) →
    deriv (fun z => C z + B z) z₀ ≠ 0 →
    let ψ := fun z => (C z + B z - (Real.cos (Negative.phase F) : ℂ))/B z
    (∀ᶠ z in 𝓝 z₀, B z = F.chart (ψ z) η) →
    ∃ r > (0:ℝ),
      let D := ψ ⁻¹' Negative.inwardDomain F η r
      let f := transportedPhysical (Negative.full F η) pref ψ reg
      (∀ j, Tendsto (fun z => iteratedDeriv j f z / (j.factorial : ℂ))
        (𝓝[D] z₀) (𝓝 (transportedJet f D z₀ j))) ∧
      Negative.indicator (transportedJet f D z₀) =
        Negative.indicatorConstant * ‖deriv (fun z => C z+B z) z₀ / B z₀‖

def unifiedVIITarget : Prop :=
  Radial.sharpRadialTarget ∧ Negative.negativeIndicatorTarget ∧ physicalTransportTarget

end
end LinIsing.UISDC.Quantitative
