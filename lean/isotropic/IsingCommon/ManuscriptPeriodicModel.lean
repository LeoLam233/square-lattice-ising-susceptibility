import IsingCommon.UISDCExternalSite
import Mathlib.Data.ZMod.Basic

/-! Real two-spin functions on finite periodic rectangles. The first coordinate
is the transfer direction. Both side lengths tend to infinity through even integers. -/
noncomputable section
namespace LinIsing.UISDC.RealPlane
open Filter MeasureTheory External BoundaryJets.Physical
open scoped Topology BigOperators

abbrev Side (n : ℕ) := ZMod (2*n+4)
abbrev Rectangle (w l : ℕ) := Side l × Side w

def periodicPair (x y : ℝ) (v : LatticeSite) (w l : ℕ) : ℝ := by
  classical
  let spin (σ : Rectangle w l → Bool) (i : Rectangle w l) : ℝ := if σ i then 1 else -1
  let wt (σ : Rectangle w l → Bool) := Real.exp
    (x * ∑ i, spin σ i * spin σ (i.1+1,i.2) +
     y * ∑ i, spin σ i * spin σ (i.1,i.2+1))
  exact (∑ σ, wt σ * spin σ 0 * spin σ ((v.1 : Side l),(v.2 : Side w))) / ∑ σ, wt σ

def cylinderPair (x y : ℝ) (v : LatticeSite) (w : ℕ) : ℝ :=
  limUnder atTop (periodicPair x y v w)

def planePair (x y : ℝ) (v : LatticeSite) : ℝ := limUnder atTop (cylinderPair x y v)

/-- The scalar periodic spin expansion in the physical, real angular normalization.
It specifies no Gibbs measure, one-site mean, or response to an external field. -/
def PlaneFormFactorsAt (phase : Phase) (x y : ℝ) : Prop :=
  ∀ v : LatticeSite,
    (∀ w, Tendsto (periodicPair x y v w) atTop (𝓝 (cylinderPair x y v w))) ∧
    Tendsto (cylinderPair x y v) atTop (𝓝 (planePair x y v)) ∧
    HasSum (fun k : ℕ => realPrefix phase (realP x y) *
      publishedSiteParticle x y v (particleIndex phase k))
      (planePair x y v - realSquaredMagnetization phase (realP x y))

/-- The printed series is an ordered limit over positive particle numbers.
The termwise summability used by the formal proof is established separately. -/
def OrderedPlaneSeries (phase : Phase) (x y : ℝ) : Prop :=
  ∀ v : LatticeSite,
    (∀ w, Tendsto (periodicPair x y v w) atTop (𝓝 (cylinderPair x y v w))) ∧
    Tendsto (cylinderPair x y v) atTop (𝓝 (planePair x y v)) ∧
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      realPrefix phase (realP x y) * publishedSiteParticle x y v (particleIndex phase k))
      atTop (𝓝 (planePair x y v - realSquaredMagnetization phase (realP x y)))

theorem unordered_plane_series {phase : Phase} {x y : ℝ}
    (printed : OrderedPlaneSeries phase x y)
    (summable : ∀ v, Summable (fun k : ℕ => realPrefix phase (realP x y) *
      publishedSiteParticle x y v (particleIndex phase k))) : PlaneFormFactorsAt phase x y := by
  intro v
  refine ⟨(printed v).1,(printed v).2.1,?_⟩
  have h := (summable v).hasSum
  rwa [← tendsto_nhds_unique h.tendsto_sum_nat (printed v).2.2]

end LinIsing.UISDC.RealPlane
