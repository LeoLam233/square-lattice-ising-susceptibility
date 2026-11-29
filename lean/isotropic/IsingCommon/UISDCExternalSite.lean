import IsingCommon.UISDCPhysicalObjects
import IsingCommon.UISDCRoot
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Real seed of the angular expansion, with the Gibbs state and all spins
specified. The external identity is ONGP (1.2),(1.6),(2.2),(2.9),(3.3),
(3.14)–(3.20),(4.1)–(4.2) at unit particle fugacity. No axiom is added.
The homogeneous state of this input is not presumed to be the plus state. -/
noncomputable section
namespace LinIsing.UISDC.External
open Filter Set MeasureTheory BoundaryJets.Physical
open scoped Topology BigOperators

abbrev Configuration := LatticeSite → Bool

def spin (σ : Configuration) (i : LatticeSite) : ℝ := if σ i then 1 else -1

def splice (V : Finset LatticeSite) (ξ : Configuration) (η : V → Bool) : Configuration :=
  fun i => if h : i ∈ V then η ⟨i,h⟩ else ξ i

def finiteLocalEnergy (Kx Ky : ℝ) (V : Finset LatticeSite) (σ : Configuration) : ℝ :=
  -Kx * ∑ i ∈ horizontalBondAnchors V, spin σ i * spin σ (i.1+1,i.2) -
    Ky * ∑ i ∈ verticalBondAnchors V, spin σ i * spin σ (i.1,i.2+1)

def conditionalWeight (Kx Ky : ℝ) (V : Finset LatticeSite) (ξ : Configuration)
    (η : V → Bool) : ℝ :=
  Real.exp (-finiteLocalEnergy Kx Ky V (splice V ξ η)) /
    ∑ τ : V → Bool, Real.exp (-finiteLocalEnergy Kx Ky V (splice V ξ τ))

/-- The finite-volume DLR equations, tested on every measurable exterior
event. Both the moment sum and this specification use physical sites in Z². -/
def homogeneousGibbs (Kx Ky : ℝ) (μ : Measure Configuration) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ v : LatticeSite, MeasurePreserving (fun σ i => σ (i+v) : Configuration → Configuration) μ μ) ∧
  ∀ (V : Finset LatticeSite) (η : V → Bool) (E : Set Configuration), MeasurableSet E →
    (∀ σ ∈ E, ∀ ξ, (∀ i ∉ V, σ i = ξ i) → ξ ∈ E) →
    (∫ σ in E, (if (fun i : V => σ i) = η then (1:ℝ) else 0) ∂μ) =
       ∫ σ in E, conditionalWeight Kx Ky V σ η ∂μ

def correlation (μ : Measure Configuration) (x : LatticeSite) : ℝ :=
  ∫ σ, spin σ (0,0) * spin σ x ∂μ

def realP (Kx Ky : ℝ) : ℝ := Real.sinh (2*Kx) * Real.sinh (2*Ky)
def realB (Kx Ky : ℝ) : ℝ := Real.sinh (2*Ky) / Real.sinh (2*Kx)
def realW (Kx Ky q : ℝ) : ℝ :=
  (Real.cosh (2*Kx)*Real.cosh (2*Ky) - Real.sinh (2*Ky)*Real.cos q)/Real.sinh (2*Kx)
def gamma (Kx Ky q : ℝ) : ℝ := Real.arcosh (realW Kx Ky q)
def realPrefix : Phase → ℝ → ℝ
  | .high, P => (1-P^2)^(1/4:ℝ)*P^(-(1/2):ℝ)
  | .low, P => (1-P⁻¹^2)^(1/4:ℝ)

def publishedSiteParticle (Kx Ky : ℝ) (x : LatticeSite) (n : ℕ) : ℝ :=
  Real.rpow (realB Kx Ky) ((n:ℝ)/2) / ((n.factorial:ℝ)*(2*Real.pi)^n) *
    ∫ q in angularCube n,
      let g := fun i => gamma Kx Ky (q i)
      let Z := ∏ i, Real.exp (-g i)
      (∏ i, 1/Real.sinh (g i)) *
      (∏ i, ∏ j ∈ Finset.univ.filter (i < ·),
        realB Kx Ky * Real.sin ((q i - q j)/2)^2 / Real.sinh ((g i + g j)/2)^2) *
      Z^(x.1.natAbs) * Real.cos ((x.2:ℝ) * ∑ i, q i)

def plusMean (Kx Ky : ℝ) (L : ℕ) : ℝ :=
  isingExpectation (squareBox L) 1 Kx Ky (fun _ => 0) (fun σ => plusSpin σ (0,0))

/-- Precisely the real seed. The correlation belongs to some homogeneous
zero-field Gibbs state for the real physical couplings. For the boundary
condition + the separately published order parameter is the nonnegative
square root of the stated squared magnetization. The author's identification
of this state's correlations with the plus state's is not an input. -/
def publishedONGP : Prop :=
  ∀ phase : Phase, ∀ Kx Ky : ℝ, realPhase phase Kx Ky →
    Tendsto (plusMean Kx Ky) atTop (𝓝 (Real.sqrt (realSquaredMagnetization phase (realP Kx Ky)))) ∧
    ∃ μ : Measure Configuration, homogeneousGibbs Kx Ky μ ∧
      ∀ x : LatticeSite, HasSum (fun k : ℕ => realPrefix phase (realP Kx Ky) *
        publishedSiteParticle Kx Ky x (particleIndex phase k))
        (correlation μ x - realSquaredMagnetization phase (realP Kx Ky))

theorem spin_sq (σ : Configuration) (x : LatticeSite) : spin σ x ^ 2 = 1 := by
  simp [spin]

theorem onsite (μ : Measure Configuration) [IsProbabilityMeasure μ] :
    correlation μ (0,0) = 1 := by
  unfold correlation
  simp only [← sq, spin_sq, integral_const, probReal_univ, one_smul]

/-- This use already pins the full real series at the origin for each
phase without an infinite-state uniqueness or mixing assumption. -/
theorem ongp_origin (input : publishedONGP) (phase : Phase) (Kx Ky : ℝ)
    (h : realPhase phase Kx Ky) :
    HasSum (fun k : ℕ => realPrefix phase (realP Kx Ky) *
      publishedSiteParticle Kx Ky (0,0) (particleIndex phase k))
      (1-realSquaredMagnetization phase (realP Kx Ky)) := by
  obtain ⟨_, μ, hμ, hseries⟩ := input phase Kx Ky h
  let _ : IsProbabilityMeasure μ := hμ.1
  simpa only [onsite] using hseries (0,0)

/-- The two states have the same onsite connected value. Other sites still
require the paper's translation-average, saturation and spin-flip argument. -/
theorem ongp_plus_onsite (input : publishedONGP) (phase : Phase) (Kx Ky : ℝ)
    (h : realPhase phase Kx Ky) :
    HasSum (fun k : ℕ => realPrefix phase (realP Kx Ky) *
      publishedSiteParticle Kx Ky (0,0) (particleIndex phase k))
      (realConnected phase Kx Ky (0,0)) := by
  rw [onsite_subtraction]
  exact ongp_origin input phase Kx Ky h

/-- Away from the real critical product the positive corner is strictly
above S+T, hence W(q)>1 on the entire real circle. -/
theorem realW_gt_one (phase : Phase) {Kx Ky : ℝ} (h : realPhase phase Kx Ky) (q : ℝ) :
    1 < realW Kx Ky q := by
  have hx := Real.sinh_pos_iff.mpr (show 0 < 2*Kx by linarith [h.1])
  have hy := Real.sinh_pos_iff.mpr (show 0 < 2*Ky by linarith [h.2.1])
  have hp : Real.sinh (2*Kx)*Real.sinh (2*Ky) ≠ 1 := by
    cases phase with
    | high => exact ne_of_lt h.2.2.2
    | low => exact ne_of_gt h.2.2
  have hc : (Real.cosh (2*Kx)*Real.cosh (2*Ky))^2 -
      (Real.sinh (2*Kx)+Real.sinh (2*Ky))^2 =
      (Real.sinh (2*Kx)*Real.sinh (2*Ky)-1)^2 := by
    rw [mul_pow,Real.cosh_sq,Real.cosh_sq]
    ring
  have hh : Real.sinh (2*Kx)+Real.sinh (2*Ky) <
      Real.cosh (2*Kx)*Real.cosh (2*Ky) := by
    apply (sq_lt_sq₀ (add_pos hx hy).le (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)).le).mp
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hp)]
  unfold realW
  rw [lt_div_iff₀ hx,one_mul]
  linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one q) hy.le]

theorem gamma_pos (phase : Phase) {Kx Ky : ℝ} (h : realPhase phase Kx Ky) (q : ℝ) :
    0 < gamma Kx Ky q := Real.arcosh_pos (realW_gt_one phase h q)

theorem real_angularEnergy (Kx Ky q : ℝ) :
    angularEnergy ((Kx:ℂ),(Ky:ℂ)) q = (realW Kx Ky q : ℂ) := by
  unfold angularEnergy angularNumerator A S T z w realW
  push_cast
  rfl

/-- Identifies the positive physical Boltzmann root of the published site
integral with precisely the unique disk root selected in the complete coefficient. -/
theorem published_root_is_angular (phase : Phase) {Kx Ky : ℝ} (h : realPhase phase Kx Ky)
    (q : ℝ) : Angular.root (angularEnergy ((Kx:ℂ),(Ky:ℂ)) q) =
      (Real.exp (-gamma Kx Ky q) : ℂ) := by
  have hg := gamma_pos phase h q
  have heq : Complex.cosh (gamma Kx Ky q : ℂ) = (realW Kx Ky q : ℂ) := by
    rw [← Complex.ofReal_cosh]
    exact_mod_cast Real.cosh_arcosh (realW_gt_one phase h q).le
  rw [real_angularEnergy, ← heq, Complex.ofReal_exp, Complex.ofReal_neg]
  exact Angular.root_of_decaying (Angular.exp_neg_rootEquation _)
    (by rw [Complex.norm_exp]; simpa only [Complex.neg_re, Complex.ofReal_re, Real.exp_lt_one_iff] using neg_neg_of_pos hg)

theorem published_oneBody (phase : Phase) {Kx Ky : ℝ} (h : realPhase phase Kx Ky)
    (q : ℝ) : Angular.oneBody (Angular.root (angularEnergy ((Kx:ℂ),(Ky:ℂ)) q)) =
      ((1/Real.sinh (gamma Kx Ky q) : ℝ) : ℂ) := by
  rw [published_root_is_angular phase h q, Complex.ofReal_exp, Complex.ofReal_neg,
    Angular.oneBody_eq_sinh]
  · push_cast
    rfl
  · rw [← Complex.ofReal_sinh]
    exact_mod_cast (Real.sinh_pos_iff.mpr (gamma_pos phase h q)).ne'

theorem published_pair (phase : Phase) {Kx Ky : ℝ} (h : realPhase phase Kx Ky)
    (q r : ℝ) : Angular.pair q r (Angular.root (angularEnergy ((Kx:ℂ),(Ky:ℂ)) q))
      (Angular.root (angularEnergy ((Kx:ℂ),(Ky:ℂ)) r)) =
      (((Real.sin ((q-r)/2))^2/(Real.sinh ((gamma Kx Ky q+gamma Kx Ky r)/2))^2 : ℝ) : ℂ) := by
  rw [published_root_is_angular phase h q, published_root_is_angular phase h r,
    Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_neg, Angular.pair_eq_sinh]
  · push_cast
    rfl
  · have hh : 0 < Real.sinh ((gamma Kx Ky q+gamma Kx Ky r)/2) :=
      Real.sinh_pos_iff.mpr (half_pos (add_pos (gamma_pos phase h q) (gamma_pos phase h r)))
    exact_mod_cast hh.ne'

end LinIsing.UISDC.External
