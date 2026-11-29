import IsingCommon.UISDCLocalManuscriptPeriods
import IsingCommon.UISDCLocalWindingGaussian
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Finite affine lifts of the literal constrained angular cube. The
selected last angle is the representative in (-pi,pi], and every selected
lift belongs to a particle-number-controlled finite integer set. -/
namespace BoundaryJets.Tails
noncomputable section
open Set MeasureTheory
open BoundaryJets.Appendix LinIsing.UISDC.Periods LinIsing.UISDC.Winding
open IsingBulk.AnisoF002.RegularTail IsingBulk.AnisoF002.Isotropic
open scoped BigOperators
set_option maxHeartbeats 1000000

def transferShortAngle (x : ℝ) : ℝ := toIocMod Real.two_pi_pos (-Real.pi) x

def transferLiftIndex {d : ℕ} (theta : ℝ) (x : Fin d → ℝ) : ℤ :=
  -toIocDiv Real.two_pi_pos (-Real.pi) (theta-∑ i,x i)

abbrev transferAffineAngles := LinIsing.UISDC.Periods.planeCoordinates

def transferConstrainedAngles (d : ℕ) (theta : ℝ) (x : Fin d → ℝ) : Fin (d+1) → ℝ :=
  Fin.snoc x (transferShortAngle (theta-∑ i,x i))

def transferLiftIndices (d : ℕ) : Finset ℤ := Finset.Icc (-(d+2 : ℤ)) (d+2)

theorem transferShortAngle_formula (x : ℝ) :
    transferShortAngle x=x-(toIocDiv Real.two_pi_pos (-Real.pi) x : ℤ)*(2*Real.pi) :=
  (self_sub_toIocDiv_mul Real.two_pi_pos (-Real.pi) x).symm

theorem transferShortAngle_mem (x : ℝ) : transferShortAngle x∈Ioc (-Real.pi) Real.pi := by
  simpa only [transferShortAngle,show -Real.pi+2*Real.pi=Real.pi by ring] using
    toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) x

theorem transferShortAngle_abs_le (x : ℝ) : |transferShortAngle x|≤Real.pi :=
  abs_le.mpr ⟨(transferShortAngle_mem x).1.le,(transferShortAngle_mem x).2⟩

theorem transferAffineAngles_sum (d : ℕ) (s : ℝ) (x : Fin d → ℝ) :
    ∑ i,transferAffineAngles d s x i=s := by
  exact LinIsing.UISDC.Periods.planeCoordinates_sum d s x

theorem transferConstrainedAngles_lift (d : ℕ) (theta : ℝ) (x : Fin d → ℝ) :
    transferConstrainedAngles d theta x =
      transferAffineAngles d (theta+2*Real.pi*(transferLiftIndex theta x : ℤ)) x := by
  unfold transferConstrainedAngles transferAffineAngles LinIsing.UISDC.Periods.planeCoordinates
  congr 1
  rw [transferShortAngle_formula]
  simp only [transferLiftIndex,Int.cast_neg]
  ring

theorem transferLiftIndex_mem {d : ℕ} {theta : ℝ} (htheta : |theta|≤Real.pi)
    (x : Fin d → ℝ) (hx : ∀ i,|x i|≤Real.pi) :
    transferLiftIndex theta x ∈ transferLiftIndices d := by
  have hb (i : Fin (d+1)) : |transferConstrainedAngles d theta x i|≤Real.pi := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [transferConstrainedAngles] using transferShortAngle_abs_le (theta-∑ i,x i)
    · simpa [transferConstrainedAngles] using hx j
  have hsum : |theta+2*Real.pi*(transferLiftIndex theta x : ℤ)|≤(d+1 : ℕ)*Real.pi := by
    rw [← transferAffineAngles_sum d (theta+2*Real.pi*(transferLiftIndex theta x : ℤ)) x,
      ← transferConstrainedAngles_lift]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun i _ => hb i)).trans_eq (by simp))
  have hmul : |2*Real.pi*(transferLiftIndex theta x : ℤ)|≤((d : ℝ)+2)*Real.pi := by
    have hh := abs_sub (theta+2*Real.pi*(transferLiftIndex theta x : ℤ)) theta
    have he : theta+2*Real.pi*(transferLiftIndex theta x : ℤ)-theta=
        2*Real.pi*(transferLiftIndex theta x : ℤ) := by ring
    rw [he] at hh
    push_cast at hsum
    nlinarith
  rw [abs_mul,abs_of_pos (mul_pos (by norm_num) Real.pi_pos)] at hmul
  have hk : |((transferLiftIndex theta x : ℤ) : ℝ)|≤((d : ℝ)+2) := by
    nlinarith [Real.pi_pos,abs_nonneg ((transferLiftIndex theta x : ℤ) : ℝ)]
  have hki : -(d+2 : ℤ)≤transferLiftIndex theta x ∧ transferLiftIndex theta x≤d+2 := by
    constructor
    · exact_mod_cast (abs_le.mp hk).1
    · exact_mod_cast (abs_le.mp hk).2
  exact Finset.mem_Icc.mpr hki

theorem transferLiftIndices_card (d : ℕ) : (transferLiftIndices d).card=2*d+5 := by
  simp [transferLiftIndices,Int.card_Icc]
  omega


/-- The exact product of squared sine pair factors retained in (3014). -/
def retainedSines {ell : ℕ} (q : Fin ell→ℝ) : ℝ :=
  ∏ ij∈indexPairs ell, (Real.sin ((q ij.1-q ij.2)/2))^2

private theorem vandermonde_nonnegative {ell : ℕ} (q : Fin ell→ℝ) :
    0≤vandermondeSquared q := Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem retainedSines_le {ell : ℕ} (q : Fin ell→ℝ) : retainedSines q≤vandermondeSquared q := by
  apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
  intro ij _
  have h : |Real.sin ((q ij.1-q ij.2)/2)| ≤ |(q ij.1-q ij.2)/2| := Real.abs_sin_le_abs
  rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)] at h
  exact (sq_le_sq.mpr (by linarith [abs_nonneg (q ij.1-q ij.2)]))

def shapeConstant (d ell : ℕ) (t : ℝ) : ℝ :=
  (Real.pi^((d:ℝ)/2)*(ell.factorial:ℝ)*partialMehtaProduct ell/Real.sqrt ((d+1:ℕ):ℝ)) *
      t^(-((d:ℝ)+(ell:ℝ)*((ell:ℝ)-1))/2)

private theorem shapeConstant_pos (d ell : ℕ) {t : ℝ} (ht : 0<t) : 0<shapeConstant d ell t := by
  have hprod : 0<partialMehtaProduct ell := by
    unfold partialMehtaProduct
    exact Finset.prod_pos fun i _ => div_pos (by exact_mod_cast i.val.factorial_pos) (by positivity)
  unfold shapeConstant
  positivity

def liftedDensity (d ell : ℕ) (hl : ell≤d+1) (t s : ℝ) (x : Fin d→ℝ) : ℝ :=
  Real.exp (-t*∑ i, (transferAffineAngles d s x i)^2) *
    retainedVandermonde (d+1) ell hl (transferAffineAngles d s x)

def torusDensity (d ell : ℕ) (hl : ell≤d+1) (t θ : ℝ) (x : Fin d→ℝ) : ℝ :=
  Real.exp (-t*∑ i, (transferConstrainedAngles d θ x i)^2) *
    retainedSines (fun i : Fin ell => transferConstrainedAngles d θ x (Fin.castLE hl i))

def fundamentalCube (d : ℕ) : Set (Fin d→ℝ) :=
  Set.pi univ (fun _ => Ioc (-Real.pi) Real.pi)

theorem liftedDensity_integral {d : ℕ} (hd : 0<d) (ell : ℕ) (hl : ell≤d+1) {t : ℝ}
    (ht : 0<t) (s : ℝ) : (∫ x, liftedDensity d ell hl t s x) =
    shapeConstant d ell t * Real.exp (-t*s^2/(d+1:ℕ)) :=
  manuscript_gaussian_period hd ell hl ht s

private theorem liftedDensity_nonneg (d ell : ℕ) (hl : ell≤d+1) (t s : ℝ) (x : Fin d→ℝ) :
    0≤liftedDensity d ell hl t s x :=
  mul_nonneg (Real.exp_pos _).le (vandermonde_nonnegative _)

private theorem liftedDensity_integrable {d : ℕ} (hd : 0<d) (ell : ℕ) (hl : ell≤d+1)
    {t : ℝ} (ht : 0<t) (s : ℝ) : Integrable (liftedDensity d ell hl t s) := by
  apply Integrable.of_integral_ne_zero
  rw [liftedDensity_integral hd ell hl ht s]
  exact (mul_pos (shapeConstant_pos d ell ht) (Real.exp_pos _)).ne'

private theorem torus_le_lifts (d ell : ℕ) (hl : ell≤d+1) (t : ℝ) {θ : ℝ}
    (hθ : |θ|≤Real.pi) {x : Fin d→ℝ} (hx : x∈fundamentalCube d) :
    torusDensity d ell hl t θ x ≤
      ∑ k∈transferLiftIndices d, liftedDensity d ell hl t (θ+2*Real.pi*k) x := by
  have hxi (i : Fin d) : |x i|≤Real.pi := abs_le.mpr ⟨(hx i (mem_univ i)).1.le,(hx i (mem_univ i)).2⟩
  calc
    _ ≤ liftedDensity d ell hl t (θ+2*Real.pi*(transferLiftIndex θ x:ℤ)) x := by
      unfold torusDensity liftedDensity retainedVandermonde
      rw [transferConstrainedAngles_lift]
      exact mul_le_mul_of_nonneg_left (retainedSines_le _) (Real.exp_pos _).le
    _ ≤ _ := Finset.single_le_sum (f:=fun k : ℤ => liftedDensity d ell hl t (θ+2*Real.pi*k) x)
      (fun k _ => liftedDensity_nonneg d ell hl t _ x) (transferLiftIndex_mem hθ x hxi)

/-- Actual sine-weighted torus integral, lifted to full H_s planes. Comparing
all integer translates with the ordinary Gaussian integral preserves the
nearest winding attenuation and the sharp square-root count in 3033–3036. -/
theorem torus_gaussian_all_lifts {d : ℕ} (hd : 0<d) (ell : ℕ) (hl : ell≤d+1) {t : ℝ}
    (ht : 0<t) {θ : ℝ} (hθ : |θ|≤Real.pi) :
    let b := t/((d+1:ℕ):ℝ)
    (∫ x in fundamentalCube d, torusDensity d ell hl t θ x) ≤
    shapeConstant d ell t * ((1+Real.sqrt (Real.pi/(b*Real.pi^2/2))) *
      Real.exp (-b*(windingDistance θ)^2/2)) := by
  let b := t/((d+1:ℕ):ℝ)
  let fk := fun k : ℤ => liftedDensity d ell hl t (θ+2*Real.pi*k)
  have hfi (k : ℤ) : Integrable (fk k) := liftedDensity_integrable hd ell hl ht _
  have hsum : Integrable (fun x => ∑ k∈transferLiftIndices d, fk k x) := integrable_finsetSum _ fun k _ => hfi k
  have hmeas : MeasurableSet (fundamentalCube d) := MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)
  have hb : 0<b := by dsimp [b]; positivity
  obtain ⟨hL,hg⟩ := shifted_gaussian_sum θ hb
  have hG := (shapeConstant_pos d ell ht).le
  have hparticle (k : ℤ) : (∫ x, fk k x) = shapeConstant d ell t * Real.exp (-b*(θ+2*Real.pi*k)^2) := by
    rw [show (∫ x, fk k x) = _ from liftedDensity_integral hd ell hl ht _]
    dsimp [b]
    ring_nf
  calc
    _ ≤ ∫ x in fundamentalCube d, ∑ k∈transferLiftIndices d, fk k x := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => sq_nonneg _)
      · exact hsum.integrableOn
      · filter_upwards [ae_restrict_mem hmeas] with x hx
        exact torus_le_lifts d ell hl t hθ hx
    _ ≤ ∫ x, ∑ k∈transferLiftIndices d, fk k x :=
      setIntegral_le_integral hsum (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun k _ =>
        liftedDensity_nonneg d ell hl t _ x)
    _ = shapeConstant d ell t * ∑ k∈transferLiftIndices d, Real.exp (-b*(θ+2*Real.pi*k)^2) := by
      rw [integral_finsetSum _ (fun k _ => hfi k), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => hparticle k
    _ ≤ shapeConstant d ell t * ∑' k : ℤ, Real.exp (-b*(θ+2*Real.pi*k)^2) :=
      mul_le_mul_of_nonneg_left (hL.sum_le_tsum _ (fun k _ => (Real.exp_pos _).le)) hG
    _ ≤ _ := mul_le_mul_of_nonneg_left hg hG

end
end BoundaryJets.Tails
