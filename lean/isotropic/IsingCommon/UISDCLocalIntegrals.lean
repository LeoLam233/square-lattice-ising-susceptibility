import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The normalized complete angular coefficients at positive particle number.
The last coordinate is the actual constrained angle and the integration
measure is Lebesgue measure in the remaining coordinates. These definitions
cover (984–987), (1120–1133), (1233–1245), (1385–1405) and (2124–2153).
-/

namespace LinIsing.UISDC.Angular
noncomputable section
open MeasureTheory Set Complex
open scoped BigOperators

/-- Quadratic transfer equation after dividing by the nonzero spectral
direction; W is the dispersion, not the coupling. -/
def rootEquation (W u : ℂ) : Prop := u^2 - 2*W*u + 1 = 0

def root (W : ℂ) : ℂ := by
  classical
  exact if h : ∃ u, rootEquation W u ∧ ‖u‖ < 1 then h.choose
    else if h : ∃ u, rootEquation W u ∧ ‖u‖ ≤ 1 ∧ u.im ≤ 0 then h.choose
    else 0

theorem root_spec {W : ℂ} (h : ∃ u, rootEquation W u ∧ ‖u‖ < 1) :
    rootEquation W (root W) ∧ ‖root W‖ < 1 := by
  classical
  simpa only [root, dite_eq_left h] using h.choose_spec

theorem root_unique {W u v : ℂ} (hu : rootEquation W u) (hv : rootEquation W v)
    (hu' : ‖u‖ < 1) (hv' : ‖v‖ < 1) : u = v := by
  by_contra! h
  have hf : (u - v)*(u+v-2*W) = 0 := by
    unfold rootEquation at hu hv
    linear_combination hu - hv
  have hs : u+v-2*W = 0 := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr h)
  have huv : u*v = 1 := by
    unfold rootEquation at hu
    linear_combination -hu + u*hs
  have hnorm : ‖u*v‖ < 1 := by
    rw [norm_mul]
    calc
      _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left hv'.le (norm_nonneg _)
      _ < 1 := by simpa only [mul_one] using hu'
  simp [huv] at hnorm

theorem root_of_decaying {W u : ℂ} (hu : rootEquation W u) (hn : ‖u‖ < 1) :
    root W = u := by
  have h := root_spec (W := W) ⟨u, hu, hn⟩
  exact root_unique h.1 hu h.2 hn

theorem exp_neg_rootEquation (g : ℂ) :
    rootEquation (Complex.cosh g) (Complex.exp (-g)) := by
  unfold rootEquation Complex.cosh
  rw [Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]
  ring

def oneBody (u : ℂ) : ℂ := 2*u / (1-u^2)

def pair (q r : ℝ) (u v : ℂ) : ℂ :=
  4*u*v*(Real.sin ((q-r)/2) : ℂ)^2/(1-u*v)^2

theorem oneBody_eq_sinh (g : ℂ) (h : Complex.sinh g ≠ 0) :
    oneBody (Complex.exp (-g)) = 1/Complex.sinh g := by
  have hx : Complex.exp g ≠ 0 := Complex.exp_ne_zero _
  have he : Complex.exp g ^ 2 ≠ 1 := by
    intro heq
    apply h
    unfold Complex.sinh
    rw [Complex.exp_neg]
    field_simp
    linear_combination heq
  have hgap : 1-(Complex.exp g)⁻¹^2 ≠ 0 := by
    intro hgap
    apply he
    field_simp at hgap
    linear_combination hgap
  unfold oneBody
  rw [Complex.exp_neg]
  apply (div_eq_div_iff hgap h).2
  unfold Complex.sinh
  rw [Complex.exp_neg]
  field_simp

theorem pair_eq_sinh (q r : ℝ) (g h : ℂ)
    (hsh : Complex.sinh ((g+h)/2) ≠ 0) :
    pair q r (Complex.exp (-g)) (Complex.exp (-h)) =
      (Real.sin ((q-r)/2) : ℂ)^2 / Complex.sinh ((g+h)/2)^2 := by
  let u := Complex.exp (-((g+h)/2))
  have hu : Complex.exp (-g) * Complex.exp (-h) = u^2 := by
    rw [← Complex.exp_add, pow_two, ← Complex.exp_add]
    congr 1
    ring
  have ug : 1-u^2 ≠ 0 := by
    intro h0
    have hon := oneBody_eq_sinh ((g+h)/2) hsh
    change 2*u/(1-u^2) = _ at hon
    rw [h0, div_zero] at hon
    exact (one_div_ne_zero hsh) hon.symm
  have hon := oneBody_eq_sinh ((g+h)/2) hsh
  change 2*u/(1-u^2) = _ at hon
  unfold pair
  rw [show 4*Complex.exp (-g)*Complex.exp (-h) = 4*u^2 by
    calc
      _ = 4 * (Complex.exp (-g)*Complex.exp (-h)) := by ring
      _ = _ := by rw [hu], hu]
  calc
    _ = (Real.sin ((q-r)/2) : ℂ)^2 * (2*u/(1-u^2))^2 := by
      rw [div_pow]
      ring
    _ = _ := by rw [hon]; ring

def momentAngle (negative : Bool) : ℝ := if negative then Real.pi else 0

def kernelSign (negative : Bool) : ℂ := if negative then -1 else 1

def constrainedAngles {d : Nat} (total : ℝ) (x : Fin d → ℝ) : Fin (d+1) → ℝ :=
  Fin.lastCases (total - ∑ i, x i) x

theorem constrainedAngles_total {d : Nat} (s : ℝ) (x : Fin d → ℝ) :
    ∑ i, constrainedAngles s x i = s := by
  rw [Fin.sum_univ_castSucc]
  simp [constrainedAngles]

def coefficientIntegrand (d : Nat) (negative : Bool) (W : ℝ → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  let q := constrainedAngles (momentAngle negative) x
  let u := fun i => root (W (q i))
  let Z := ∏ i, u i
  ((1+kernelSign negative*Z)/(1-kernelSign negative*Z)) *
    (∏ i, oneBody (u i)) *
    (∏ i, ∏ j ∈ Finset.univ.filter (i < ·), pair (q i) (q j) (u i) (u j))

/-- `logB` is the chosen local logarithm from the corresponding
physical chart. The same value is used throughout the complete product. -/
def coefficient : Nat → Bool → ℂ → (ℝ → ℂ) → ℂ
  | 0, _, _, _ => 0
  | d+1, negative, logB, W =>
    Complex.exp (((d+1 : Nat) : ℂ)^2 * logB / 2) /
      (((d+1).factorial : ℂ) * (2*(Real.pi : ℂ))^d) *
      ∫ x in (Set.pi Set.univ (fun _ : Fin d => Set.Ioc (-Real.pi) Real.pi)),
        coefficientIntegrand d negative W x

def signedIsotropicCoefficient (n : Nat) (negative : Bool) (E : ℂ) : ℂ :=
  coefficient n negative 0 (fun q => E-(Real.cos q : ℂ))

def noncollinearCoefficient (n : Nat) (h B logB : ℂ) (negativeEndpoint : Bool) : ℂ :=
  coefficient n false logB (fun q =>
    h + B*(kernelSign negativeEndpoint - (Real.cos q : ℂ)))

/-- Negative edge coordinate t=(h−b)/B, so h=b+B(t)t. -/
def negativeCoefficient (n : Nat) (phi : ℝ) (B logB : ℂ → ℂ) (t : ℂ) : ℂ :=
  noncollinearCoefficient n ((Real.cos phi : ℂ)+B t*t) (B t) (logB t) true

def negativeComplete (phi : ℝ) (B logB : ℂ → ℂ) (t : ℂ) : ℂ :=
  ∑' m : Nat, negativeCoefficient (2*m+1) phi B logB t

end
end LinIsing.UISDC.Angular
