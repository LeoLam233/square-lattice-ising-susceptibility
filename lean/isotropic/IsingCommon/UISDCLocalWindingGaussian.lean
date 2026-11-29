import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

/-! The lifted Gaussian lattice sum at 3033–3036. Splitting the exponent
retains exactly half of the squared distance to the nearest winding. -/
namespace LinIsing.UISDC.Winding
noncomputable section
open MeasureTheory Filter Set
open scoped Topology

def centeredAngle (x : ℝ) : ℝ := x-2*Real.pi*(round (x/(2*Real.pi)):ℤ)
def windingDistance (x : ℝ) : ℝ := |centeredAngle x|

theorem centeredAngle_le (x : ℝ) : |centeredAngle x|≤Real.pi := by
  have hp := Real.pi_pos
  have hh := abs_sub_round (x/(2*Real.pi))
  rw [centeredAngle,show x-2*Real.pi*(round (x/(2*Real.pi)):ℤ) =
    (2*Real.pi)*(x/(2*Real.pi)-(round (x/(2*Real.pi)):ℤ)) by field_simp,
    abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
  nlinarith [mul_le_mul_of_nonneg_left hh (show 0≤2*Real.pi by positivity)]

private theorem centered_lower {s : ℝ} (hs : |s|≤Real.pi) (k : ℤ) :
    |s|≤|s+2*Real.pi*k| ∧ Real.pi*|(k:ℝ)|≤|s+2*Real.pi*k| := by
  by_cases hk : k=0
  · subst k; simp
  have h1 : 1≤|(k:ℝ)| := by exact_mod_cast (Int.one_le_abs hk)
  have hab : |2*Real.pi*(k:ℝ)| ≤ |s+2*Real.pi*k|+|s| := by
    have hh := abs_sub_le (s+2*Real.pi*k) 0 s
    simpa only [add_sub_cancel_left,sub_zero,zero_sub,abs_neg] using hh
  rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)] at hab
  have hpi := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  constructor <;> linarith

/-- `windingDistance` is literally the minimum over the image of the integer
winding lattice, achieved at the nearest-integer shift. -/
theorem windingDistance_isLeast (x : ℝ) : IsLeast (Set.range (fun k : ℤ => |x+2*Real.pi*k|))
    (windingDistance x) := by
  constructor
  · exact ⟨-round (x/(2*Real.pi)),by simp [windingDistance,centeredAngle,sub_eq_add_neg]⟩
  · rintro _ ⟨k,rfl⟩
    have h := (centered_lower (centeredAngle_le x) (k+round (x/(2*Real.pi)))).1
    have he : centeredAngle x+2*Real.pi*(k+round (x/(2*Real.pi)):ℤ) = x+2*Real.pi*k := by
      unfold centeredAngle
      push_cast
      ring
    rwa [he] at h

def latticeGaussian (a : ℝ) (k : ℤ) : ℝ := Real.exp (-a*(k:ℝ)^2)

/-- One Gaussian integral controls both infinite monotone tails. -/
theorem integer_gaussian_integral_comparison {a : ℝ} (ha : 0<a) :
    Summable (latticeGaussian a) ∧ (∑' k : ℤ, latticeGaussian a k) ≤ 1+Real.sqrt (Real.pi/a) := by
  let f := fun x : ℝ => Real.exp (-a*x^2)
  have anti : AntitoneOn f (Ici 0) := by
    intro x hx y hy hxy
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (by gcongr) (neg_nonpos.mpr ha.le)
  have hi : IntegrableOn f (Ioi 0) := (integrable_exp_neg_mul_sq ha).integrableOn
  have hpos : ∀ x∈Ioi (0:ℝ), 0≤f x := fun x _ => (Real.exp_pos _).le
  have hnat := anti.summable_of_integrableOn_Ioi_zero hi hpos
  have htail := anti.tsum_add_one_le_integral hi hpos
  change (∑' n : ℕ, f ((n+1:ℕ):ℝ)) ≤ ∫ x in Ioi (0:ℝ), Real.exp (-a*x^2) at htail
  rw [integral_gaussian_Ioi] at htail
  have hneg : (fun n : ℕ => latticeGaussian a (-(n:ℤ))) = (fun n : ℕ => f n) := by
    ext n
    simp [latticeGaussian,f]
  have hint : Summable (latticeGaussian a) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_,?_⟩
    · simpa only [latticeGaussian,f,Int.cast_natCast] using hnat
    · rw [hneg]; exact hnat
  refine ⟨hint,?_⟩
  have hs : Summable (fun n : ℕ => f ((n+1:ℕ):ℝ)) := (summable_nat_add_iff 1).mpr hnat
  have hboth : (fun n : ℕ => latticeGaussian a n + latticeGaussian a (-(n+1:ℤ))) =
      (fun n : ℕ => f n + f ((n+1:ℕ):ℝ)) := by
    funext n
    simp [latticeGaussian,f]
    left
    ring
  rw [←tsum_nat_add_neg_add_one hint,hboth, hnat.tsum_add hs]
  rw [hnat.tsum_eq_zero_add]
  have hzero : f 0=1 := by simp [f]
  rw [Nat.cast_zero, hzero]
  linarith

/-- Complete sum over all winding planes, with a signed shift anywhere on
the real line. No truncation in the winding index is needed. -/
theorem shifted_gaussian_sum (x : ℝ) {b : ℝ} (hb : 0<b) :
    Summable (fun k : ℤ => Real.exp (-b*(x+2*Real.pi*k)^2)) ∧
    (∑' k : ℤ, Real.exp (-b*(x+2*Real.pi*k)^2)) ≤
      (1+Real.sqrt (Real.pi/(b*Real.pi^2/2)))*Real.exp (-b*(windingDistance x)^2/2) := by
  let s := centeredAngle x
  let t := b*Real.pi^2/2
  let A := Real.exp (-b*s^2/2)
  obtain ⟨hsum,hcomp⟩ := integer_gaussian_integral_comparison (show 0<t by dsimp [t]; positivity)
  have hm (k : ℤ) : Real.exp (-b*(s+2*Real.pi*k)^2)≤A*latticeGaussian t k := by
    obtain ⟨h1,h2⟩ := centered_lower (centeredAngle_le x) k
    change |s|≤|s+2*Real.pi*k| at h1
    change Real.pi*|(k:ℝ)|≤|s+2*Real.pi*k| at h2
    have hq1 := (sq_le_sq₀ (abs_nonneg s) (abs_nonneg (s+2*Real.pi*k))).mpr h1
    have hq2 := (sq_le_sq₀ (mul_nonneg Real.pi_pos.le (abs_nonneg (k:ℝ))) (abs_nonneg _)).mpr h2
    simp only [sq_abs,mul_pow] at hq1 hq2
    unfold A latticeGaussian t
    rw [←Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hq1 hb.le, mul_le_mul_of_nonneg_left hq2 hb.le]
  have hcent := Summable.of_nonneg_of_le (fun k : ℤ => (Real.exp_pos _).le) hm (hsum.mul_left A)
  have he (k : ℤ) : Real.exp (-b*(x+2*Real.pi*k)^2)=
      Real.exp (-b*(s+2*Real.pi*(k+round (x/(2*Real.pi)):ℤ))^2) := by
    congr 3
    dsimp [s,centeredAngle]
    push_cast
    ring
  simp_rw [he]
  refine ⟨(Equiv.addRight (round (x/(2*Real.pi)))).summable_iff.mpr hcent, ?_⟩
  have heq : (∑' k : ℤ, Real.exp (-b*(s+2*Real.pi*(k+round (x/(2*Real.pi)):ℤ))^2)) =
      ∑' k : ℤ, Real.exp (-b*(s+2*Real.pi*k)^2) :=
    (Equiv.addRight (round (x/(2*Real.pi)))).tsum_eq (fun k : ℤ => Real.exp (-b*(s+2*Real.pi*k)^2))
  rw [heq]
  have hsumle := hcent.tsum_le_tsum hm (hsum.mul_left A)
  rw [tsum_mul_left] at hsumle
  have ha0 : 0≤A := (Real.exp_pos _).le
  have hh := hsumle.trans (mul_le_mul_of_nonneg_left hcomp ha0)
  simpa only [A,s,t,windingDistance,sq_abs,mul_comm] using hh

end
end LinIsing.UISDC.Winding
