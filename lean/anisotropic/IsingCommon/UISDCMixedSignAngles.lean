import IsingCommon.UISDCComponents
import Mathlib.Algebra.Order.Round

/-! Nearest integral and half-integral multiples of π for the mixed-sign
spectral path. Both squared cosine inequalities hold on the full segment. -/
noncomputable section
namespace LinIsing.UISDC.WholeSpectrum
open Set Real

def nearestPeak (y : ℝ) : ℝ := (round (y/π):ℝ)*π
def nearestZero (v : ℝ) : ℝ := π/2+nearestPeak (v-π/2)
def interp (a b t : ℝ) : ℝ := t*(b-a)+a

@[simp] theorem interp_zero (a b : ℝ) : interp a b 0=a := by simp [interp]
@[simp] theorem interp_one (a b : ℝ) : interp a b 1=b := by simp [interp]

theorem peak_distance (y : ℝ) : |y-nearestPeak y|≤π/2 := by
  have he : y-nearestPeak y=(y/π-(round (y/π):ℝ))*π := by
    unfold nearestPeak
    field_simp
  rw [he,abs_mul,abs_of_pos pi_pos]
  nlinarith [mul_le_mul_of_nonneg_right (abs_sub_round (y/π)) pi_pos.le]

theorem peak_cos_sq (x y : ℝ) : cos (x+nearestPeak y)^2=cos x^2 := by
  have he := congrArg (fun a : ℝ=>a^2) (cos_add_int_mul_pi x (round (y/π)))
  simpa only [nearestPeak,mul_pow,←sq_abs ((-1:ℝ)^round (y/π)),abs_neg_one_zpow,
    one_pow,one_mul] using he

private theorem shrink_cos_sq {d t : ℝ} (hd : |d|≤π/2) (ht : t∈Icc (0:ℝ) 1) :
    cos d^2≤cos (t*d)^2 := by
  have hst : |t*d| ≤ |d| := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (t*d)) (hd.trans (by linarith [pi_pos])) hst
  have hc₀ := cos_nonneg_of_mem_Icc (x:=|d|) ⟨by linarith [abs_nonneg d,pi_pos],hd⟩
  have hh : ∀ u : ℝ,cos |u|=cos u := by
    intro u
    rcases le_total 0 u with hu|hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu,cos_neg]
  rw [hh,hh] at hc
  rw [hh] at hc₀
  exact pow_le_pow_left₀ hc₀ hc _

theorem peak_monotone (y : ℝ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    cos y^2≤cos (interp (nearestPeak y) y t)^2 := by
  have hy := peak_cos_sq (y-nearestPeak y) y
  rw [sub_add_cancel] at hy
  rw [hy,interp,peak_cos_sq]
  exact shrink_cos_sq (peak_distance y) ht

theorem zero_monotone (v : ℝ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    cos (interp (nearestZero v) v t)^2≤cos v^2 := by
  let u := v-π/2
  have hp := peak_monotone u ht
  have hi : interp (nearestZero v) v t=interp (nearestPeak u) u t+π/2 := by
    unfold nearestZero interp u
    ring
  have he : u+π/2=v := by dsimp [u];ring
  rw [hi,cos_add_pi_div_two,neg_sq,←he,cos_add_pi_div_two,neg_sq]
  nlinarith only [hp,sin_sq_add_cos_sq u,sin_sq_add_cos_sq (interp (nearestPeak u) u t)]

@[simp] theorem sin_peak (y : ℝ) : sin (nearestPeak y)=0 := sin_int_mul_pi _
@[simp] theorem abs_cos_peak (y : ℝ) : |cos (nearestPeak y)|=1 := abs_cos_int_mul_pi _
@[simp] theorem cos_zero (v : ℝ) : cos (nearestZero v)=0 := by
  simp [nearestZero,add_comm (π/2),cos_add_pi_div_two]
end LinIsing.UISDC.WholeSpectrum
