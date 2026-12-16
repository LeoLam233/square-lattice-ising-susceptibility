import IsingCommon.RealClifford
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Field.GeomSum

/-! Normalized finite Fourier modes, opposite-twist spin matrix elements,
and the canonical anticommutators on each twist. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR
open scoped Matrix BigOperators

def scale (n : ℕ) : ℂ := (2 * (Real.sqrt (n:ℝ):ℂ))⁻¹

theorem scale_sq {n : ℕ} (hn : 0 < n) : 4 * scale n ^ 2 = (n:ℂ)⁻¹ := by
  have e : ((Real.sqrt (n:ℝ)):ℂ)^2 = n := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
  rw [scale,inv_pow,mul_pow,e,_root_.mul_inv_rev,mul_left_comm]
  norm_num

theorem scale_star (n : ℕ) : star (scale n) = scale n := by
  simp [scale]

def waveFun (n : ℕ) (z a : ℂ) (i : Fin n) := scale n * a * z ^ i.val
def wave (n : ℕ) (z a b : ℂ) := lin (waveFun n z a) (waveFun n z b)
def ann (n : ℕ) (z a : ℂ) := wave n z a (-star a)

theorem wave_adj (n : ℕ) (z a b : ℂ) : (wave n z a b)ᴴ = wave n (star z) (star a) (-star b) := by
  simp only [wave,lin_adj,waveFun,star_mul,star_pow,scale_star]
  congr 1
  · funext i; unfold waveFun; ring
  · funext i; unfold waveFun; ring

theorem ann_adj (n : ℕ) (z a : ℂ) : (ann n z a)ᴴ = wave n (star z) (star a) a := by
  rw [ann,wave_adj,star_neg,star_star,neg_neg]

def geometric (n : ℕ) (z : ℂ) := ∑ i ∈ Finset.range n,z^i
def contraction (n : ℕ) (z a b w c d : ℂ) :=
  (n:ℂ)⁻¹ * (a*c - b*d) * geometric n (z*w) / 2

variable {n : ℕ}

theorem wave_pair (hn : 0 < n) (z a b w c d : ℂ) :
    pairing (waveFun n z a) (waveFun n z b) (waveFun n w c) (waveFun n w d) =
      contraction n z a b w c d := by
  unfold pairing contraction geometric
  rw [←Fin.sum_univ_eq_sum_range (fun i => (z*w)^i) n,←scale_sq hn,Finset.mul_sum,Finset.mul_sum,
    div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold waveFun
  rw [mul_pow]
  ring

theorem wave_wave (hn : 0 < n) (z a b w c d : ℂ) :
    wave n z a b * wave n w c d + wave n w c d * wave n z a b =
      contraction n z a b w c d • 1 := by
  rw [wave,wave,lin_lin,wave_pair hn]

theorem spin_wave (hn : 0 < n) (z a b w c d : ℂ) :
    insertSpin ⟨0,hn⟩ (wave n w c d) * wave n z a b +
      wave n z a b * insertSpin ⟨0,hn⟩ (wave n w c d) =
      ((n:ℂ)⁻¹*c*a - contraction n w c d z a b) • 1 := by
  rw [wave,wave,insertSpin_lin,wave_pair hn]
  congr 1
  simp only [waveFun,pow_zero,mul_one]
  rw [←scale_sq hn]
  ring

theorem geometric_one (n : ℕ) : geometric n 1 = n := by simp [geometric]

theorem geometric_zero {z : ℂ} (h : z ^ n = 1) (hz : z ≠ 1) : geometric n z = 0 := by
  rw [geometric,geom_sum_eq hz,h,sub_self,zero_div]

theorem geometric_odd {z : ℂ} (h : z ^ n = -1) : geometric n z = 2 / (1-z) := by
  have hz : z ≠ 1 := by intro e; rw [e,one_pow] at h; norm_num at h
  rw [geometric,geom_sum_eq hz,h,show (1:ℂ)-z = -(z-1) by ring,div_neg]
  ring

structure Frame (z a : Fin n → ℂ) : Prop where
  pos : 0 < n
  phase : ∀ i, z i * star (z i) = 1
  unit : ∀ i, a i * star (a i) = 1
  roots : ∀ i j, (z i * z j)^n = 1
  diff : ∀ i j, (z i * star (z j))^n = 1
  injective : Function.Injective z
  reflected : ∀ i j, z i * z j = 1 → a i * a j = star (a i) * star (a j)

namespace Frame
variable {z a : Fin n → ℂ} (f : Frame z a)
include f

theorem vanish (i j : Fin n) :
    ann n (z i) (a i) * ann n (z j) (a j) + ann n (z j) (a j) * ann n (z i) (a i) = 0 := by
  rw [ann,ann,wave_wave f.pos,contraction,neg_mul_neg]
  by_cases e : z i * z j = 1
  · rw [f.reflected _ _ e,sub_self,mul_zero,zero_mul,zero_div,zero_smul]
  · rw [geometric_zero (f.roots i j) e,mul_zero,zero_div,zero_smul]

theorem system : System (fun i => ann n (z i) (a i)) := by
  refine ⟨?_,?_,fun i j => add_eq_zero_iff_eq_neg.mp (f.vanish i j),?_⟩
  · intro i
    have h := f.vanish i i
    rw [← two_smul ℂ,smul_eq_zero] at h
    exact h.resolve_left (by norm_num)
  · intro i
    rw [ann_adj,ann,wave_wave f.pos,contraction,f.phase,geometric_one,neg_mul,
      mul_comm (star (a i)),f.unit]
    have hn : (n:ℂ) ≠ 0 := by exact_mod_cast f.pos.ne'
    have k : (n:ℂ)⁻¹ * (1 - -1) * (n:ℂ) / 2 = 1 := by field_simp; ring
    rw [k,one_smul]
  · intro i j hij
    apply add_eq_zero_iff_eq_neg.mp
    rw [ann_adj,ann,wave_wave f.pos,contraction]
    have e : z i * star (z j) ≠ 1 := by
      intro e
      have h : star (z j) ≠ 0 := right_ne_zero_of_mul_eq_one (f.phase j)
      exact hij (f.injective (mul_right_cancel₀ h (e.trans (f.phase j).symm)))
    rw [geometric_zero (f.diff i j) e,mul_zero,zero_div,zero_smul]

end Frame

end
end LinIsing.UISDC.RealSpin.Spin
