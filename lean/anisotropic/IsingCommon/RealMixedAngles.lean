import IsingCommon.RealCurvePoints

/-! Exact phases of the cross-twist Clifford contractions. In particular
the D block is imaginary; the C block is real. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open Spin Matrix
open scoped Matrix

def s (θ : ℝ) := Real.sin (θ/2)
def c (θ : ℝ) := Real.cos (θ/2)
def plus (θ φ : ℝ) := s φ*c θ + c φ*s θ
def minus (θ φ : ℝ) := s φ*c θ - c φ*s θ
def rotate (u v : ℝ) : ℂ := (u:ℂ)-Complex.I*v

theorem E_conj_align (φ : ℝ) : star (phase φ) * star (E φ) = E φ := by
  rw [E_align,←mul_assoc,mul_comm (star _),phase_unit,one_mul]

theorem rotate_star (u v : ℝ) :
    star (rotate u v) = (u:ℂ)+Complex.I*v := by simp [rotate]

theorem minus_cross (θ φ : ℝ) :
    1 - star (phase φ) * phase θ =
      (E φ * star (E θ)) * (-(2*Complex.I) * (minus θ φ:ℂ)) := by
  let h := E φ * star (E θ)
  have e : star (phase φ) * phase θ = h^2 := by
    rw [show h = E φ * star (E θ) from rfl,mul_pow,←star_pow,E_sq,E_sq,star_star]
  have a : h * star h = 1 := by
    dsimp only [h]
    rw [star_mul,star_star,mul_comm (E θ) (star (E φ)),mul_mul_mul_comm,E_unit,mul_comm (star _),E_unit,one_mul]
  have b : star h - h = -(2*Complex.I) * (minus θ φ:ℂ) := by
    dsimp only [h]
    rw [star_mul,star_star,E_star,E_star,E,E,phase,phase]
    simp only [minus,s,c,Complex.ofReal_sub,Complex.ofReal_mul]
    ring
  rw [e,←b,←a,_root_.sq,mul_sub]

theorem plus_cross (θ φ : ℝ) :
    1 - phase φ * phase θ =
      (star (E φ) * star (E θ)) * (2*Complex.I * (plus θ φ:ℂ)) := by
  let h := star (E φ) * star (E θ)
  have e : phase φ * phase θ = h^2 := by
    rw [show h = star (E φ) * star (E θ) from rfl,mul_pow,←star_pow,←star_pow,E_sq,E_sq,
      star_star,star_star]
  have a : h * star h = 1 := by
    dsimp only [h]
    rw [star_mul,star_star,star_star,mul_comm (E θ) (E φ),mul_mul_mul_comm,mul_comm (star _),E_unit,
      mul_comm (star _),E_unit,one_mul]
  have b : star h - h = 2*Complex.I * (plus θ φ:ℂ) := by
    dsimp only [h]
    rw [star_mul,star_star,star_star,E_star,E_star,E,E,phase,phase]
    simp only [plus,s,c,Complex.ofReal_add,Complex.ofReal_mul]
    ring
  rw [e,←b,←a,_root_.sq,mul_sub]

theorem dblock (n : ℕ) (θ φ u v j k : ℝ) :
    mixedD n (phase θ) (E θ * rotate u v) (phase φ) (E φ * rotate j k) =
      -Complex.I * (((n:ℝ)⁻¹ * (u*j+v*k) / minus θ φ:ℝ):ℂ) := by
  have a : -star (phase φ)*phase θ*star (E φ * rotate j k)*(E θ * rotate u v) -
      E φ * rotate j k * star (E θ * rotate u v) =
      (E φ * star (E θ)) * (-2 * ((u*j+v*k:ℝ):ℂ)) := by
    rw [star_mul,star_mul]
    calc
      _ = -(star (phase φ)*star (E φ))*(phase θ*E θ)*star (rotate j k)*rotate u v -
          (E φ*star (E θ))*rotate j k*star (rotate u v) := by ring
      _ = _ := by
        rw [E_conj_align,←E_align,rotate_star,rotate_star,rotate,rotate]
        simp only [Complex.ofReal_add,Complex.ofReal_mul]
        linear_combination 2 * (E φ * star (E θ)) * (v:ℂ) * (k:ℂ) * Complex.I_sq
  have h := left_ne_zero_of_mul_eq_one (E_unit φ)
  have b := right_ne_zero_of_mul_eq_one (E_unit θ)
  rw [mixedD,a,minus_cross,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  field_simp
  rw [Complex.I_sq,mul_neg_one,neg_div,neg_neg]

theorem cblock (n : ℕ) (θ φ u v j k : ℝ) :
    mixedC n (phase θ) (E θ * rotate u v) (phase φ) (E φ * rotate j k) =
      (((n:ℝ)⁻¹ * (v*j+u*k) / plus θ φ:ℝ):ℂ) := by
  have a : -phase φ*phase θ*(E φ * rotate j k)*(E θ * rotate u v) +
      star (E φ * rotate j k) * star (E θ * rotate u v) =
      (star (E φ) * star (E θ)) * (2*Complex.I * ((v*j+u*k:ℝ):ℂ)) := by
    rw [star_mul,star_mul]
    calc
      _ = -(phase φ*E φ)*(phase θ*E θ)*rotate j k*rotate u v +
          (star (E φ)*star (E θ))*star (rotate j k)*star (rotate u v) := by ring
      _ = _ := by
        rw [←E_align,←E_align,rotate_star,rotate_star,rotate,rotate]
        simp only [Complex.ofReal_add,Complex.ofReal_mul]
        ring
  have h := right_ne_zero_of_mul_eq_one (E_unit φ)
  have b := right_ne_zero_of_mul_eq_one (E_unit θ)
  rw [mixedC,a,plus_cross,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  field_simp

end
end LinIsing.UISDC.RealSpin.Curve
