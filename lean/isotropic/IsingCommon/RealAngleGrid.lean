import IsingCommon.RealModePhase
import IsingCommon.RealLongCylinder

/-! Every complete family of angles with the requested twist supplies a
physical Fourier frame. In particular both twists use the same signed
dispersion, but only the periodic one sees the zero-mode sign. -/
namespace LinIsing.UISDC.RealSpin.Curve
noncomputable section
open Spin Spin.Matching
variable {q : Phase} {x y : ℝ} {n : ℕ} [NeZero n] {θ : Fin n → ℝ}

theorem phase_one (φ : ℝ) : phase φ = 1 ↔ Real.cos φ = 1 := by
  constructor
  · intro e
    have a := congrArg Complex.re e
    simpa [phase,-Complex.ofReal_cos] using a
  · intro h
    have hs : Real.sin φ = 0 := by nlinarith [Real.sin_sq_add_cos_sq φ]
    rw [phase,h,hs,Complex.ofReal_one,Complex.ofReal_zero,mul_zero,sub_zero]

theorem reflect_alpha (h : realPhase q x y) {φ ψ : ℝ} (e : phase φ * phase ψ = 1) :
    alpha x y φ * alpha x y ψ = star (alpha x y φ) * star (alpha x y ψ) := by
  have a : phase ψ = star (phase φ) :=
    mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (phase_unit φ)) (e.trans (phase_unit φ).symm)
  have c : Real.cos ψ = Real.cos φ := by
    rw [phase_star] at a
    simpa [phase,-Complex.ofReal_cos] using congrArg Complex.re a
  have s : Real.sin ψ = -Real.sin φ := by
    rw [phase_star] at a
    have t := congrArg Complex.im a
    simp [phase,-Complex.ofReal_sin] at t
    linarith
  have hm : mass x y ψ = mass x y φ := by simp only [mass,H,c,trueH,External.gamma,External.realW]
  have hu : U x y ψ = U x y φ := by simp only [U,hm,H,c]
  have hv : V x y ψ = -V x y φ := by rw [V,V,hu,hm,s]; ring
  have ht : turn x y ψ = star (turn x y φ) := by
    rw [turn_star,turn,hu,hv,Complex.ofReal_neg,mul_neg,sub_neg_eq_add]
  have hk : (E φ*E ψ)^2 = 1 := by rw [mul_pow,E_sq,E_sq,mul_comm,←star_mul,e,star_one]
  have k : E φ*E ψ = star (E φ*E ψ) := by
    apply mul_left_cancel₀ (show E φ*E ψ ≠ 0 from
      mul_ne_zero (left_ne_zero_of_mul_eq_one (E_unit _)) (left_ne_zero_of_mul_eq_one (E_unit _)))
    rw [←_root_.sq,hk,star_mul,mul_comm (star (E ψ)),mul_mul_mul_comm,E_unit,E_unit,mul_one]
  have e' : alpha x y φ * alpha x y ψ = E φ * E ψ := by
    rw [alpha,alpha,mul_mul_mul_comm,ht,turn_unit h,mul_one]
  rw [mul_comm (star _),←star_mul,e']
  exact k

theorem alpha_nonreal (h : realPhase q x y) (φ : ℝ) (hn : phase φ ≠ 1) :
    alpha x y φ ≠ star (alpha x y φ) := by
  intro a
  have hm : 0 < mass x y φ := by
    simpa [mass,mt (phase_one φ).mpr hn] using trueH_pos h φ
  have e := (shell h φ).half
  have ha : alpha x y φ ^ 2 = 1 := by
    have k := alpha_unit h φ
    rw [←a] at k
    rw [_root_.sq]; exact k
  rw [ha,mul_one,phase_term,←Complex.ofReal_inv,←Complex.ofReal_sub,←Complex.ofReal_ofNat (n:=2),
    ←Complex.ofReal_div,radial_H h.1] at e
  have b := congrArg (phase φ * ·) e
  rw [←mul_assoc,phase_unit,one_mul,phase] at b
  have r := congrArg Complex.re b
  have t := congrArg Complex.im b
  simp only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.sub_re,Complex.sub_im,Complex.mul_im,Complex.add_im] at r t
  have s : Real.sin φ = 0 := by
    apply (mul_eq_zero.mp (show (B x+mass x y φ)*Real.sin φ=0 by linarith)).resolve_left
    exact (add_pos (B_pos h.1) hm).ne'
  have c : Real.cos φ = -1 := by
    have hs := Real.sin_sq_add_cos_sq φ
    rw [s] at hs
    exact (eq_or_eq_neg_of_sq_eq_sq _ _ (show Real.cos φ^2=1^2 by nlinarith)).resolve_left
      (mt (phase_one φ).mpr hn)
  rw [H,c] at r
  nlinarith [mul_pos (A_pos h.1) (D_pos h.2.1),mul_pos (B_pos h.1) (C_pos y)]

theorem ref_nonzero (h : realPhase q x y) (φ : ℝ) : refWeight (alpha x y φ) (E φ) ≠ 0 := by
  have e : refWeight (alpha x y φ) (E φ) = (U x y φ:ℂ) := by
    rw [refWeight,alpha,star_mul,←mul_assoc,mul_comm (star (E φ)),E_unit,one_mul,
      mul_comm (star (turn _ _ _)),←mul_assoc (E φ),E_unit,one_mul,turn_star,turn]
    ring
  rw [e]
  exact Complex.ofReal_ne_zero.mpr (U_pos h φ).ne'

theorem frame (h : realPhase q x y) (τ : Twist) (ht : ∀ i,phase (θ i) ^ n = τ.sign)
    (hi : Function.Injective (fun i => phase (θ i))) :
    Frame (fun i => phase (θ i)) (fun i => alpha x y (θ i)) := by
  refine ⟨NeZero.pos _,fun i => phase_unit _,fun i => alpha_unit h _,?_,?_,hi,fun i j => reflect_alpha h⟩
  · intro i j
    rw [mul_pow,ht,ht,τ.sq]
  · intro i j
    rw [mul_pow,←star_pow,ht,ht,τ.real,τ.sq]

def anti_grid (h : realPhase q x y) (he : Even n) (θ : Fin n → ℝ)
    (ht : ∀ i,phase (θ i) ^ n = -1) (hi : Function.Injective (fun i => phase (θ i))) :
    Grid n x y anti where
  hx := h.1
  even := he
  z i := phase (θ i)
  a i := alpha x y (θ i)
  r i := rad x y (θ i)
  rpos _ := rad_pos h.1 _ _
  frame := frame h anti ht hi
  twisted := ht
  dispersion _ := shell h _
  char := anti_character he (frame h anti ht hi) ht (fun i => alpha_nonreal h _ (by
    intro e
    have k := ht i
    rw [e,one_pow] at k
    norm_num at k))

def periodic_grid (h : realPhase q x y) (he : Even n) (θ : Fin n → ℝ)
    (ht : ∀ i,phase (θ i) ^ n = 1) (hi : Function.Injective (fun i => phase (θ i))) :
    Grid n x y periodic where
  hx := h.1
  even := he
  z i := phase (θ i)
  a i := alpha x y (θ i)
  r i := rad x y (θ i)
  rpos _ := rad_pos h.1 _ _
  frame := frame h periodic ht hi
  twisted := ht
  dispersion _ := shell h _
  char := periodic_character (b:=fun i => E (θ i)) he (frame h periodic ht hi) ht
    (fun _ => E_unit _) (fun _ => E_align _) (fun _ => ref_nonzero h _)

theorem anti_small (h : realPhase q x y) (he : Even n) (ht : ∀ i,phase (θ i) ^ n = -1)
    (hi : Function.Injective (fun i => phase (θ i))) (i : Fin n) :
    (anti_grid h he θ ht hi).r i < 1 := by
  have k : Real.cos (θ i) ≠ 1 := by
    intro e
    have b := ht i
    rw [(phase_one _).mpr e,one_pow] at b
    norm_num at b
  simpa [anti_grid,rad,k] using trueR_lt h (θ i)

end
end LinIsing.UISDC.RealSpin.Curve
