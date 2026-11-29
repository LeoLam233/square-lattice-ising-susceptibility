import IsingCommon.UISDCLocalMovingPole

/-! Extract the sharp source remainder from the unaveraged pole equation.
The cubic and quartic displacement sums are retained separately. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Complex Set Filter
open scoped Topology BigOperators

theorem quadratic_error_absorption {L Q u n : ℝ} (hL : 0≤L) (hQ : 0≤Q) (hu : 0≤u)
    (hn : 0<n) (hb : u≤L*Q/n) :
    n*u^2+u*Q≤(L^2+L)*Q^2/n := by
  calc n*u^2+u*Q≤n*(L*Q/n)^2+(L*Q/n)*Q := by gcongr
       _=_ := by field_simp

theorem separate_phase_remainder {L Q X Y M c s u n e : ℝ} (hL : 0≤L) (hQ : 0≤Q)
    (hX : 0≤X) (hY : 0≤Y) (hM : 0≤M) (hc : 0<c) (hs : c≤s) (hu : 0≤u)
    (hn : 0<n) (he : 0≤e) (hloc : u≤L*Q/n)
    (herr : n*s*e ≤ M*(n*u^2+u*Q+(Real.pi/n)*X+Y)) :
    e ≤ (M*(L^2+L+Real.pi+1)/c)/n*(X/n+Y+Q^2/n) := by
  have h₁ := quadratic_error_absorption hL hQ hu hn hloc
  let k := L^2+L+Real.pi+1
  have hK₁ : L^2+L≤k := by dsimp [k];linarith [Real.pi_pos]
  have hK₂ : Real.pi≤k := by dsimp [k];linarith [sq_nonneg L]
  have hK₃ : 1≤k := by dsimp [k];linarith [sq_nonneg L,Real.pi_pos]
  have hB : n*u^2+u*Q+(Real.pi/n)*X+Y≤k*(X/n+Y+Q^2/n) := by
    have ha := mul_le_mul_of_nonneg_right hK₁ (div_nonneg (sq_nonneg Q) hn.le)
    have hb := mul_le_mul_of_nonneg_right hK₂ (div_nonneg hX hn.le)
    have hd := mul_le_mul_of_nonneg_right hK₃ hY
    calc n*u^2+u*Q+(Real.pi/n)*X+Y ≤ (L^2+L)*Q^2/n+(Real.pi/n)*X+Y := by gcongr
         _=(L^2+L)*(Q^2/n)+Real.pi*(X/n)+1*Y := by ring
         _≤k*(Q^2/n)+k*(X/n)+k*Y := add_le_add (add_le_add ha hb) hd
         _=_ := by ring
  have h := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hn.le) he).trans
    (herr.trans (mul_le_mul_of_nonneg_left hB hM))
  exact (le_div_iff₀ (mul_pos hn hc)).mpr (by simpa only [mul_comm e] using h) |>.trans_eq (by dsimp [k];field_simp)

theorem normalized_phase_residual {n : ℕ} (hn : 0<n) (a h u S : ℂ) :
    ‖-(n:ℂ)*a*u-((-a)*h/2)*S‖=(n:ℝ)*‖a‖*‖u-h*S/(2*(n:ℂ))‖ := by
  have hN : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hfac : -(n:ℂ)*a*u-((-a)*h/2)*S= -((n:ℂ)*a)*(u-h*S/(2*(n:ℂ))) := by field_simp;ring
  rw [hfac,norm_mul,norm_neg,norm_mul,Complex.norm_natCast]

end
end LinIsing.UISDC.Negative
