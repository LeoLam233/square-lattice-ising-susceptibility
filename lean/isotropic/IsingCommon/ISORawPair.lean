import IsingCommon.ISOAlgebra

/-! Recover the raw trigonometric/hyperbolic kernel in (1), 108–121, from
the same rational expression used by the actual angular integrals. -/
namespace LinIsing.ISO

noncomputable section

theorem anglePoint_sub (q r : ℂ) : anglePoint (q-r) = anglePoint q / anglePoint r := by
  unfold anglePoint
  rw [sub_mul, Complex.exp_sub]

theorem sine_half_difference (q r : ℂ) :
    4 * Complex.sin ((q-r)/2)^2 =
      -(anglePoint q - anglePoint r)^2 / (anglePoint q * anglePoint r) := by
  have h := Complex.cos_two_mul_eq_one_sub ((q-r)/2)
  rw [show (2 : ℂ)*((q-r)/2) = q-r by ring] at h
  calc
    _ = 2 - 2 * Complex.cos (q-r) := by linear_combination 2*h
    _ = _ := by
      rw [← anglePoint_trace, anglePoint_sub]
      have hq : anglePoint q ≠ 0 := Complex.exp_ne_zero _
      have hr : anglePoint r ≠ 0 := Complex.exp_ne_zero _
      field_simp
      ring

theorem sinh_half_sum (γ δ : ℂ) :
    4 * Complex.sinh ((γ+δ)/2)^2 =
      (1 - Complex.exp (-γ)*Complex.exp (-δ))^2 /
        (Complex.exp (-γ)*Complex.exp (-δ)) := by
  let a := (γ+δ)/2
  have hh := Complex.cosh_two_mul a
  have ht := Complex.cosh_sq_sub_sinh_sq a
  have htwo : 2*a = γ+δ := by dsimp [a]; ring
  rw [htwo] at hh
  have hneg : Complex.exp (-(γ+δ)) = Complex.exp (-γ)*Complex.exp (-δ) := by rw [neg_add, Complex.exp_add]
  have hpos : Complex.exp (γ+δ) = (Complex.exp (-γ)*Complex.exp (-δ))⁻¹ := by
    rw [← hneg, Complex.exp_neg, inv_inv]
  calc
    4 * Complex.sinh a ^ 2 = 2 * Complex.cosh (γ+δ) - 2 := by linear_combination -2*hh - 2*ht
    _ = _ := by
      unfold Complex.cosh
      rw [hpos, hneg]
      field_simp [Complex.exp_ne_zero]
      ring

theorem raw_pair_squared (q r γ δ : ℂ) (hU : 1-Complex.exp (-γ)*Complex.exp (-δ) ≠ 0) :
    (Complex.sin ((q-r)/2) / Complex.sinh ((γ+δ)/2))^2 =
      pairSquared (Complex.exp (-γ)) (Complex.exp (-δ)) (anglePoint q) (anglePoint r) := by
  calc
    _ = (4 * Complex.sin ((q-r)/2)^2) / (4 * Complex.sinh ((γ+δ)/2)^2) := by
      rw [div_pow, mul_div_mul_left _ _ (by norm_num : (4 : ℂ) ≠ 0)]
    _ = _ := by
      rw [sine_half_difference, sinh_half_sum]
      unfold pairSquared
      have hq : anglePoint q ≠ 0 := Complex.exp_ne_zero _
      have hr : anglePoint r ≠ 0 := Complex.exp_ne_zero _
      field_simp [Complex.exp_ne_zero, hU]

theorem oneBody_exp_neg (γ : ℂ) (hU : 1-(Complex.exp (-γ))^2 ≠ 0) :
    (Complex.sinh γ)⁻¹ = oneBody (Complex.exp (-γ)) := by
  have hpos : Complex.exp γ = (Complex.exp (-γ))⁻¹ := by rw [Complex.exp_neg, inv_inv]
  unfold Complex.sinh oneBody
  rw [hpos]
  have hu := Complex.exp_ne_zero (-γ)
  have hd : (Complex.exp (-γ))⁻¹ - Complex.exp (-γ) ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    have hz := congrArg (fun w : ℂ => w * Complex.exp (-γ)) he
    rw [inv_mul_cancel₀ hu, ← pow_two] at hz
    exact hU (sub_eq_zero.mpr hz)
  field_simp [hu, hU, hd]

end
end LinIsing.ISO
