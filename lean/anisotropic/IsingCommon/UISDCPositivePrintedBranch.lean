import IsingCommon.UISDCManuscriptPhysicalPeriods

/-! UISDC 1695–1701. The positive-edge period's principal upper-half-plane
root is the rotated root on the right half-plane printed in the proposition. -/

namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Complex Negative Targets

theorem beta_square_root_rotation {B : ℂ} (hB : 0 < B.im) :
    0 < (-I*B).re ∧
      exp (log B/2) = exp ((Real.pi:ℂ)*I/4) * (-I*B)^(1/2:ℂ) := by
  have hr : 0 < (-I*B).re := by simpa [Complex.mul_re] using hB
  have hn : -I*B ≠ 0 := fun e => hr.ne' (by rw [e, zero_re])
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hr))
  have hlog : log (I*(-I*B)) = log I + log (-I*B) :=
    (Complex.log_mul_eq_add_log_iff I_ne_zero hn).mpr (by
      rw [arg_I]
      exact ⟨by linarith [Real.pi_pos, harg.1], by linarith [harg.2]⟩)
  have hI : I*(-I*B) = B := by rw [← mul_assoc]; simp
  rw [hI, log_I] at hlog
  refine ⟨hr, ?_⟩
  rw [hlog, cpow_def_of_ne_zero hn, ← exp_add]
  congr 1
  ring

theorem positive_ray_half_power {ε : ℝ} (hε : 0 < ε) :
    ((ε:ℂ)*I)^(1/2:ℂ) = exp ((Real.pi:ℂ)*I/4) * (Real.sqrt ε : ℂ) := by
  have hI : I^((1/2:ℝ):ℂ) = exp ((Real.pi:ℂ)*I/4) := by
    rw [cpow_def_of_ne_zero I_ne_zero, log_I]
    push_cast
    congr 1
    ring
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num, radial_cpow_factor hε, hI,
    ← Real.sqrt_eq_rpow, mul_comm]

theorem positive_even_leading_period_rotated {d : ℕ} (F : Collar.Family d)
    (hpos : F.negativeEndpoint = false) (η : Fin d → ℂ) {n : ℕ} (heven : Even n) (φ : ℝ)
    (hB : 0 < (F.chart (Real.cos φ) η).im) :
    let B := F.chart (Real.cos φ) η
    let a := alpha n
    let k := ⌊a⌋₊
    let ν := (k:ℝ)+1-a
    leadingPeriod F η n φ =
      ((2:ℝ)^(1-a) : ℝ) * I^(1-(n:ℤ)^2) * (-1:ℂ)^k *
        (exp ((Real.pi:ℂ)*I/4) * (-I*B)^(1/2:ℂ)) *
        (factorialProduct n:ℂ) * ((n:ℝ)^(a-3/2):ℝ) * (Real.Gamma ν:ℂ) /
          ((Real.pi^(((n:ℝ)-1)/2):ℝ) * ((Real.sin φ)^(2*a):ℝ) : ℂ) := by
  simp only [leadingPeriod, hpos, Bool.false_eq_true, ite_false,
    ite_eq_right (Nat.not_odd_iff_even.mpr heven), (beta_square_root_rotation hB).2]

end
end LinIsing.UISDC.Noncollinear
