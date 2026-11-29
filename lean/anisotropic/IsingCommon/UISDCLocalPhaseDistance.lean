import IsingCommon.UISDCLocalPhaseLattice

/-! Exact minimum spacing from the integer angular lattice at every
nonresonant order, in the original phase coordinates. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex
open scoped Topology

theorem nonresonant_integer_distance {s : ℕ} {F : Family s} (hF : Admissible F)
    (n : ℕ) (hn : ¬F.denominator∣n) (k : ℤ) :
    2*Real.pi/(F.denominator:ℝ)≤|(n:ℝ)*phase F-(k:ℝ)*(2*Real.pi)| := by
  obtain ⟨hp,_,_,_,hcop,_⟩ := hF
  have hp' : 0<F.denominator := by omega
  have hN : 0<(F.denominator:ℝ) := by exact_mod_cast hp'
  let m : ℤ := (n:ℤ)*(F.numerator:ℤ)-k*(F.denominator:ℤ)
  have hm : m≠0 := by
    intro h
    apply hn
    apply hcop.symm.dvd_of_dvd_mul_right
    apply Int.natCast_dvd_natCast.mp
    refine ⟨k,?_⟩
    rw [Nat.cast_mul,mul_comm (F.denominator:ℤ)]
    exact sub_eq_zero.mp h
  have h₁ : 1≤|(m:ℝ)| := by exact_mod_cast (show (1:ℤ)≤|m| by have := abs_pos.mpr hm;omega)
  have hv : (n:ℝ)*phase F-(k:ℝ)*(2*Real.pi)=(2*Real.pi/(F.denominator:ℝ))*(m:ℝ) := by
    dsimp only [m,phase]
    push_cast
    field_simp
  rw [hv,abs_mul,abs_of_pos (div_pos (by positivity) hN)]
  exact le_mul_of_one_le_right (by positivity) h₁

theorem actual_nonresonant_phase_data {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ b>0,∀ n : ℕ,¬F.denominator∣n →
      (∀ k : ℤ,2*Real.pi/(F.denominator:ℝ)≤|(n:ℝ)*phase F-(k:ℝ)*(2*Real.pi)|) ∧
      b≤‖1-exp (latticePhase F n)‖ := by
  obtain ⟨b,hb,hh⟩ := nonresonant_phase_gap hF
  exact ⟨b,hb,fun n hn => ⟨nonresonant_integer_distance hF n hn,hh n hn⟩⟩

end
end LinIsing.UISDC.Negative
