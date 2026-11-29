import IsingCommon.UISDCLocalSimplePole
import IsingCommon.UISDCLocalPointwisePoleError

/-! The nonzero spacing of the actual finite root-of-unity phases in §9.
The denominator is the reduced phase denominator of the manuscript. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def latticePhase {s : ℕ} (F : Family s) (n : ℕ) := -((n:ℂ)*((phase F:ℂ)*I))

theorem lattice_phase_resonant {s : ℕ} {F : Family s} (hF : Admissible F) (n : ℕ) :
    exp (latticePhase F n)=1 ↔ F.denominator∣n := by
  have hdata := hF
  obtain ⟨hp,_,_,_,hcop,_⟩ := hdata
  have hpos : 0<F.denominator := by omega
  have hp0 : (F.denominator:ℝ)≠0 := by exact_mod_cast hpos.ne'
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
    have hi := congrArg Complex.im hk
    simp only [latticePhase,Complex.neg_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
      Complex.natCast_im,Complex.natCast_re,Complex.intCast_im,Complex.intCast_re,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,zero_add,add_zero,mul_one] at hi
    have hι : (n:ℝ)*(F.numerator:ℝ)= -(k:ℝ)*(F.denominator:ℝ) := by
      dsimp only [phase] at hi
      norm_num at hi
      field_simp [hp0] at hi
      linear_combination -hi
    have hk' : ((n:ℤ)*(F.numerator:ℤ))= -k*(F.denominator:ℤ) := by exact_mod_cast hι
    apply hcop.symm.dvd_of_dvd_mul_right
    apply Int.natCast_dvd_natCast.mp
    refine ⟨-k,?_⟩
    simpa only [Nat.cast_mul,mul_comm (F.denominator:ℤ)] using hk'
  · rintro ⟨k,rfl⟩
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨-((F.numerator:ℤ)*(k:ℤ)),?_⟩
    unfold latticePhase phase
    push_cast
    field_simp [show (F.denominator:ℂ)≠0 by exact_mod_cast hpos.ne']

theorem lattice_phase_mod {s : ℕ} {F : Family s} (hF : Admissible F) (n : ℕ) :
    exp (latticePhase F n)=exp (latticePhase F (n%F.denominator)) := by
  let q := n/F.denominator
  have hm := Nat.mod_add_div n F.denominator
  have he := (lattice_phase_resonant hF (F.denominator*q)).mpr (dvd_mul_right _ _)
  have hval : latticePhase F n=latticePhase F (n%F.denominator)+latticePhase F (F.denominator*q) := by
    have h : (n:ℂ)=(n%F.denominator:ℕ)+(F.denominator*q:ℕ) := by exact_mod_cast hm.symm
    dsimp only [latticePhase]
    linear_combination -((phase F:ℂ)*I)*h
  rw [hval,Complex.exp_add,he,mul_one]

theorem nonresonant_phase_gap {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ b>0,∀ n : ℕ,¬F.denominator∣n → b≤‖1-exp (latticePhase F n)‖ := by
  have hp := hF.1
  have hpos : 0<F.denominator := by omega
  let p := F.denominator
  let a := fun i : Fin p => if i.val=0 then (1:ℝ) else ‖1-exp (latticePhase F i.val)‖
  have ha (i : Fin p) : 0<a i := by
    dsimp only [a]
    split_ifs with h
    · exact zero_lt_one
    · apply norm_pos_iff.mpr
      intro he
      have hd := (lattice_phase_resonant hF i.val).mp (sub_eq_zero.mp he).symm
      exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h) i.isLt) hd
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0,hpos⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ a hne
  refine ⟨a i,ha i,?_⟩
  intro n hdiv
  let j : Fin p := ⟨n%p,Nat.mod_lt _ hpos⟩
  have hq : j.val≠0 := fun hh => hdiv (Nat.dvd_of_mod_eq_zero hh)
  rw [lattice_phase_mod hF n]
  simpa only [a,ite_eq_right hq,j,p] using hi j (Finset.mem_univ _)

end
end LinIsing.UISDC.Negative
