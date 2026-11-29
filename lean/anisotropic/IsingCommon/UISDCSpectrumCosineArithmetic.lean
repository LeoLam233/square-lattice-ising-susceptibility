import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import IsingCommon.UISDCProfileContacts
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic
import Mathlib.RingTheory.Coprime.Lemmas

/-! Exact simultaneous imaginary-axis zeros.  The rational classification
retains a prescribed reduced numerator/denominator and the full integer
progression, including negative imaginary heights. -/
namespace LinIsing.UISDC.SliceSpectrum
noncomputable section

theorem cosine_zero_odd_multiple (y : ℝ) :
    Real.cos y=0 ↔ ∃ a : ℤ, Odd a ∧ y=(a : ℝ)*Real.pi/2 := by
  constructor
  · intro hy
    obtain ⟨k,hk⟩ := Real.cos_eq_zero_iff.mp hy
    refine ⟨2*k+1,⟨k,rfl⟩,?_⟩
    push_cast
    linarith
  · rintro ⟨a,⟨k,rfl⟩,hy⟩
    apply Real.cos_eq_zero_iff.mpr
    refine ⟨k,?_⟩
    push_cast at hy
    linarith

theorem simultaneous_cosine_odd_ratio {lam y : ℝ}
    (hy : Real.cos y=0) (hly : Real.cos (lam*y)=0) :
    ∃ a b : ℤ, Odd a ∧ Odd b ∧ a ≠ 0 ∧
      y=(a : ℝ)*Real.pi/2 ∧ lam=(b : ℝ)/(a : ℝ) := by
  obtain ⟨a,ha,hay⟩ := (cosine_zero_odd_multiple y).mp hy
  obtain ⟨b,hb,hby⟩ := (cosine_zero_odd_multiple (lam*y)).mp hly
  have ha0 : a ≠ 0 := by
    obtain ⟨k,hk⟩ := ha
    omega
  have ha0R : (a : ℝ) ≠ 0 := by exact_mod_cast ha0
  refine ⟨a,b,ha,hb,ha0,hay,?_⟩
  apply (eq_div_iff ha0R).mpr
  apply (mul_right_cancel₀ Real.pi_ne_zero)
  rw [hay] at hby
  nlinarith [hby]

theorem irrational_no_simultaneous_cosine {lam : ℝ} (hlam : Irrational lam)
    (y : ℝ) : ¬(Real.cos y=0 ∧ Real.cos (lam*y)=0) := by
  rintro ⟨hy,hly⟩
  obtain ⟨a,b,_,_,ha,_,hl⟩ := simultaneous_cosine_odd_ratio hy hly
  apply hlam.ne_rat ((b : ℚ)/(a : ℚ))
  simpa only [Rat.cast_div,Rat.cast_intCast] using hl

/-- For any prescribed reduced positive ratio, simultaneous zeros occur
iff both numerator and denominator are odd; their entire locus is the
printed (2j+1)*pi*s/2 progression. -/
theorem simultaneous_cosine_reduced_ratio (r s : ℕ) (hs : 0 < s)
    (hcop : Nat.Coprime r s) (y : ℝ) :
    (Real.cos y=0 ∧ Real.cos ((r : ℝ)/(s : ℝ)*y)=0) ↔
      Odd r ∧ Odd s ∧ ∃ j : ℤ, y=(2*(j : ℝ)+1)*Real.pi*(s : ℝ)/2 := by
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hcopZ : IsCoprime (r : ℤ) (s : ℤ) := hcop.isCoprime
  constructor
  · rintro ⟨hy,hry⟩
    obtain ⟨a,ha,hay⟩ := (cosine_zero_odd_multiple y).mp hy
    obtain ⟨b,hb,hby⟩ := (cosine_zero_odd_multiple ((r : ℝ)/(s : ℝ)*y)).mp hry
    have habR : (r : ℝ)*(a : ℝ)=(s : ℝ)*(b : ℝ) := by
      apply (mul_right_cancel₀ Real.pi_ne_zero)
      rw [hay] at hby
      have hscaled := congrArg (fun v : ℝ => v*(2*(s : ℝ))) hby
      field_simp at hscaled
      rw [hscaled]
    have hab : (r : ℤ)*a=(s : ℤ)*b := by exact_mod_cast habR
    have hsa : (s : ℤ) ∣ a :=
      hcopZ.symm.dvd_of_dvd_mul_left ⟨b,hab⟩
    have hrb : (r : ℤ) ∣ b :=
      hcopZ.dvd_of_dvd_mul_left ⟨a,hab.symm⟩
    obtain ⟨j,hj⟩ := hsa
    obtain ⟨k,hk⟩ := hrb
    have hsj : Odd (s : ℤ) ∧ Odd j := Int.odd_mul.mp (hj ▸ ha)
    have hrk : Odd (r : ℤ) ∧ Odd k := Int.odd_mul.mp (hk ▸ hb)
    refine ⟨by exact_mod_cast hrk.1,by exact_mod_cast hsj.1,?_⟩
    obtain ⟨m,hm⟩ := hsj.2
    refine ⟨m,?_⟩
    rw [hay,hj,hm]
    push_cast
    ring
  · rintro ⟨hr,hsodd,j,hy⟩
    have hj : Odd (2*j+1 : ℤ) := ⟨j,rfl⟩
    have hsZ : Odd (s : ℤ) := by exact_mod_cast hsodd
    have hrZ : Odd (r : ℤ) := by exact_mod_cast hr
    constructor
    · apply (cosine_zero_odd_multiple y).mpr
      refine ⟨(s : ℤ)*(2*j+1),hsZ.mul hj,?_⟩
      rw [hy]
      push_cast
      ring
    · apply (cosine_zero_odd_multiple _).mpr
      refine ⟨(r : ℤ)*(2*j+1),hrZ.mul hj,?_⟩
      rw [hy]
      push_cast
      field_simp

/-- The full assertion for every positive real ratio: rationality, reduced
odd numerator and denominator, and every simultaneous imaginary height. -/
theorem simultaneous_cosine_classification {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    (Real.cos y=0 ∧ Real.cos (lam*y)=0) ↔
      ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ Nat.Coprime r s ∧ Odd r ∧ Odd s ∧
        lam=(r : ℝ)/(s : ℝ) ∧
          ∃ j : ℤ, y=(2*(j : ℝ)+1)*Real.pi*(s : ℝ)/2 := by
  constructor
  · rintro ⟨hy,hly⟩
    obtain ⟨a,b,_,_,_,_,hl⟩ := simultaneous_cosine_odd_ratio hy hly
    let q : ℚ := (b : ℚ)/(a : ℚ)
    have hq : (q : ℝ)=lam := by
      simpa only [q,Rat.cast_div,Rat.cast_intCast] using hl.symm
    have hqpos : 0 < q := by exact_mod_cast (hq.symm ▸ hlam)
    have hnpos : 0 < q.num := Rat.num_pos.mpr hqpos
    have hn : (q.num.natAbs : ℤ)=q.num := Int.natAbs_of_nonneg hnpos.le
    have hnR : (q.num.natAbs : ℝ)=(q.num : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n : ℝ)) hn
    have hlq : lam=(q.num.natAbs : ℝ)/(q.den : ℝ) := by
      rw [← hq,Rat.cast_def,hnR]
    have hh := (simultaneous_cosine_reduced_ratio q.num.natAbs q.den
      q.pos q.reduced y).mp ⟨hy,by simpa only [← hlq] using hly⟩
    refine ⟨q.num.natAbs,q.den,?_,q.pos,q.reduced,hh.1,hh.2.1,hlq,hh.2.2⟩
    exact Int.natAbs_pos.mpr hnpos.ne'
  · rintro ⟨r,s,_,hs,hcop,hr,hsodd,hl,hj⟩
    rw [hl]
    exact (simultaneous_cosine_reduced_ratio r s hs hcop y).mpr ⟨hr,hsodd,hj⟩

end
end LinIsing.UISDC.SliceSpectrum
