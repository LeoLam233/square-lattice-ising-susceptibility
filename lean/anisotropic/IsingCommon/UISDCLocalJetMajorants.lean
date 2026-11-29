import IsingCommon.UISDCLocalModelIntegerPowers
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Scalar summable majorants for every fixed derivative order,
uniform across the inward distance and the allowed parameter compact. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter
open scoped Topology BigOperators

theorem summable_polynomial_gaussian {A κ : ℝ} (hA : 0<A) (hκ : 0<κ) (m : ℕ) :
    Summable (fun n : ℕ => (n:ℝ)^m*A^n*Real.exp (-κ*(n:ℝ)^2)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*((2:ℝ)^m*A)/κ)
  apply summable_of_ratio_norm_eventually_le (r:=(1/2:ℝ)) (by norm_num)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn hpos
  have h₁ : (1:ℝ)≤n := by exact_mod_cast hpos
  have hN' : (N:ℝ)≤n := by exact_mod_cast hn
  let E := Real.exp (κ*(2*(n:ℝ)+1))
  have hE : 0<E := Real.exp_pos _
  have hE' : (2:ℝ)^m*A/E≤1/2 := by
    have hn' := (div_lt_iff₀ hκ).mp (hN.trans_le hN')
    have he := Real.add_one_le_exp (κ*(2*(n:ℝ)+1))
    apply (div_le_iff₀ hE).mpr
    dsimp only [E]
    nlinarith only [hn',he,hκ,mul_nonneg hκ.le (Nat.cast_nonneg n)]
  have hpow : ((n:ℝ)+1)^m≤(2:ℝ)^m*(n:ℝ)^m := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) m
  have hexp : Real.exp (-κ*((n:ℝ)+1)^2)=Real.exp (-κ*(n:ℝ)^2)/E := by
    dsimp only [E]
    rw [←Real.exp_sub]
    congr 1
    ring
  simp only [Nat.cast_add,Nat.cast_one,Real.norm_eq_abs,pow_succ A,hexp]
  rw [abs_of_nonneg (show 0≤((n:ℝ)+1)^m*(A^n*A)*(Real.exp (-κ*(n:ℝ)^2)/E) by positivity),
    abs_of_nonneg (show 0≤(n:ℝ)^m*A^n*Real.exp (-κ*(n:ℝ)^2) by positivity)]
  calc _≤((2:ℝ)^m*(n:ℝ)^m)*(A^n*A)*(Real.exp (-κ*(n:ℝ)^2)/E) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
       _=((2:ℝ)^m*A/E)*((n:ℝ)^m*A^n*Real.exp (-κ*(n:ℝ)^2)) := by ring
       _≤_ := mul_le_mul_of_nonneg_right hE' (by positivity)

def particleJetMajorant (A B κ L : ℝ) (j n : ℕ) : ℝ :=
  (B*(n:ℝ)^2)^j*(L*(n:ℝ)*(A^n*Real.exp (-κ*(n:ℝ)^2)))

theorem summable_particle_majorant {A κ : ℝ} (hA : 0<A) (hκ : 0<κ) (B L : ℝ) (j : ℕ) :
    Summable (fun n : ℕ => particleJetMajorant A B κ L j n) := by
  have hs := (summable_polynomial_gaussian hA hκ (2*j+1)).mul_left (B^j*L)
  apply hs.congr
  intro n
  simp only [particleJetMajorant,pow_succ,pow_mul,mul_pow]
  ring

theorem summable_odd_jet_majorant {A κ : ℝ} (hA : 0<A) (hκ : 0<κ) (B L : ℝ) (j : ℕ) :
    Summable (fun m : ℕ => particleJetMajorant A B κ L j (2*m+1)) :=
  (summable_particle_majorant hA hκ B L j).comp_injective (fun _ _ h => by omega)

end
end LinIsing.UISDC.Negative
