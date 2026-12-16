import IsingCommon.ExactConstants

/-! Exact positive-ray beta factor in the even case. -/
namespace LinIsing.ISO.Sharp
noncomputable section
open Filter Set MeasureTheory
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}

theorem even_integral (k : ℕ) :
    2*evenIntegral k=Real.Gamma ((k:ℝ)+1/2)*Real.sqrt π/k.factorial := by
  let a := (k:ℝ)+1/2
  let f (u : ℝ) := u^(a-1)/(1+u)^(k+1)
  have h1 : (∫ u in Ioi (0:ℝ),f u) = Real.Gamma ((k:ℝ)+1/2)*Real.sqrt π/k.factorial := by
    have b := UISDC.Beta.radial_integral_positive (α:=a) (by dsimp [a];positivity)
      zero_lt_one (k+1) (by dsimp [a];push_cast;linarith)
    have e : (fun u => UISDC.Beta.radialKernel a (k+1) 1 u) = (fun u => (f u:ℂ)) := by
      funext u
      simp [UISDC.Beta.radialKernel,f]
    have ie : (∫ u in Ioi (0:ℝ),(f u:ℂ)) = ((∫ u in Ioi (0:ℝ),f u:ℝ):ℂ) := integral_ofReal
    rw [Complex.ofReal_one,e,ie,Complex.one_cpow,mul_one] at b
    apply Complex.ofReal_injective
    rw [b,UISDC.Beta.betaConstant,show ((k+1:ℕ):ℝ)-a=1/2 by dsimp [a];push_cast;ring,
      Real.Gamma_one_half_eq,Nat.cast_add,Nat.cast_one,Real.Gamma_nat_eq_factorial]
  rw [←h1,← integral_comp_rpow_Ioi_of_pos (g:=f) (by norm_num : (0:ℝ)<2),evenIntegral,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hpow : r*(r^2)^(a-1)=r^(2*k) := by
    have hr' : 0<r := hr
    calc
      _ = r^(1+2*(a-1)) := by rw [Real.rpow_add hr',Real.rpow_one,Real.rpow_mul hr'.le,Real.rpow_two]
      _ = _ := by rw [show 1+2*(a-1)=((2*k:ℕ):ℝ) by dsimp [a];push_cast;ring,Real.rpow_natCast]
  norm_num [smul_eq_mul,f]
  rw [← hpow]
  ring

theorem T_pos (n : ℕ) : 0<T n := by
  unfold T
  split
  · norm_num
  · apply pos_of_mul_pos_right (a:=(2:ℝ)) _ (by norm_num)
    rw [even_integral]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (by positivity)) (by positivity)

theorem constant_pos (hn : 2≤n) : 0<constant n := by
  have hJ : 0<J n := by
    obtain _|m := n
    · omega
    exact J_positive (by omega)
  have ht := T_pos n
  have hn' : 0<n := by omega
  unfold constant
  positivity

theorem amplitude_pos (hx : 0<x) (hx' : x<2) (hn : 2≤n)
    (he : ∃ q,isCollision σ x n q) : 0<amplitude σ x n := by
  apply mul_pos (constant_pos hn)
  have r : n-1+1=n := by omega
  obtain ⟨q,hq⟩ := he
  apply Finset.sum_pos
  · intro q h
    have k := collisionCenters_mem.mp h
    rw [r] at k
    exact Real.rpow_pos_of_pos (base_pos hx hx' k) _
  · exact ⟨q,collisionCenters_mem.mpr (by rwa [r])⟩

end
end LinIsing.ISO.Sharp
