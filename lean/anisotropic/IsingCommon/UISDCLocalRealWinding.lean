import IsingCommon.UISDCLocalSharpPole
import IsingCommon.UISDCLocalBetaScale

/-! Real winding shapes use the original independent hyperplane coordinates.
The complex quadratic model has real part equal to the positive comparison
denominator of the manuscript. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped Topology BigOperators

def complexify {d : ℕ} (v : constrainedPlane d) : complexPlane (d+1) :=
  ⟨fun i => (((v:Ambient d) i:ℝ):ℂ),by
    change (∑ i,(((v:Ambient d) i:ℝ):ℂ))=0
    rw [←Complex.ofReal_sum,constrained_sum,Complex.ofReal_zero]⟩

theorem complexify_neg {d : ℕ} (v : constrainedPlane d) : complexify (-v) = -complexify v := by
  ext i
  change ((-((v:Ambient d) i):ℝ):ℂ)= -(((v:Ambient d) i:ℝ):ℂ)
  push_cast
  rfl

theorem complexify_square {d : ℕ} (v : constrainedPlane d) :
    (∑ i,((complexify v:Fin (d+1)→ℂ) i)^2)=((‖v‖^2:ℝ):ℂ) ∧
    displacementSquare (d+1) (complexify v)=‖v‖^2 := by
  constructor
  · rw [constrained_norm_sq,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (((v:Ambient d) i:ℂ))^2=((((v:Ambient d) i)^2:ℝ):ℂ)
    push_cast
    rfl
  · rw [constrained_norm_sq]
    unfold displacementSquare
    apply Finset.sum_congr rfl
    intro i _
    change ‖((v:Ambient d) i:ℂ)‖^2=_
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

def positiveDen {s d : ℕ} (F : Family s) (η : Fin s→ℂ) (v : constrainedPlane d) : ℝ :=
  tau (d+1)+(modelH F η (d+1)).re*‖v‖^2/(2*((d+1:ℕ):ℝ))

theorem physical_model_real_part {s d : ℕ} (F : Family s) (η : Fin s→ℂ) (v : constrainedPlane d) :
    (saddlePosition F η (complexify v:Fin (d+1)→ℂ)).re=positiveDen F η v := by
  rw [saddlePosition,(complexify_square v).1]
  rw [show (2:ℂ)*((d+1:ℕ):ℂ)=((2*((d+1:ℕ):ℝ):ℝ):ℂ) by push_cast;rfl]
  rw [Complex.add_re,Complex.ofReal_re,Complex.div_ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rfl

theorem shape_remainder_reduction {n : ℕ} (hn : 0<n) (v : Fin n→ℂ) {σ : ℝ}
    (hQ : displacementSquare n v<σ) (hσ : σ≤1) :
    shapeRemainder v≤displacementSquare n v*((n:ℝ)⁻¹+2*σ) := by
  let Q := displacementSquare n v
  have hzero := displacementSquare_nonneg n v
  have h (i : Fin n) : ‖v i‖^2≤Q := Finset.single_le_sum (fun j (_:j∈Finset.univ) => sq_nonneg ‖v j‖) (Finset.mem_univ i)
  have hN : 1≤(n:ℝ) := by exact_mod_cast hn
  have h₃ : (∑ i,‖v i‖^3)≤Q := by
    apply Finset.sum_le_sum
    intro i _
    have hi := (h i).trans ((show Q<σ from hQ).le.trans hσ)
    have hsmall : ‖v i‖≤1 := by nlinarith only [hi,norm_nonneg (v i)]
    simpa only [pow_succ,one_mul,mul_one] using (mul_le_mul_of_nonneg_left hsmall (sq_nonneg ‖v i‖))
  have h₄ : (∑ i,‖v i‖^4)≤σ*Q := by
    change (∑ i,‖v i‖^4)≤σ*∑ i,‖v i‖^2
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [show 4=2+2 from rfl,pow_add] using mul_le_mul_of_nonneg_right ((h i).trans hQ.le) (sq_nonneg ‖v i‖)
  have h₂ := (div_le_self (sq_nonneg Q) hN).trans (show Q^2≤σ*Q by rw [sq]; exact mul_le_mul_of_nonneg_right hQ.le hzero)
  have hq := div_le_div_of_nonneg_right h₃ (Nat.cast_nonneg n)
  change (∑ i,‖v i‖^3)/(n:ℝ)+(∑ i,‖v i‖^4)+Q^2/(n:ℝ)≤Q*((n:ℝ)⁻¹+2*σ)
  calc _≤Q/(n:ℝ)+σ*Q+σ*Q := add_le_add (add_le_add hq h₄) h₂
       _=_ := by ring

end
end LinIsing.UISDC.Negative
