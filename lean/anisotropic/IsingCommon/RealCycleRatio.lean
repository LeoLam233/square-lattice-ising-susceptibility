import IsingCommon.RealCycleTrace
import IsingCommon.RealLongCylinder

/-! The cycle trace ratio is unchanged by a common row normalization. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR Matching
open scoped Matrix BigOperators
variable {m n : ℕ} [NeZero m] [NeZero n] {x y : ℝ}

def cycleEnergy (x y : ℝ) (σ : Fin m → Row (Fin n)) :=
  ∑ i, rowEnergy x y (σ i) (σ (finRotate m i))
def cyclePair (x y : ℝ) (j : Fin m) (k : Fin n) :=
  (∑ σ : Fin m → Row (Fin n),Real.exp (cycleEnergy x y σ) * value (σ 0) 0 * value (σ j) k) /
  (∑ σ : Fin m → Row (Fin n),Real.exp (cycleEnergy x y σ))

def tracePair (T : Op (Row (Fin n))) (m a : ℕ) (k : Fin n) :=
  (Z (0:Fin n) * T^a * Z k * T^(m-a)).trace / (T^m).trace

omit [NeZero m] [NeZero n] in
theorem cycleEnergy_eq (x y : ℝ) (σ : Fin m → Row (Fin n)) :
    cycleEnergy x y σ =
      x * ∑ i,betweenSum (σ i) (σ (finRotate m i)) + y * ∑ i, verticalSum (σ i) := by
  have h := Equiv.sum_comp (finRotate m) (fun i => verticalSum (σ i))
  simp only [cycleEnergy,rowEnergy,Finset.sum_add_distrib,←Finset.mul_sum,h]
  ring

omit [NeZero m] [NeZero n] in
theorem cycle_product (T : Op (Row (Fin n))) (c : ℝ)
    (h : ∀ σ ρ,T σ ρ = ((c*Real.exp (rowEnergy x y σ ρ) : ℝ):ℂ))
    (σ : Fin m → Row (Fin n)) :
    (∏ i, T (σ i) (σ (finRotate m i))) = (c:ℂ)^m * Real.exp (cycleEnergy x y σ) := by
  simp only [h,Complex.ofReal_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,cycleEnergy,Real.exp_sum,Complex.ofReal_prod]

theorem trace_pair_eq (T : Op (Row (Fin n))) {c : ℝ} (hc : c ≠ 0)
    (h : ∀ σ ρ,T σ ρ = ((c*Real.exp (rowEnergy x y σ ρ) : ℝ):ℂ)) (j : Fin m) (k : Fin n) :
    tracePair T m j.val k = (cyclePair x y j k:ℂ) := by
  have e : (T^m).trace = (c:ℂ)^m * ((∑ σ : Fin m → Row (Fin n), Real.exp (cycleEnergy x y σ):ℝ):ℂ) := by
    rw [←chain_const,cycle_trace]
    simp only [cycle_product T c h, Complex.ofReal_sum, Finset.mul_sum]
  have a : (Z 0 * T^j.val * Z k * T^(m-j.val)).trace =
      (c:ℂ)^m * ((∑ σ : Fin m → Row (Fin n),
        Real.exp (cycleEnergy x y σ) * value (σ 0) 0 * value (σ j) k:ℝ):ℂ) := by
    rw [Z,Z,cycle_marked,Complex.ofReal_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [cycle_product T c h,Complex.ofReal_mul,Complex.ofReal_mul,value_cast,value_cast]
    ring
  rw [tracePair,a,e,mul_div_mul_left _ _ (pow_ne_zero m (Complex.ofReal_ne_zero.mpr hc)),
    cyclePair,Complex.ofReal_div]

theorem Grid.cycle_pair (g : Grid n x y anti) (j : Fin m) (k : Fin n) :
    tracePair g.scaled m j.val k = (cyclePair x y j k:ℂ) := by
  let c := (lambda g.r)⁻¹ / normX x ^ n
  have h : 0 < c := div_pos (inv_pos.mpr (lambda_pos g.rpos)) (pow_pos (normX_pos g.hx) _)
  apply trace_pair_eq _ h.ne'
  intro σ ρ
  rw [scaled,mat,Matrix.smul_apply,smul_eq_mul,entry,realEntry,←Complex.ofReal_inv,
    ←Complex.ofReal_mul]
  congr 1
  unfold c
  ring

end
end LinIsing.UISDC.RealSpin.Spin
