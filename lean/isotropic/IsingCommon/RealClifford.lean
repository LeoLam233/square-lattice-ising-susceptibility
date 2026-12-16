import IsingCommon.RealReversal

/-! Clifford linear combinations on a real spin row. The metric has
signature (N,N); the second family is antihermitian. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR
open scoped Matrix BigOperators
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def atom (i : ι) (f g : ℂ) := f • p i + g • q i
def lin (f g : ι → ℂ) := ∑ i,atom i (f i) (g i)

theorem lin_mem {U : Op (Row ι)} (h : Reversal U) (f g : ι → ℂ) : lin f g ∈ oddSpace U :=
  (oddSpace U).sum_mem fun i _ => (oddSpace U).add_mem ((oddSpace U).smul_mem _ (h.p_mem i))
    ((oddSpace U).smul_mem _ (h.q_mem i))

theorem lin_adj (f g : ι → ℂ) :
    (lin f g)ᴴ = lin (fun i => star (f i)) (fun i => -star (g i)) := by
  simp only [lin,atom,Matrix.conjTranspose_sum,Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul,p_adj,q_adj,smul_neg,neg_smul]

theorem pq_anticomm (i j : ι) : p i * q j + q j * p i = 0 :=
  add_eq_zero_iff_eq_neg.mpr (pq_skew i j)

theorem p_atom (i j : ι) (a b : ℂ) :
    p i * atom j a b + atom j a b * p i = if i=j then (2*a) • 1 else 0 := by
  rw [atom,mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    add_add_add_comm,←smul_add,←smul_add,pq_anticomm,smul_zero,add_zero]
  by_cases h : i=j
  · subst j
    rw [p_sq,smul_add]
    simp [two_mul,add_smul]
  · simp [h,p_skew h]

theorem q_atom (i j : ι) (a b : ℂ) :
    q i * atom j a b + atom j a b * q i = if i=j then -(2*b) • (1 : Op (Row ι)) else 0 := by
  rw [atom,mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    add_add_add_comm,←smul_add,←smul_add,add_comm (q i * p j),pq_anticomm,smul_zero,zero_add]
  by_cases h : i=j
  · subst j
    rw [q_sq,smul_add]
    simp [two_mul,add_smul]
  · simp [h,q_skew h]

theorem p_lin (i : ι) (f g : ι → ℂ) :
    p i * lin f g + lin f g * p i = (2*f i) • 1 := by
  simp only [lin,Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib,p_atom]
  simp

theorem q_lin (i : ι) (f g : ι → ℂ) :
    q i * lin f g + lin f g * q i = -(2*g i) • (1 : Op (Row ι)) := by
  simp only [lin,Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib,q_atom]
  simp

def pairing (f g a b : ι → ℂ) := 2 * ∑ i, (f i * a i - g i * b i)

theorem lin_lin (f g a b : ι → ℂ) :
    lin f g * lin a b + lin a b * lin f g = pairing f g a b • 1 := by
  unfold pairing
  let B := lin a b
  change (∑ i,atom i (f i) (g i))*B + B*(∑ i,atom i (f i) (g i)) = _
  rw [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  unfold B
  rw [atom,add_mul,mul_add,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    add_add_add_comm,←smul_add,←smul_add,p_lin,q_lin,smul_smul,smul_smul,←add_smul]
  congr 1
  ring

def insertSpin (i : ι) (M : Op (Row ι)) := p i * M * p i

theorem insertSpin_mul (i : ι) (A B : Op (Row ι)) :
    insertSpin i (A*B) = insertSpin i A * insertSpin i B := by
  unfold insertSpin
  simp only [mul_assoc, ← mul_assoc (p i) (p i), p_sq, one_mul]

theorem insertSpin_adj (i : ι) (A : Op (Row ι)) :
    (insertSpin i A)ᴴ = insertSpin i Aᴴ := by
  rw [insertSpin,insertSpin,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,p_adj,mul_assoc]

theorem insertSpin_eq (i : ι) (f g : ι → ℂ) :
    insertSpin i (lin f g) = (2*f i) • p i - lin f g := by
  have h := congrArg (fun a => a*p i) (p_lin i f g)
  simp only [add_mul,mul_assoc (lin _ _),p_sq,mul_one,smul_mul_assoc,one_mul] at h
  exact eq_sub_of_add_eq h

theorem insertSpin_mem {U : Op (Row ι)} (h : Reversal U) (i : ι) (f g : ι → ℂ) :
    insertSpin i (lin f g) ∈ oddSpace U := by
  rw [insertSpin_eq]
  exact (oddSpace U).sub_mem ((oddSpace U).smul_mem _ (h.p_mem _)) (lin_mem h _ _)

theorem insertSpin_lin (i : ι) (f g a b : ι → ℂ) :
    insertSpin i (lin a b) * lin f g + lin f g * insertSpin i (lin a b) =
      (4*a i*f i - pairing a b f g) • 1 := by
  rw [insertSpin_eq,sub_mul,mul_sub,sub_add_sub_comm,smul_mul_assoc,mul_smul_comm,
    ←smul_add,p_lin,lin_lin,smul_smul,←sub_smul]
  congr 1
  ring

end
end LinIsing.UISDC.RealSpin.Spin
