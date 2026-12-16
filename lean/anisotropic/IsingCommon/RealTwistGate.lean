import IsingCommon.RealRowShift

/-! The twist gate agrees with ordinary translation in the relevant
charge sector and repairs the Majorana seam in the complementary one. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR Matching
open scoped Matrix
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

def plate (F : Op Ω) (s : ℂ) := (1/2:ℂ) • ((1:Op Ω) + s • F)
def gate (F X : Op Ω) (s : ℂ) := plate F (-s) + plate F s * X

variable {F A B Y : Op Ω} {s : ℂ}

theorem plate_cross (h : F * A = -(A * F)) (s : ℂ) :
    plate F s * A = A * plate F (-s) := by
  simp only [plate,smul_mul_assoc,mul_smul_comm,mul_add,add_mul,one_mul,mul_one,h,smul_neg,
    neg_smul,mul_neg]

theorem plate_F (hf : F * F = 1) (hs : s*s = 1) : plate F s * F = s • plate F s := by
  rw [plate,smul_mul_assoc,add_mul,one_mul,smul_mul_assoc,hf,smul_comm s,smul_add s,
    smul_smul s s,hs,one_smul,add_comm]

theorem plate_comm (h : F * Y = Y * F) (s : ℂ) : plate F s * Y = Y * plate F s := by
  simp only [plate,smul_mul_assoc,mul_smul_comm,mul_add,add_mul,one_mul,mul_one,h]

theorem plate_same (h : F*A = s • A) (hs : s*s = 1) : plate F s * A = A := by
  rw [plate,smul_mul_assoc,add_mul,one_mul,smul_mul_assoc,h,smul_smul s,hs,one_smul,
    ←two_smul ℂ,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_smul]

theorem plate_opposite (h : F*A = (-s) • A) (hs : s*s = 1) : plate F s * A = 0 := by
  rw [plate,smul_mul_assoc,add_mul,one_mul,smul_mul_assoc,h,smul_smul s,mul_neg,hs,neg_one_smul,
    add_neg_cancel,smul_zero]

theorem gate_charge (h : F*A = (-s) • A) (hs : s*s = 1) (hc : F*Y = Y*F) : gate F Y s * A = A := by
  rw [gate,add_mul,plate_same h (by rw [neg_mul_neg,hs]),plate_comm hc,mul_assoc,
    plate_opposite h hs,mul_zero,add_zero]

theorem gate_inside (hy : Y*Y = 1) (h : F*A = -(A*F)) (ha : Y*A = A*Y) (s : ℂ) :
    gate F Y s * (Y * A) = A * gate F Y s := by
  rw [gate,add_mul,mul_add,mul_assoc (plate F s),←mul_assoc Y,hy,one_mul,
    ha,←mul_assoc,plate_cross h,neg_neg,plate_cross h,mul_assoc,add_comm]

theorem gate_wrap (hy : Y*Y = 1) (hf : F*F=1) (hc : F*Y=Y*F)
    (h : F*A = -(A*F)) (ha : Y*A = -(A*Y)) (hs : s*s=1) :
    gate F Y s * (Y * F * A) = s • (A * gate F Y s) := by
  have a : Y*F*A = A*Y*F := by
    rw [mul_assoc,h,mul_neg,←mul_assoc,ha,neg_mul,neg_neg]
  have b : Y*(Y*F*A) = -(A*F) := by rw [←mul_assoc,←mul_assoc,hy,one_mul,h]
  rw [gate,add_mul,mul_assoc (plate F s),b,a,←mul_assoc,←mul_assoc,plate_cross h,neg_neg,
    mul_neg,←mul_assoc,plate_cross h]
  rw [mul_assoc (A * plate F s),←hc,←mul_assoc,mul_assoc A,plate_F hf hs,
      mul_assoc A (plate F (-s)),plate_F hf (show (-s)*(-s) = 1 by rw [neg_mul_neg,hs])]
  simp only [mul_smul_comm,smul_mul_assoc,neg_smul,mul_neg,neg_neg,mul_add,smul_add,mul_assoc]
  rw [add_comm]

variable {n : ℕ} [NeZero n]

def twisted (n : ℕ) [NeZero n] (τ : Twist) :=
  gate allFlip (X (0 : Fin n)) τ.sign * shift (finRotate n)

theorem twisted_agrees (τ : Twist) {A : Op (Row (Fin n))}
    (h : allFlip*A = (-τ.sign) • A) :
    twisted n τ * A = shift (finRotate n) * A := by
  rw [twisted,mul_assoc]
  apply gate_charge (F:=allFlip) _ τ.sq (Xs_comm _ _)
  rw [←mul_assoc,←shift_parity,mul_assoc,h,mul_smul_comm]

theorem gate_string (τ : Twist) (i : Fin n) (u : Row (Fin n)) :
    gate allFlip (X (0:Fin n)) τ.sign *
      (X 0 * seam i * (Xs u * Z (finRotate n i))) =
      (along n τ).s i • (Xs u * Z (finRotate n i) * gate allFlip (X 0) τ.sign) := by
  have h : allFlip * (Xs u * Z (finRotate n i)) = -(Xs u * Z (finRotate n i) * allFlip) := by
    rw [←mul_assoc,allFlip,Xs_comm,mul_assoc,mul_assoc,Z_Xs_neg (by rfl),mul_neg,neg_neg]
  rcases rotate_cases i with ⟨a,b⟩|⟨a,b⟩
  · have ne : i.val+1 ≠ n := by have := (finRotate n i).isLt; omega
    have k := X_string 0 (finRotate n i) u
    simp only [b,ite_false] at k
    simp only [seam,b,ite_false,mul_one,along,ne,one_smul]
    exact gate_inside (Xs_inv _) h k _
  · have k := X_string 0 (finRotate n i) u
    simp only [b,ite_true] at k h ⊢
    simp only [seam,b,ite_true,along,a]
    exact gate_wrap (Xs_inv _) (Xs_inv _) (Xs_comm _ _) h k τ.sq

theorem twisted_p (τ : Twist) (i : Fin n) :
    twisted n τ * p i = (along n τ).s i • (p (finRotate n i) * twisted n τ) := by
  rw [twisted,mul_assoc,shift_p,←mul_assoc,p,gate_string,smul_mul_assoc,mul_assoc]

theorem twisted_q (τ : Twist) (i : Fin n) :
    twisted n τ * q i = (along n τ).s i • (q (finRotate n i) * twisted n τ) := by
  rw [twisted,mul_assoc,shift_q,←mul_assoc,q,gate_string,smul_mul_assoc,mul_assoc]

end
end LinIsing.UISDC.RealSpin.Spin
