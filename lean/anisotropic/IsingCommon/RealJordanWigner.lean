import IsingCommon.RealPauli

/-! Real Jordan–Wigner strings and their periodic seam sign. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR
open scoped Matrix
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def before (i : ι) (j : ι) : Bool := decide (j < i)
def through (i : ι) (j : ι) : Bool := decide (j ≤ i)
def p (i : ι) := Xs (before i) * Z i
def q (i : ι) := Xs (through i) * Z i

theorem string_skew (i j : ι) (u v : Row ι) (h : v i ≠ u j) :
    Xs u * Z i * (Xs v * Z j) = -(Xs v * Z j * (Xs u * Z i)) := by
  rw [←mul_assoc,←mul_assoc (Xs v * Z j),mul_assoc (Xs u),mul_assoc (Xs v),Z_Xs,Z_Xs]
  cases a : v i <;> cases b : u j <;> simp [a,b] at h ⊢
  all_goals rw [←mul_assoc,←mul_assoc (Xs v),mul_assoc (Xs u * Xs v),mul_assoc (Xs v * Xs u),
    Xs_comm u v,Z_comm i j]

theorem p_skew {i j : ι} (h : i ≠ j) : p i * p j = -(p j * p i) := by
  apply string_skew
  rcases lt_or_gt_of_ne h with h|h
  · simp [before,h,h.not_gt]
  · simp [before,h,h.not_gt]

theorem q_skew {i j : ι} (h : i ≠ j) : q i * q j = -(q j * q i) := by
  apply string_skew
  rcases lt_or_gt_of_ne h with h|h
  · simp [through,h.le,h.not_ge]
  · simp [through,h.le,h.not_ge]

theorem pq_skew (i j : ι) : p i * q j = -(q j * p i) := by
  apply string_skew
  rcases le_or_gt i j with h|h
  · simp [through,before,h,h.not_gt]
  · simp [through,before,h,h.not_ge]

theorem p_sq (i : ι) : p i * p i = 1 := by
  have e : before i i = false := by simp [before]
  rw [p,←mul_assoc,mul_assoc (Xs _),Z_Xs_pos e,←mul_assoc,Xs_inv,one_mul,Z_inv]

theorem q_sq (i : ι) : q i * q i = -1 := by
  have e : through i i = true := by simp [through]
  rw [q,←mul_assoc,mul_assoc (Xs _),Z_Xs_neg e,mul_neg,neg_mul,←mul_assoc,Xs_inv,one_mul,Z_inv]

theorem p_transpose (i : ι) : (p i)ᵀ = p i := by
  rw [p,Matrix.transpose_mul,Xs_transpose,Z_transpose,Z_Xs_pos (by simp [before])]

theorem q_transpose (i : ι) : (q i)ᵀ = -q i := by
  rw [q,Matrix.transpose_mul,Xs_transpose,Z_transpose,Z_Xs_neg (by simp [through])]

theorem p_adj (i : ι) : (p i)ᴴ = p i := by
  rw [p,Matrix.conjTranspose_mul,Xs_adj,Z_adj,Z_Xs_pos (by simp [before])]

theorem q_adj (i : ι) : (q i)ᴴ = -q i := by
  rw [q,Matrix.conjTranspose_mul,Xs_adj,Z_adj,Z_Xs_neg (by simp [through])]

theorem allFlip_p (i : ι) : allFlip * p i = -(p i * allFlip) := by
  rw [p,←mul_assoc,allFlip,Xs_comm,mul_assoc,mul_assoc,Z_Xs_neg (by rfl),mul_neg,neg_neg]

theorem allFlip_q (i : ι) : allFlip * q i = -(q i * allFlip) := by
  rw [q,←mul_assoc,allFlip,Xs_comm,mul_assoc,mul_assoc,Z_Xs_neg (by rfl),mul_neg,neg_neg]

theorem q_p (i : ι) : q i * p i = X i := by
  have e : before i i = false := by simp [before]
  have t : flip (through i) (before i) = (fun j => decide (j=i)) := by
    funext j
    rcases lt_trichotomy j i with h|h|h
    · simp [flip,before,through,h,h.le,h.ne]
    · subst j
      simp [flip,before,through]
    · simp [flip,before,through,h.not_gt,h.not_ge,h.ne']
  rw [q,p,←mul_assoc,mul_assoc (Xs _),Z_Xs_pos e,←mul_assoc,mul_assoc (Xs _ * Xs _),
    Z_inv,mul_one,Xs_xor,t]
  rfl

theorem p_q_next {i j : ι} (h : ∀ k, k < j ↔ k ≤ i) (hji : i < j) :
    p j * q i = Z j * Z i := by
  have e : before j = through i := by funext k; simp [before,through,h k]
  have f : through i j = false := by simp [through,hji.not_ge]
  rw [p,q,e,←mul_assoc,mul_assoc (Xs _),Z_Xs_pos f,←mul_assoc,Xs_inv,one_mul]

theorem p_q_wrap {i j : ι} (hi : ∀ k, k ≤ i) (hj : ∀ k, j ≤ k) :
    p j * q i = -(allFlip * (Z j * Z i)) := by
  have e : before j = (fun _ => false) := by funext k; simp [before,(hj k).not_gt]
  have f : through i = (fun _ => true) := by funext k; simp [through,hi k]
  rw [p,q,e,f,Xs_empty,one_mul,←mul_assoc,Z_Xs_neg (by rfl),neg_mul,mul_assoc]
  rfl

end
end LinIsing.UISDC.RealSpin.Spin
