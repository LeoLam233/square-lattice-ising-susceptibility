import IsingCommon.RealBoost
import IsingCommon.RealReversal

/-! The two Ising interactions are perfect matchings of a real Clifford
basis. The sign at the periodic seam is part of the matching. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR
open scoped Matrix
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

structure Matching (ι : Type*) where
  e : ι ≃ ι
  s : ι → ℂ
  sq : ∀ i, s i * s i = 1
  real : ∀ i, star (s i) = s i

namespace Matching
variable (m : Matching ι)
def op (i : ι) := m.s i • (p (m.e i) * q i)
def step (l : List ι) (u v : ℂ) := sweep l u v m.op

theorem actP (i : ι) : m.op i * p (m.e i) = -(m.s i • q i) := by
  have e : q i * p (m.e i) = -(p (m.e i) * q i) := by rw [pq_skew,neg_neg]
  rw [op,smul_mul_assoc,mul_assoc,e,mul_neg,←mul_assoc,p_sq,one_mul,smul_neg]

theorem actQ (i : ι) : m.op i * q i = -(m.s i • p (m.e i)) := by
  rw [op,smul_mul_assoc,mul_assoc,q_sq,mul_neg,mul_one,smul_neg]

theorem skewP (i : ι) : p (m.e i) * m.op i = -(m.op i * p (m.e i)) := by
  rw [actP,op,mul_smul_comm,←mul_assoc,p_sq,one_mul,neg_neg]

theorem skewQ (i : ι) : q i * m.op i = -(m.op i * q i) := by
  have e : q i * p (m.e i) = -(p (m.e i) * q i) := by rw [pq_skew,neg_neg]
  rw [op,mul_smul_comm,smul_mul_assoc,←mul_assoc,e,neg_mul,smul_neg]

theorem commP {i j : ι} (h : i ≠ j) : p (m.e i) * m.op j = m.op j * p (m.e i) := by
  rw [op,mul_smul_comm,smul_mul_assoc,←mul_assoc,p_skew (m.e.injective.ne h),
    neg_mul,mul_assoc,pq_skew,mul_neg,neg_neg,mul_assoc]

theorem commQ {i j : ι} (h : i ≠ j) : q i * m.op j = m.op j * q i := by
  have e : q i * p (m.e j) = -(p (m.e j) * q i) := by rw [pq_skew,neg_neg]
  rw [op,mul_smul_comm,smul_mul_assoc,←mul_assoc,e,
    neg_mul,mul_assoc,q_skew h,mul_neg,neg_neg,mul_assoc]

theorem square (i : ι) : m.op i * m.op i = 1 := by
  conv => lhs; rhs; rw [op]
  rw [mul_smul_comm,←mul_assoc,actP,neg_mul,smul_mul_assoc,q_sq,smul_neg,smul_smul,m.sq,one_smul,neg_neg]

theorem adj (i : ι) : (m.op i)ᴴ = m.op i := by
  rw [op,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,q_adj,p_adj,m.real,neg_mul,pq_skew]

theorem commute (i j : ι) : m.op i * m.op j = m.op j * m.op i := by
  by_cases h : i = j
  · subst j
    rfl
  · conv => lhs; lhs; rw [op]
    rw [smul_mul_assoc,mul_assoc,commQ m h,←mul_assoc,commP m h,mul_assoc,←mul_smul_comm]
    rfl

theorem parity (i : ι) : allFlip * m.op i = m.op i * allFlip := by
  rw [op,mul_smul_comm,smul_mul_assoc,←mul_assoc,allFlip_p,neg_mul,mul_assoc,allFlip_q,
    mul_neg,neg_neg,mul_assoc]

theorem reverse {U : Op (Row ι)} (h : Reversal U) (i : ι) : U * m.op i = -(m.op i * U) := by
  rw [op,mul_smul_comm,smul_mul_assoc,←mul_assoc,h.first,neg_mul,mul_assoc,h.second,
    smul_neg,mul_assoc]

variable {u v : ℂ} {l : List ι}

theorem stepP (hu : u^2-v^2=1) (hl : l.Nodup) (i : ι) (hi : i ∈ l) :
    m.step l u v * p (m.e i) =
      ((u^2+v^2) • p (m.e i) - (2*u*v*m.s i) • q i) * m.step l u v := by
  apply sweep_local u v _ (fun _ h => m.commP h) _ hl hi
  · rw [boost_act hu (m.square i) (m.skewP i),m.actP,smul_neg,smul_smul,sub_eq_add_neg]
  · intro j h
    rw [sub_mul,mul_sub,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
      m.commP h,m.commQ h]

theorem stepQ (hu : u^2-v^2=1) (hl : l.Nodup) (i : ι) (hi : i ∈ l) :
    m.step l u v * q i =
      ((u^2+v^2) • q i - (2*u*v*m.s i) • p (m.e i)) * m.step l u v := by
  apply sweep_local u v _ (fun _ h => m.commQ h) _ hl hi
  · rw [boost_act hu (m.square i) (m.skewQ i),m.actQ,smul_neg,smul_smul,sub_eq_add_neg]
  · intro j h
    rw [sub_mul,mul_sub,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
      m.commP h,m.commQ h]

end Matching

end
end LinIsing.UISDC.RealSpin.Spin
