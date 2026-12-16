import IsingCommon.RealSweepWave
import IsingCommon.RealTransferSpectrum

/-! The palindromic row transfer, its inverse, and the normalization of its
vacuum eigenvalue, independently of signs in the two twist sectors. -/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR Matching
open scoped Matrix BigOperators
variable {n : ℕ}

structure Boost where
  u : ℂ
  v : ℂ
  norm : u^2 - v^2 = 1
  ru : star u = u
  rv : star v = v

namespace Boost
variable (x : Boost)
def inv : Boost := ⟨x.u,-x.v,by rw [neg_sq,x.norm],x.ru,by rw [star_neg,x.rv]⟩
def c := x.u^2 + x.v^2
def s := 2*x.u*x.v

theorem cs : x.c^2-x.s^2=1 := by
  have h := congrArg (fun a : ℂ => a^2) x.norm
  unfold c s
  linear_combination h

@[simp] theorem inv_inv : x.inv.inv = x := by cases x; simp [inv]
@[simp] theorem star_c : star x.c = x.c := by simp [c,star_pow,x.ru,x.rv]
@[simp] theorem star_s : star x.s = x.s := by simp [s,star_mul,x.ru,x.rv]; ring

def layer (m : Matching (Fin n)) := m.step (List.finRange n) x.u x.v

theorem layer_inv (m : Matching (Fin n)) : x.inv.layer m * x.layer m = 1 :=
  sweep_inv x.norm m.square m.commute _

theorem layer_adj (m : Matching (Fin n)) : (x.layer m)ᴴ = x.layer m :=
  sweep_adj x.ru x.rv m.adj m.commute _

theorem layer_parity (m : Matching (Fin n)) :
    allFlip * x.layer m = x.layer m * allFlip :=
  sweep_comm _ _ (fun j _ => m.parity j)

theorem layer_reverse {U : Op (Row (Fin n))} (h : Reversal U) (m : Matching (Fin n)) :
    U * x.layer m = x.inv.layer m * U := sweep_move _ _ (m.reverse h) _

end Boost

def transfer (x y : Boost) (n : ℕ) (τ : Twist) :=
  y.layer (along n τ) * x.layer (across n) * y.layer (along n τ)

variable (x y : Boost) (τ : Twist)

theorem transfer_inv (n : ℕ) :
    transfer x.inv y.inv n τ * transfer x y n τ = 1 := by
  simp only [transfer,mul_assoc]
  rw [←mul_assoc (y.inv.layer _) (y.layer _), y.layer_inv,one_mul,
    ←mul_assoc (x.inv.layer _) (x.layer _), x.layer_inv,one_mul,y.layer_inv]

theorem transfer_inv' (n : ℕ) :
    transfer x y n τ * transfer x.inv y.inv n τ = 1 := by
  simpa only [Boost.inv_inv] using transfer_inv x.inv y.inv τ n

theorem transfer_reverse {U : Op (Row (Fin n))} (h : Reversal U) :
    U * transfer x y n τ = transfer x.inv y.inv n τ * U := by
  rw [transfer,transfer,←mul_assoc,←mul_assoc,y.layer_reverse h,
    mul_assoc (y.inv.layer _) U (x.layer _),x.layer_reverse h,mul_assoc,
    mul_assoc (x.inv.layer _) U,y.layer_reverse h]
  simp only [mul_assoc]

theorem transfer_adj (n : ℕ) : (transfer x y n τ)ᴴ = transfer x y n τ := by
  simp only [transfer,Matrix.conjTranspose_mul,Boost.layer_adj,mul_assoc]

theorem transfer_parity (n : ℕ) :
    allFlip * transfer x y n τ = transfer x y n τ * allFlip := by
  rw [transfer,←mul_assoc,←mul_assoc,y.layer_parity,
    mul_assoc (y.layer _) allFlip (x.layer _),x.layer_parity,mul_assoc,
    mul_assoc (x.layer _) allFlip,y.layer_parity]
  simp only [mul_assoc]

def mixP (x y : Boost) (z a b : ℂ) :=
  rotP y.u y.v z
    (rotP x.u x.v (-1) (rotP y.u y.v z a b) (rotQ y.u y.v z a b))
    (rotQ x.u x.v (-1) (rotP y.u y.v z a b) (rotQ y.u y.v z a b))
def mixQ (x y : Boost) (z a b : ℂ) :=
  rotQ y.u y.v z
    (rotP x.u x.v (-1) (rotP y.u y.v z a b) (rotQ y.u y.v z a b))
    (rotQ x.u x.v (-1) (rotP y.u y.v z a b) (rotQ y.u y.v z a b))

theorem transfer_wave {z : ℂ} (hz : z^n = τ.sign) (hz' : z ≠ 0) (a b : ℂ) :
    transfer x y n τ * wave n z a b =
      wave n z (mixP x y z a b) (mixQ x y z a b) * transfer x y n τ := by
  have e (i : Fin n) : (across n).s i * z^((across n).e i).val = (-1:ℂ)*z^i.val := rfl
  unfold transfer Boost.layer mixP mixQ
  rw [mul_assoc,(along n τ).wave_step y.norm hz' (along_phase τ hz),
    ←mul_assoc,mul_assoc _ ((across n).step _ _ _),
    (across n).wave_step x.norm (by norm_num) e,
    ←mul_assoc _ (wave _ _ _ _), (along n τ).wave_step y.norm hz' (along_phase τ hz)]
  simp only [mul_assoc]

theorem wave_smul (n : ℕ) (z a b t : ℂ) : wave n z (t*a) (t*b) = t • wave n z a b := by
  simp only [wave,lin,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [atom,atom,smul_add,smul_smul,smul_smul]
  congr 2 <;> unfold waveFun <;> ring

end
end LinIsing.UISDC.RealSpin.Spin
