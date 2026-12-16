import IsingCommon.RealCARSectors
import Mathlib.Data.Fintype.Pi

/-!
# Pauli and Jordan–Wigner matrices on the actual spin configuration space

The second real generator q is −i times the usual hermitian generator.
It is skew-adjoint and squares to −1. Thus both the longitudinal and
the transverse interactions admit real two-by-two conjugation formulae.
-/
namespace LinIsing.UISDC.RealSpin.Spin
noncomputable section
open Matrix CAR
open scoped Matrix
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

def perm (f : Ω → Ω) : Op Ω := Matrix.of fun i j => if f i = j then 1 else 0

theorem perm_mul (f : Ω → Ω) (A : Op Ω) (i j : Ω) :
    (perm f * A) i j = A (f i) j := by
  simp [Matrix.mul_apply,perm,ite_mul]

theorem perm_comp (f g : Ω → Ω) :
    perm f * perm g = perm (fun i => g (f i)) := by
  ext i j
  rw [perm_mul]
  rfl

theorem perm_inv {f g : Ω → Ω} (h : ∀ i, g (f i) = i) :
    perm f * perm g = 1 := by
  rw [perm_comp]
  ext i j
  simp [perm,h,Matrix.one_apply]

omit [Fintype Ω] in
theorem perm_transpose {f g : Ω → Ω} (h : ∀ i, g (f i) = i) (k : ∀ i, f (g i) = i) :
    (perm f)ᵀ = perm g := by
  ext i j
  have e : f j = i ↔ g i = j := ⟨fun t => t ▸ h j,fun t => t ▸ k i⟩
  simp [Matrix.transpose_apply,perm,e]

omit [Fintype Ω] in
theorem perm_real (f : Ω → Ω) : (perm f)ᴴ = (perm f)ᵀ := by
  ext i j
  simp [perm]

abbrev Row (ι : Type*) := ι → Bool
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def flip (u σ : Row ι) (i : ι) : Bool := u i ^^ σ i
def Xs (u : Row ι) := perm (flip u)
def allFlip : Op (Row ι) := Xs (fun _ => true)
def X (i : ι) := Xs (fun j => decide (j = i))
def spin (i : ι) (σ : Row ι) : ℂ := if σ i then 1 else -1
def Z (i : ι) := Matrix.diagonal (spin i)

omit [Fintype ι] [DecidableEq ι] in
theorem flip_flip (u σ : Row ι) : flip u (flip u σ) = σ := by
  funext i
  simp [flip]

theorem Xs_inv (u : Row ι) : Xs u * Xs u = 1 := perm_inv (flip_flip u)

omit [DecidableEq ι] in
theorem Xs_transpose (u : Row ι) : (Xs u)ᵀ = Xs u :=
  perm_transpose (flip_flip u) (flip_flip u)

omit [DecidableEq ι] in
theorem Xs_adj (u : Row ι) : (Xs u)ᴴ = Xs u := (perm_real _).trans (Xs_transpose _)

theorem Xs_comm (u v : Row ι) : Xs u * Xs v = Xs v * Xs u := by
  rw [Xs,Xs,perm_comp,perm_comp]
  congr 1
  funext σ i
  simp [flip,Bool.xor_left_comm]

theorem Xs_xor (u v : Row ι) : Xs u * Xs v = Xs (flip u v) := by
  rw [Xs,Xs,Xs,perm_comp]
  congr 1
  funext σ i
  simp [flip,Bool.xor_left_comm]

omit [DecidableEq ι] in
theorem Xs_empty : Xs (fun _ : ι => false) = 1 := by
  ext σ τ
  have e : flip (fun _ : ι => false) σ = σ := by funext i; simp [flip]
  simp [Xs,perm,e,Matrix.one_apply]

theorem Z_inv (i : ι) : Z i * Z i = 1 := by
  ext σ τ
  rw [Z,Matrix.diagonal_mul,Matrix.diagonal_apply,Matrix.one_apply]
  by_cases h : σ = τ
  · subst τ
    cases e : σ i <;> simp [spin,e]
  · simp [h]

omit [DecidableEq ι] in
theorem Z_transpose (i : ι) : (Z i)ᵀ = Z i := Matrix.diagonal_transpose _

omit [DecidableEq ι] in
theorem Z_adj (i : ι) : (Z i)ᴴ = Z i := by
  ext σ τ
  by_cases h : σ = τ
  · subst τ
    cases e : σ i <;> simp [Z,spin,e]
  · simp [Z,h,Ne.symm h]

theorem Z_comm (i j : ι) : Z i * Z j = Z j * Z i := by
  ext σ τ
  simp [Z,Matrix.diagonal_apply,mul_comm]
  split <;> simp_all

theorem Z_Xs (i : ι) (u : Row ι) :
    Z i * Xs u = if u i then -(Xs u * Z i) else Xs u * Z i := by
  ext σ τ
  rw [Z, Matrix.diagonal_mul, Xs]
  by_cases h : flip u σ = τ
  · subst τ
    cases e : u i <;> cases a : σ i <;> simp [perm,spin,flip,e,a]
  · cases e : u i <;> simp [perm,h]

theorem Z_Xs_pos {i : ι} {u : Row ι} (h : u i = false) :
    Z i * Xs u = Xs u * Z i := by rw [Z_Xs,h]; rfl

theorem Z_Xs_neg {i : ι} {u : Row ι} (h : u i = true) :
    Z i * Xs u = -(Xs u * Z i) := by rw [Z_Xs,h]; rfl

theorem allFlip_Z (i : ι) : allFlip * Z i = -(Z i * allFlip) := by
  rw [allFlip,Z_Xs_neg (by rfl),neg_neg]

end
end LinIsing.UISDC.RealSpin.Spin
