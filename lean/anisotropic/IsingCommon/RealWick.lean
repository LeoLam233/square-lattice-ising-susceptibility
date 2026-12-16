import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Product Wick rule without a general Pfaffian determinant theorem

Let X denote the modes to insert in a matrix coefficient φ. Each X i can
be replaced on the left by an annihilator Y i which kills the right state.
When the cross anticommutator is a singly weighted four-point kernel, a
Schur step still has exactly this form. Iterate over *ordered* lists of
distinct excited modes. No determinants or roots of phases enter this step.
-/
namespace LinIsing.UISDC.RealSpin.Wick
noncomputable section
variable {ι 𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

def pairProd (K : ι → ι → 𝕜) : List ι → 𝕜
  | [] => 1
  | x :: xs => (xs.map (K x)).prod * pairProd K xs

structure Four (K : ι → ι → 𝕜) : Prop where
  flip : ∀ i j, K j i = -K i j
  diag : ∀ i, K i i = 0
  offdiag : ∀ i j, i ≠ j → K i j ≠ 0
  four : ∀ a b i j, K a b * K i j - K a i * K b j + K a j * K b i =
    K a b * K a i * K a j * K b i * K b j * K i j

def moment (K : ι → ι → 𝕜) (w : ι → 𝕜) (i j : ι) := w i * w j * K i j

structure Modes (X Y : ι → A) (φ : A →ₗ[𝕜] 𝕜) (M : ι → ι → 𝕜) : Prop where
  left : ∀ i z, φ (Y i * z) = φ (X i * z)
  right : ∀ i z, φ (z * Y i) = 0
  nilp : ∀ i, X i * X i = 0
  skew : ∀ i j, X i * X j = -(X j * X i)
  cross : ∀ i j, Y i * X j + X j * Y i = M i j • (1 : A)

variable (a b : ι) {X Y : ι → A} {φ : A →ₗ[𝕜] 𝕜} {M K : ι → ι → 𝕜} {w : ι → 𝕜}

def nextY (Y : ι → A) (M : ι → ι → 𝕜) (i : ι) :=
  Y i + (M b i / M a b) • Y a - (M a i / M a b) • Y b

def nextφ (X : ι → A) (φ : A →ₗ[𝕜] 𝕜) : A →ₗ[𝕜] 𝕜 where
  toFun z := φ (X a * (X b * z))
  map_add' x y := by simp only [mul_add, map_add]
  map_smul' k x := by simp only [RingHom.id_apply, mul_smul_comm, map_smul]

def nextM (M : ι → ι → 𝕜) (i j : ι) :=
  M i j + (M b i / M a b) * M a j - (M a i / M a b) * M b j

def nextW (K : ι → ι → 𝕜) (w : ι → 𝕜) (i : ι) := w i * K a i * K b i

theorem next_cross (h : Modes X Y φ M) (i j : ι) :
    nextY a b Y M i * X j + X j * nextY a b Y M i = nextM a b M i j • (1 : A) := by
  unfold nextY nextM
  rw [sub_smul, add_smul, mul_smul, mul_smul, ← h.cross, ← h.cross, ← h.cross]
  simp only [sub_mul, add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add]
  abel

theorem next_left (h : Modes X Y φ M) (i : ι) (z : A) :
    φ (nextY a b Y M i * (X a * (X b * z))) = nextφ a b X φ (X i * z) := by
  have h₁ : X a * (X a * (X b * z)) = 0 := by rw [← mul_assoc, h.nilp, zero_mul]
  have h₂ : X b * (X a * (X b * z)) = 0 := by
    rw [← mul_assoc, h.skew b a, neg_mul, mul_assoc, ← mul_assoc (X b), h.nilp,
      zero_mul, mul_zero, neg_zero]
  have h₃ : X i * (X a * (X b * z)) = X a * (X b * (X i * z)) := by
    rw [← mul_assoc, h.skew i a, neg_mul, mul_assoc, ← mul_assoc (X i),
      h.skew i b, neg_mul, mul_assoc, mul_neg, neg_neg]
  simp only [nextY, nextφ, LinearMap.coe_mk, AddHom.coe_mk, sub_mul, add_mul,
    smul_mul_assoc, map_sub, map_add, map_smul, h.left, h₁, h₂, h₃, map_zero,
    smul_zero, add_zero, sub_zero]

theorem next_modes (h : Modes X Y φ M) (hflip : ∀ i j, M j i = -M i j)
    (hdiag : ∀ i, M i i = 0) (hab : M a b ≠ 0) :
    Modes X (nextY a b Y M) (nextφ a b X φ) (nextM a b M) := by
  refine ⟨?_, ?_, h.nilp, h.skew, next_cross a b h⟩
  · intro i z
    have e₁ : nextM a b M i a = 0 := by
      rw [nextM, hdiag, hflip a i, hflip a b]
      field_simp
      ring
    have e₂ : nextM a b M i b = 0 := by
      rw [nextM, hdiag, hflip b i]
      field_simp
      ring
    have f₁ := next_cross a b h i a
    have f₂ := next_cross a b h i b
    rw [e₁, zero_smul] at f₁
    rw [e₂, zero_smul] at f₂
    rw [← next_left a b h i z]
    change φ (X a * (X b * (nextY a b Y M i * z))) = _
    rw [← mul_assoc (X b), eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans f₂), neg_mul,
      mul_assoc, mul_neg, ← mul_assoc, eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans f₁),
      neg_mul, mul_assoc, neg_neg]
  · intro i z
    change φ (X a * (X b * (z * nextY a b Y M i))) = 0
    rw [← mul_assoc (X b), ← mul_assoc]
    simp only [nextY, mul_sub, mul_add, mul_smul_comm, map_sub, map_add, map_smul,
      h.right, smul_zero, add_zero, sub_zero]

theorem next_one (h : Modes X Y φ M) :
    nextφ a b X φ 1 = M a b * φ 1 := by
  have f := congrArg φ (h.cross a b)
  rw [map_add, h.left, h.right, add_zero, map_smul, smul_eq_mul] at f
  change φ (X a * (X b * 1)) = _
  rw [mul_one]
  exact f

theorem next_form (h : Four K) (hab : a ≠ b) (ha : w a ≠ 0) (hb : w b ≠ 0) :
    nextM a b (moment K w) = moment K (nextW a b K w) := by
  funext i j
  have e := h.offdiag a b hab
  unfold nextM moment nextW
  field_simp
  linear_combination w i * w j * h.four a b i j

theorem product_rule (f : Four K) (h : Modes X Y φ (moment K w))
    (l : List ι) (hl : l.Nodup) (h0 : ∀ i ∈ l, w i ≠ 0) (he : l.length % 2 = 0) :
    φ (l.map X).prod = φ 1 * (l.map w).prod * pairProd K l := by
  induction l using List.twoStepInduction generalizing φ Y w with
  | nil => simp [pairProd]
  | singleton x => simp at he
  | cons_cons a b l ih _ =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hl
    obtain ⟨⟨hab,hal⟩,hbl,hnd⟩ := hl
    have ha := h0 a (by simp)
    have hb := h0 b (by simp)
    have hm : moment K w a b ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) (f.offdiag a b hab)
    have h' := next_modes a b h (by intro i j; unfold moment; rw [f.flip i j]; ring)
      (by intro i; simp [moment, f.diag]) hm
    rw [next_form a b f hab ha hb] at h'
    have hn (i) (hi : i ∈ l) : nextW a b K w i ≠ 0 :=
      mul_ne_zero (mul_ne_zero (h0 i (by simp [hi])) (f.offdiag a i (by rintro rfl; exact hal hi)))
        (f.offdiag b i (by rintro rfl; exact hbl hi))
    have hh := ih h' hnd hn (by simp only [List.length_cons] at he; omega)
    simp only [List.map_cons, List.prod_cons]
    change nextφ a b X φ (l.map X).prod = _
    rw [hh, next_one a b h]
    unfold nextW
    simp only [List.prod_map_mul, pairProd, List.map_cons, List.prod_cons, moment]
    ring

end
end LinIsing.UISDC.RealSpin.Wick
