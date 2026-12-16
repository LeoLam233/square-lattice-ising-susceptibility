import IsingCommon.RealFourPoint
import IsingCommon.RealBogoliubov
import Mathlib.Analysis.Real.Sqrt

/-! Signed-dispersion finite-cylinder spin weight, including all one-body
factors and the vacuum. The remaining matrix identities refer only to
the two mixed anticommutators, no unknown higher spin element. -/
namespace LinIsing.UISDC.RealSpin.FormFactor
noncomputable section
open Matrix CAR
open scoped Matrix
variable {ι : Type*}

def K (p : ι → Point) (i j : ι) : ℂ := kernel (p i) (p j)

theorem four {S G : ℝ} {p : ι → Point} (hp : ∀ i, Dispersion S G (p i))
    (hw : ∀ i, (p i).w ≠ 0) (hd : ∀ i j, den (p i) (p j) ≠ 0)
    (hs : ∀ i j, i ≠ j → diff (p i) (p j) ≠ 0) : Wick.Four (K p) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    unfold K
    exact_mod_cast kernel_antisymm (p i) (p j)
  · intro i
    simp [K,kernel,diff,mul_comm]
  · intro i j hij
    simp only [K,Complex.ofReal_ne_zero]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (hw _) (hw _)) (hs i j hij)) (hd _ _)
  · intro a b i j
    unfold K
    exact_mod_cast condense _ _ _ _ (hp a) (hp b) (hp i) (hp j) (hd _ _) (hd _ _) (hd _ _)
      (hd _ _) (hd _ _) (hd _ _)

def omega : ℂ := (1-Complex.I)/((Real.sqrt 2:ℝ):ℂ)

theorem omega_sq : omega^2 = -Complex.I := by
  have e : ((Real.sqrt 2:ℝ):ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  unfold omega
  rw [div_pow,e]
  linear_combination (1/2:ℂ) * Complex.I_sq

theorem norm_omega : ‖omega‖^2 = 1 := by
  rw [←norm_pow,omega_sq,norm_neg,Complex.norm_I]

def vertex (W : ι → ℝ) (i : ι) := omega * (Real.sqrt (W i):ℂ)
def mixing (W : ι → ℝ) (p : ι → Point) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (-Complex.I) * (Real.sqrt (W i):ℂ) *
    (Real.sqrt (W j):ℂ) * K p i j

theorem mixing_eq (W : ι → ℝ) (p : ι → Point) (i j : ι) :
    mixing W p i j = Wick.moment (K p) (vertex W) i j := by
  simp only [mixing,Matrix.of_apply,Wick.moment,vertex,←omega_sq]
  ring

theorem mixing_skew (W : ι → ℝ) (p : ι → Point) :
    (mixing W p)ᵀ = -mixing W p := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, mixing_eq,mixing_eq]
  simp only [Wick.moment,K,kernel_antisymm (p i) (p j),Complex.ofReal_neg]
  ring

def weight (W : ι → ℝ) (p : ι → Point) (s : List ι) : ℝ :=
  (s.map W).prod * Wick.pairProd (fun i j => kernel (p i) (p j)^2) s

theorem vertex_norm {W : ι → ℝ} (hw : ∀ i, 0 < W i) (i : ι) : ‖vertex W i‖^2 = W i := by
  rw [vertex,norm_mul,mul_pow,norm_omega,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (hw i).le]

theorem prod_norm (f : ι → ℂ) (s : List ι) :
    ‖(s.map f).prod‖^2 = (s.map fun i => ‖f i‖^2).prod := by
  induction s with
  | nil => simp
  | cons a s ih => rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,norm_mul,mul_pow,ih]

theorem pair_norm (p : ι → Point) (s : List ι) :
    ‖Wick.pairProd (K p) s‖^2 = Wick.pairProd (fun i j => kernel (p i) (p j)^2) s := by
  induction s with
  | nil => simp [Wick.pairProd]
  | cons a s ih =>
    rw [Wick.pairProd,Wick.pairProd,norm_mul,mul_pow,ih,prod_norm]
    simp only [K,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem weight_norm {W : ι → ℝ} (hw : ∀ i, 0 < W i) (p : ι → Point) (s : List ι) :
    ‖(s.map (vertex W)).prod * Wick.pairProd (K p) s‖^2 = weight W p s := by
  rw [weight,norm_mul,mul_pow,prod_norm,pair_norm]
  simp only [vertex_norm hw]

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {n : ℕ}

theorem signed_weight {A B : Fin n → Op Ω} (ha : System A) (hb : System B)
    (hd : Fintype.card Ω = 2 ^ n)
    {U V T : Op Ω} (hu : V * U = 1) (hv : U * V = 1)
    (fa : Reverser U A) (fb : Reverser U B) (hT : T * T = 1) (ht : Tᴴ = T)
    (pa : ∀ i, T * A i = -(A i * T)) (pb : ∀ i, T * B i = -(B i * T))
    {D C : Matrix (Fin n) (Fin n) ℂ}
    (d : ∀ i j, (B j)ᴴ * A i + A i * (B j)ᴴ = D i j • 1)
    (c : ∀ i j, B j * A i + A i * B j = C i j • 1)
    (det : D.det ≠ 0) (hi : Dᴴ = -Dᵀ)
    {W : Fin n → ℝ} {p : Fin n → Point} (hW : ∀ i, 0 < W i)
    (hf : Wick.Four (K p)) (hc : mixing W p * D = C)
    (s : List (Fin n)) (hnd : s.Nodup) (he : s.length % 2 = 0) :
    (sector A (vacuum A (List.finRange n)) s * vacuum B (List.finRange n)).trace =
      ((‖D.det‖ * weight W p s:ℝ):ℂ) := by
  have hvac := overlap_det ha hb D d hd hu hv fa fb
  obtain ⟨H,hH,hH'⟩ := solve_cross det hi (mixing_skew W p) hc
  have hl := List.nodup_finRange n
  have hdim : Fintype.card Ω = 2 ^ (List.finRange n).length := by simp [hd]
  have hm := bogoliubov ha hb hl (show ∀ i, i ∈ List.finRange n from fun i => by simp)
    hdim hT ht pa pb d c hH hH'
  simp_rw [mixing_eq] at hm
  have hn (i) (_ : i ∈ s) : vertex W i ≠ 0 := by
    intro e
    have k := vertex_norm hW i
    rw [e,norm_zero,zero_pow (by decide : 2 ≠ 0)] at k
    exact (hW i).ne k
  rw [CAR.weights (ha.vac_idem hl) (ha.unit_tr hl hdim) (hb.vac_idem hl) (hb.unit_tr hl hdim)
    (ha.vac_self hl) (hb.vac_self hl) hvac (norm_ne_zero_iff.mpr det) hf hm s hnd hn he,
    ←Complex.ofReal_pow,weight_norm hW,Complex.ofReal_mul]

end
end LinIsing.UISDC.RealSpin.FormFactor
