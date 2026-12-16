import IsingCommon.RealCauchyDet

/-!
# Comparing the dispersion Cauchy determinant with its Fourier reference

The one-step ratios pair the row and column pivots before multiplying.
All factors x₀/y₀ cancel against y₀/x₀; one d x₀ y₀ remains per step.
The equality is cross-multiplied, so the same-grid diagonals are never used.
-/
namespace LinIsing.UISDC.RealSpin.Cauchy
noncomputable section
open scoped BigOperators
variable {𝕜 : Type*} [Field 𝕜] {n : ℕ}

def den (a b : 𝕜) := 1-a*b
def slope (d x y u v : 𝕜) := u-v = (x-y)*den x y/(d*x*y)
def crossRev (x y : Fin n → 𝕜) := ∏ i, ∏ j, den (x i) (y j)

theorem crossRev_step (x y : Fin (n+1) → 𝕜) :
    crossRev x y = den (x 0) (y 0) *
      ((∏ i : Fin n, den (x i.succ) (y 0)*den (x 0) (y i.succ)) *
        crossRev (x ∘ Fin.succ) (y ∘ Fin.succ)) := by
  unfold crossRev
  rw [Fin.prod_univ_succ]
  simp only [Fin.prod_univ_succ,Finset.prod_mul_distrib,Function.comp_apply]
  ring

variable {d x y u v a b c e : 𝕜}

theorem inv_pivot (h : slope d x y u v) (hs : den x y ≠ 0) :
    (u-v)⁻¹ * den x y = (x-y)⁻¹ * (d*x*y) := by
  rw [h,inv_div,div_eq_mul_inv,mul_inv_rev]
  calc
    _ = ((x-y)⁻¹ * (d*x*y)) * ((den x y)⁻¹ * den x y) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hs,mul_one]

theorem paired_pivot (hd : d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (h₁ : slope d x a u c) (h₂ : slope d b y e v)
    (h₃ : slope d a y c v) (h₄ : slope d x b u e)
    (h₅ : den a y ≠ 0) (h₆ : den x b ≠ 0) :
    ((u-c)/(c-v) * ((e-v)/(u-e))) * (den a y * den x b) =
      ((x-a)/(a-y) * ((b-y)/(x-b))) * (den x a * den y b) := by
  have he : den y b = den b y := by unfold den; ring
  rw [he,div_eq_mul_inv,div_eq_mul_inv (e-v),h₁,h₂]
  calc
    _ = ((x-a)*den x a/(d*x*a)) * ((b-y)*den b y/(d*b*y)) *
        (((c-v)⁻¹*den a y)*((u-e)⁻¹*den x b)) := by ring
    _ = _ := by
      rw [inv_pivot h₃ h₅,inv_pivot h₄ h₆,div_eq_mul_inv (x-a),div_eq_mul_inv (b-y)]
      field_simp

theorem step' (x y : Fin (n+1) → 𝕜) (h : ∀ i j, x i ≠ y j) :
    (mat x y).det = (x 0-y 0)⁻¹ *
      ((∏ i : Fin n, (x 0-x i.succ)/(x i.succ-y 0) *
        ((y i.succ-y 0)/(x 0-y i.succ))) * (mat (x ∘ Fin.succ) (y ∘ Fin.succ)).det) := by
  rw [step x y h,Finset.prod_mul_distrib,mul_assoc (∏ i : Fin n, (x 0-x i.succ)/(x i.succ-y 0))]

theorem ratio (d : 𝕜) (x y u v : Fin n → 𝕜)
    (hd : d ≠ 0) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hxy : ∀ i j, x i ≠ y j) (huv : ∀ i j, u i ≠ v j)
    (hden : ∀ i j, den (x i) (y j) ≠ 0)
    (hx' : ∀ i j, slope d (x i) (x j) (u i) (u j))
    (hy' : ∀ i j, slope d (y i) (y j) (v i) (v j))
    (hxy' : ∀ i j, slope d (x i) (y j) (u i) (v j)) :
    (mat u v).det * crossRev x y =
      (mat x y).det * d^n * (∏ i, x i) * (∏ i, y i) * pairs den x * pairs den y := by
  induction n with
  | zero => simp [pairs,crossRev]
  | succ n ih =>
    let A := fun (s t : Fin (n+1) → 𝕜) (i : Fin n) =>
      (s 0-s i.succ)/(s i.succ-t 0) * ((t i.succ-t 0)/(s 0-t i.succ))
    have hp :
        (∏ i, A u v i) * (∏ i : Fin n, den (x i.succ) (y 0)*den (x 0) (y i.succ)) =
          (∏ i, A x y i) * ((∏ i : Fin n, den (x 0) (x i.succ)) *
            (∏ i : Fin n, den (y 0) (y i.succ))) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => paired_pivot hd (hx i.succ) (hy i.succ)
        (hx 0) (hy 0) (hx' 0 i.succ) (hy' i.succ 0) (hxy' i.succ 0)
        (hxy' 0 i.succ) (hden i.succ 0) (hden 0 i.succ)
    have hi := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (u ∘ Fin.succ) (v ∘ Fin.succ)
      (fun i => hx i.succ) (fun i => hy i.succ)
      (fun i j => hxy i.succ j.succ) (fun i j => huv i.succ j.succ)
      (fun i j => hden i.succ j.succ)
      (fun i j => hx' i.succ j.succ) (fun i j => hy' i.succ j.succ)
      (fun i j => hxy' i.succ j.succ)
    rw [step' u v huv,crossRev_step,step' x y hxy]
    calc
      _ = ((u 0-v 0)⁻¹ * den (x 0) (y 0)) *
          ((∏ i, A u v i) * (∏ i : Fin n, den (x i.succ) (y 0)*den (x 0) (y i.succ))) *
          ((mat (u ∘ Fin.succ) (v ∘ Fin.succ)).det * crossRev (x ∘ Fin.succ) (y ∘ Fin.succ)) := by
        dsimp only [A]
        ring
      _ = _ := by
        rw [inv_pivot (hxy' 0 0) (hden 0 0),hp,hi,pow_succ,Fin.prod_univ_succ x,Fin.prod_univ_succ y]
        simp only [A,pairs,Function.comp_def]
        ring

end
end LinIsing.UISDC.RealSpin.Cauchy
