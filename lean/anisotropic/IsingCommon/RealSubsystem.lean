import IsingCommon.RealTilt

/-!
# Comparing an embedded finite system with free and fixed-plus exteriors

The remaining assumptions are algebraic identities for the interaction
sums. In particular no probability comparison is a premise.
-/
namespace LinIsing.UISDC.RealSpin.Two
noncomputable section
open Replica Graph
open scoped BigOperators
open Set

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

abbrev Outside (i : V ↪ W) := {w : W // w ∉ range i}
def paste (i : V ↪ W) (a : V → Bool) (b : Outside i → Bool) (w : W) : Bool := by
  classical
  exact if h : w ∈ range i then a ((Equiv.ofInjective i i.injective).symm ⟨w,h⟩)
    else b ⟨w,h⟩

omit [DecidableEq V] [Fintype W] in
theorem paste_inner (i : V ↪ W) (a : V → Bool) (b : Outside i → Bool) (v : V) :
    paste i a b (i v) = a v := by
  classical
  have hv : i v ∈ range i := mem_range_self v
  rw [paste, dite_eq_left hv]
  exact congrArg a ((Equiv.ofInjective i i.injective).symm_apply_apply v)

omit [DecidableEq V] [Fintype W] in
theorem paste_outer (i : V ↪ W) (a : V → Bool) (b : Outside i → Bool) (w : W)
    (h : w ∉ range i) : paste i a b w = b ⟨w,h⟩ := by
  classical
  rw [paste, dite_eq_right h]

omit [DecidableEq V] [Fintype W] in
theorem paste_comp (i : V ↪ W) (a : V → Bool) (b : Outside i → Bool) :
    paste i a b ∘ i = a := funext (paste_inner i a b)

def splitSpins (i : V ↪ W) : ((Outside i → Bool) × (V → Bool)) ≃ (W → Bool) where
  toFun p := paste i p.2 p.1
  invFun g := (fun w => g w.val, g ∘ i)
  left_inv := by
    rintro ⟨b,a⟩
    exact Prod.ext (funext fun w => paste_outer i a b w.val w.property) (paste_comp i a b)
  right_inv := by
    intro g
    funext w
    by_cases h : w ∈ range i
    · obtain ⟨v, rfl⟩ := h
      exact paste_inner i _ _ _
    · exact paste_outer i _ _ _ h

theorem sum_split (i : V ↪ W) (F : Obs W) :
    (∑ s, F s) = ∑ b : Outside i → Bool, ∑ a : V → Bool, F (paste i a b) := by
  classical
  rw [← (splitSpins i).sum_comp F, Fintype.sum_prod_type]
  rfl

theorem unpinned (i : V ↪ W) (G A : Obs V) :
    avg (fun σ => G (σ ∘ i)) (fun σ => A (σ ∘ i)) = avg G A := by
  classical
  rw [avg_eq, avg_eq]
  unfold numerator partition
  rw [sum_split i, sum_split i (fun σ => Real.exp (G (σ ∘ i)))]
  simp only [paste_comp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_mul_left _ _ (by positivity)

def outside (i : V ↪ W) : Finset W := by
  classical
  exact Finset.univ.filter fun w => w ∉ range i

omit [DecidableEq V] in
theorem pin_paste (i : V ↪ W) (a : V → Bool) (b : Outside i → Bool) :
    pin (outside i) (paste i a b) = if b = (fun _ => true) then 1 else 0 := by
  classical
  rw [pin_eq]
  have he : (∀ w ∈ outside i, paste i a b w = true) ↔ b = (fun _ => true) := by
    constructor
    · intro h
      funext w
      have hw := h w.val (by exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,w.property⟩)
      rwa [paste_outer _ _ _ _ w.property] at hw
    · intro hb w hw
      have hh : w ∉ range i := by simpa [outside] using hw
      rw [paste_outer _ _ _ w hh, hb]
  simp only [he]

theorem pinned_sum (i : V ↪ W) (F : Obs W) :
    (∑ σ, F σ * pin (outside i) σ) = ∑ a, F (paste i a (fun _ => true)) := by
  classical
  rw [sum_split i]
  simp only [pin_paste, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (fun _ : Outside i => true)]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem pinned_avg (i : V ↪ W) (H : Obs W) (G A : Obs V) (c : ℝ)
    (h : ∀ a, H (paste i a (fun _ => true)) = G a + c) :
    tilted H (pin (outside i)) (fun σ => A (σ ∘ i)) = avg G A := by
  classical
  rw [tilted_eq, avg_eq]
  unfold numerator partition
  simp only [← mul_assoc]
  rw [pinned_sum i (fun σ => Real.exp (H σ) * A (σ ∘ i)), pinned_sum i (fun σ => Real.exp (H σ))]
  simp only [paste_comp, h, Real.exp_add]
  have e (a : V → Bool) : Real.exp (G a) * Real.exp c * A a = Real.exp (G a) * A a * Real.exp c := by ring
  simp_rw [e, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero _)

theorem subsystem (i : V ↪ W) (H : Obs W) (free plus A : Obs V) (c : ℝ)
    (hf : Positive (fun σ => free (σ ∘ i))) (ha : Positive (fun σ => A (σ ∘ i)))
    (he : Positive (fun σ => H σ - free (σ ∘ i)))
    (hp : ∀ a, H (paste i a (fun _ => true)) = plus a + c) :
    avg free A ≤ avg H (fun σ => A (σ ∘ i)) ∧ avg H (fun σ => A (σ ∘ i)) ≤ avg plus A := by
  have hh : Positive H := by simpa only [sub_add_cancel] using he.add hf
  exact ⟨(unpinned i free A).symm.le.trans (avg_mono_sub hf ha he),
    (avg_pin_le hh ha _).trans_eq (pinned_avg i H plus A c hp)⟩

end
end LinIsing.UISDC.RealSpin.Two
