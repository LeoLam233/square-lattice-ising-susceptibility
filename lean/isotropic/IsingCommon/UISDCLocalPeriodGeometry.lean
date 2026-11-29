import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-! Selected source declarations for the fixed-momentum Gaussian and beta periods.
The checked dependencies, original byte hashes and source ranges are recorded
in the derivation inventory shipped with this project. -/

namespace IsingBulk.AnisoF002.Isotropic
open scoped BigOperators

def indexPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  (Finset.univ ×ˢ Finset.univ).filter fun ij => ij.1 < ij.2

theorem card_indexPairs (N : ℕ) : (indexPairs N).card = N.choose 2 := by
  simpa [indexPairs] using
    (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin N))))

end IsingBulk.AnisoF002.Isotropic

namespace IsingBulk.AnisoF002.RegularTail
open scoped BigOperators
open IsingBulk.AnisoF002.Isotropic

def vandermondeSquared {m : ℕ} (q : Fin m → ℝ) : ℝ :=
  ∏ ij ∈ indexPairs m, (q ij.1 - q ij.2) ^ 2

theorem vandermonde_degree (m : ℕ) :
    (2 : ℝ) * (m.choose 2 : ℝ) = (m : ℝ) ^ 2 - m := by
  rw [Nat.cast_choose_two]
  ring

theorem vandermonde_scaling {m : ℕ} (q : Fin m → ℝ) (r : ℝ) :
    vandermondeSquared (fun i => r * q i) =
      r ^ (2 * m.choose 2) * vandermondeSquared q := by
  unfold vandermondeSquared
  simp_rw [← mul_sub, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_const, card_indexPairs, ← pow_mul]

end IsingBulk.AnisoF002.RegularTail

namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

def constrainedPlane (d : ℕ) : Submodule ℝ (Ambient d) where
  carrier := {v | ∑ i, v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change ∑ i, (v i + w i) = 0
    rw [Finset.sum_add_distrib, hv, hw, add_zero]
  smul_mem' := by
    intro a v hv
    change ∑ i, a * v i = 0
    rw [← Finset.mul_sum, hv, mul_zero]

theorem constrained_sum {d : ℕ} (v : constrainedPlane d) :
    ∑ i, (v : Ambient d) i = 0 := v.property

def independentChart (d : ℕ) : (Fin d → ℝ) ≃ₗ[ℝ] constrainedPlane d where
  toFun x := ⟨WithLp.toLp 2 (Fin.snoc x (-∑ i, x i)), by
    change ∑ i, Fin.snoc x (-∑ j, x j) i = 0
    simp [Fin.sum_univ_castSucc]⟩
  invFun v := fun i => (v : Ambient d) i.castSucc
  left_inv x := by funext i; simp
  right_inv v := by
    apply Subtype.ext
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hv := constrained_sum v
      rw [Fin.sum_univ_castSucc] at hv
      simp only [Fin.snoc_last]
      change -(∑ j : Fin d, (v : Ambient d) j.castSucc) = (v : Ambient d) (Fin.last d)
      linarith
    · simp
  map_add' x y := by
    apply Subtype.ext
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Finset.sum_add_distrib, add_comm]
    · simp
  map_smul' a x := by
    apply Subtype.ext
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [← Finset.mul_sum]
    · simp

@[simp] theorem independentChart_castSucc (d : ℕ) (x : Fin d → ℝ) (i : Fin d) :
    (independentChart d x : Ambient d) i.castSucc = x i := by
  simp [independentChart]

@[simp] theorem independentChart_last (d : ℕ) (x : Fin d → ℝ) :
    (independentChart d x : Ambient d) (Fin.last d) = -∑ i, x i := by
  simp [independentChart]

theorem constrained_finrank (d : ℕ) : Module.finrank ℝ (constrainedPlane d) = d := by
  rw [← (independentChart d).finrank_eq]
  simp

def independentMeasure (d : ℕ) : Measure (constrainedPlane d) :=
  volume.map (independentChart d)

instance independentMeasure_isAddHaar (d : ℕ) :
    (independentMeasure d).IsAddHaarMeasure := by
  unfold independentMeasure
  infer_instance

theorem independentChart_measurePreserving (d : ℕ) :
    MeasurePreserving (independentChart d) volume (independentMeasure d) := by
  exact ⟨(independentChart d).toContinuousLinearEquiv.continuous.measurable, rfl⟩

theorem constrained_norm_sq {d : ℕ} (v : constrainedPlane d) :
    ‖v‖ ^ 2 = ∑ i, (v : Ambient d) i ^ 2 :=
  EuclideanSpace.real_norm_sq_eq (v : Ambient d)

def planeVandermonde {d : ℕ} (v : constrainedPlane d) : ℝ :=
  RegularTail.vandermondeSquared (fun i => (v : Ambient d) i)

theorem planeVandermonde_pos_of_injective {d : ℕ} (v : constrainedPlane d)
    (hv : Function.Injective (fun i => (v : Ambient d) i)) :
    0 < planeVandermonde v := by
  apply Finset.prod_pos
  intro ij hij
  have hij' : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h => (ne_of_lt hij') (hv h)))

theorem independentChart_positive_coordinates_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (fun i =>
      (independentChart d (fun j : Fin d => (j.val : ℝ) + 1) : Ambient d) i) := by
  let x : Fin d → ℝ := fun j => (j.val : ℝ) + 1
  have hx (i : Fin d) : 0 < x i := by dsimp [x]; positivity
  have hsum : 0 < ∑ i, x i := by
    apply Finset.sum_pos (fun i _ => hx i)
    exact ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  change Function.Injective (fun i => (independentChart d x : Ambient d) i)
  intro i j hij
  revert hij
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · intro _; rfl
    · simp only [independentChart_last, independentChart_castSucc]
      intro h
      linarith [hx j']
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [independentChart_last, independentChart_castSucc]
      intro h
      linarith [hx i']
    · simp only [independentChart_castSucc]
      intro h
      apply congrArg Fin.castSucc
      apply Fin.ext
      have he : (i'.val : ℝ) = (j'.val : ℝ) := by simpa [x] using h
      exact_mod_cast he

theorem exists_planeVandermonde_pos {d : ℕ} (hd : 0 < d) :
    ∃ v : constrainedPlane d, v ≠ 0 ∧ 0 < planeVandermonde v := by
  let v := independentChart d (fun j : Fin d => (j.val : ℝ) + 1)
  have hv : v ≠ 0 := by
    intro h
    have hh := congrArg (fun w : constrainedPlane d => (independentChart d).symm w ⟨0, hd⟩) h
    simp [v] at hh
  exact ⟨v, hv, planeVandermonde_pos_of_injective v
    (independentChart_positive_coordinates_injective hd)⟩

end
end IsingBulk.AnisoF002.NegativeHT.Angular

namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

abbrev AngularSphere (d : ℕ) := Metric.sphere (0 : constrainedPlane d) 1

def angularSurface (d : ℕ) : Measure (AngularSphere d) :=
  (independentMeasure d).toSphere

instance angularSurface_isFinite (d : ℕ) : IsFiniteMeasure (angularSurface d) := by
  unfold angularSurface
  infer_instance

end
end IsingBulk.AnisoF002.NegativeHT.Angular

namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

def gaussianCenterShift (d : ℕ) :
    (ℝ × (Fin d → ℝ)) ≃ᵐ (ℝ × (Fin d → ℝ)) where
  toFun z := (z.1, z.2 + fun _ => z.1)
  invFun z := (z.1, z.2 - fun _ => z.1)
  left_inv z := by ext i <;> simp
  right_inv z := by ext i <;> simp
  measurable_toFun := by
    change Measurable (fun z : ℝ × (Fin d → ℝ) => (z.1, z.2 + fun _ => z.1))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : ℝ × (Fin d → ℝ) => (z.1, z.2 - fun _ => z.1))
    fun_prop

def gaussianCenterShear (d : ℕ) :
    (ℝ × (Fin d → ℝ)) ≃ᵐ (ℝ × (Fin d → ℝ)) where
  toFun z := (z.1 - ∑ i, z.2 i, z.2)
  invFun z := (z.1 + ∑ i, z.2 i, z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by
    change Measurable (fun z : ℝ × (Fin d → ℝ) => (z.1 - ∑ i, z.2 i, z.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : ℝ × (Fin d → ℝ) => (z.1 + ∑ i, z.2 i, z.2))
    fun_prop

def gaussianCenterEquiv (d : ℕ) : (ℝ × (Fin d → ℝ)) ≃ᵐ (Fin (d + 1) → ℝ) :=
  (gaussianCenterShift d).trans
    (((Homeomorph.mulLeft₀ ((d + 1 : ℕ) : ℝ) (by positivity)).toMeasurableEquiv.prodCongr
      (MeasurableEquiv.refl _)).trans
      ((gaussianCenterShear d).trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)).symm))

theorem gaussianCenterEquiv_apply (d : ℕ) (m : ℝ) (q : Fin d → ℝ) :
    gaussianCenterEquiv d (m, q) =
      fun i => (independentChart d q : Ambient d) i + m := by
  funext i
  change @Fin.insertNth d (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
    (((d + 1 : ℕ) : ℝ) * m - ∑ j, (q j + m)) (fun j => q j + m) i = _
  rw [Fin.insertNth_last']
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last, independentChart_last, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    ring
  · simp

theorem gaussianCenterShift_measurePreserving (d : ℕ) (μ : Measure ℝ) [SFinite μ] :
    MeasurePreserving (gaussianCenterShift d) (μ.prod volume) (μ.prod volume) := by
  apply (MeasurePreserving.id μ).skew_product (g := fun m q => q + fun _ : Fin d => m)
  · fun_prop
  · exact Filter.Eventually.of_forall (fun m => map_add_right_eq_self volume (fun _ => m))

theorem gaussianCenterShear_measurePreserving (d : ℕ) :
    MeasurePreserving (gaussianCenterShear d) := by
  have ht : MeasurePreserving (fun z : (Fin d → ℝ) × ℝ =>
      (z.1, z.2 - ∑ i, z.1 i)) := by
    apply (MeasurePreserving.id (volume : Measure (Fin d → ℝ))).skew_product
      (g := fun q m => m - ∑ i, q i)
    · fun_prop
    · exact Filter.Eventually.of_forall (fun q =>
        by simpa only [sub_eq_add_neg] using map_add_right_eq_self volume (-∑ i, q i))
  exact Measure.measurePreserving_swap.comp (ht.comp Measure.measurePreserving_swap)

theorem gaussianCenterEquiv_measurePreserving (d : ℕ) :
    MeasurePreserving (gaussianCenterEquiv d)
      (ENNReal.ofReal ((d + 1 : ℕ) : ℝ) • volume) volume := by
  let n : ℝ := ((d + 1 : ℕ) : ℝ)
  have hn : 0 < n := by dsimp [n]; positivity
  let μ : Measure ℝ := ENNReal.ofReal n • volume
  have hmul : MeasurePreserving (fun m : ℝ => n * m) μ volume := by
    refine ⟨by fun_prop, ?_⟩
    rw [show μ = ENNReal.ofReal n • volume from rfl, Measure.map_smul]
    · simpa only [abs_of_pos hn] using Real.smul_map_volume_mul_left hn.ne'
    · exact (measurable_const_mul n).aemeasurable
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)).symm.comp
    ((gaussianCenterShear_measurePreserving d).comp
      ((hmul.prod (MeasurePreserving.id (volume : Measure (Fin d → ℝ)))).comp
        (gaussianCenterShift_measurePreserving d μ)))
  dsimp only [μ] at h
  rw [Measure.prod_smul_left] at h
  exact h

theorem constrained_shift_norm_sq {d : ℕ} (v : constrainedPlane d) (m : ℝ) :
    (∑ i, ((v : Ambient d) i + m) ^ 2) = ‖v‖ ^ 2 + ((d + 1 : ℕ) : ℝ) * m ^ 2 := by
  rw [constrained_norm_sq]
  simp_rw [add_sq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, constrained_sum, mul_zero,
    zero_mul, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

theorem vandermondeSquared_add {n : ℕ} (x : Fin n → ℝ) (m : ℝ) :
    RegularTail.vandermondeSquared (fun i => x i + m) =
      RegularTail.vandermondeSquared x := by
  unfold RegularTail.vandermondeSquared
  apply Finset.prod_congr rfl
  intro ij _
  congr 1
  ring

def ordinaryGaussianWeight (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (-(∑ i, (x i) ^ 2)) * RegularTail.vandermondeSquared x

end
end IsingBulk.AnisoF002.NegativeHT.Angular

namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

theorem gaussian_center_scalar (d : ℕ) :
    ((d + 1 : ℕ) : ℝ) * Real.sqrt (Real.pi / ((d + 1 : ℕ) : ℝ)) =
      Real.sqrt Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) := by
  have hn : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hs : Real.sqrt ((d + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hdiv : ((d + 1 : ℕ) : ℝ) / Real.sqrt ((d + 1 : ℕ) : ℝ) =
      Real.sqrt ((d + 1 : ℕ) : ℝ) := by
    apply (div_eq_iff hs).mpr
    simpa only [pow_two] using (Real.sq_sqrt hn.le).symm
  rw [Real.sqrt_div Real.pi_pos.le]
  calc
    ((d + 1 : ℕ) : ℝ) * (Real.sqrt Real.pi / Real.sqrt ((d + 1 : ℕ) : ℝ)) =
        Real.sqrt Real.pi * (((d + 1 : ℕ) : ℝ) / Real.sqrt ((d + 1 : ℕ) : ℝ)) := by ring
    _ = _ := by rw [hdiv]

end
end IsingBulk.AnisoF002.NegativeHT.Angular
