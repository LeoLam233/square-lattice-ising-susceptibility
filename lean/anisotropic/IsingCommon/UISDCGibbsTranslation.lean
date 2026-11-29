import IsingCommon.UISDCGibbsSquareProjection
import IsingCommon.UISDCGibbsBoxMoment
import Mathlib.MeasureTheory.Function.L2Space

/-! Translation operators in L² of the physical probability and their
action on the coordinate spins. The finite box is the original centered square. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Set Filter MeasureTheory Function BoundaryJets.Physical
open scoped Topology BigOperators

abbrev SpinHilbert (μ : Measure External.Configuration) := Lp ℝ 2 μ

def latticeShift (v : LatticeSite) (σ : External.Configuration) : External.Configuration := fun i => σ (i+v)

def invariantLaw (μ : Measure External.Configuration) : Prop :=
  ∀ v,MeasurePreserving (latticeShift v) μ μ

def translation {μ : Measure External.Configuration} (hμ : invariantLaw μ) (v : LatticeSite) :
    SpinHilbert μ →ₗᵢ[ℝ] SpinHilbert μ := Lp.compMeasurePreservingₗᵢ ℝ _ (hμ v)

theorem shift_zero : latticeShift 0=id := by funext σ i;simp [latticeShift]

theorem shift_add (v w : LatticeSite) : latticeShift (v+w)=latticeShift w ∘ latticeShift v := by
  funext σ i
  unfold latticeShift
  change σ (i+(v+w))=σ ((i+w)+v)
  rw [add_comm v w,add_assoc]

theorem translation_zero {μ : Measure External.Configuration} (hμ : invariantLaw μ) (f : SpinHilbert μ) :
    translation hμ 0 f=f := by
  change Lp.compMeasurePreserving (latticeShift 0) (hμ 0) f=f
  apply Lp.ext
  apply (Lp.coeFn_compMeasurePreserving f (hμ 0)).trans
  simp only [shift_zero,Function.comp_id,Filter.EventuallyEq.rfl]

theorem translation_add {μ : Measure External.Configuration} (hμ : invariantLaw μ)
    (v w : LatticeSite) (f : SpinHilbert μ) :
    translation hμ (v+w) f=translation hμ v (translation hμ w f) := by
  change Lp.compMeasurePreserving (latticeShift (v+w)) (hμ _) f=Lp.compMeasurePreserving (latticeShift v) (hμ _) (Lp.compMeasurePreserving (latticeShift w) (hμ _) f)
  have h := Lp.compMeasurePreserving_comp_apply f (hμ w) (hμ v)
  convert h using 1
  congr 2
  exact shift_add v w

def axisSite (horizontal : Bool) (i : ℤ) : LatticeSite := if horizontal then (i,0) else (0,i)

theorem axis_zero (horizontal : Bool) : axisSite horizontal 0=0 := by
  cases horizontal <;> rfl

theorem axis_add (horizontal : Bool) (i j : ℤ) : axisSite horizontal (i+j)=axisSite horizontal i+axisSite horizontal j := by
  cases horizontal <;> simp [axisSite,Prod.add_def]

def shiftAction {μ : Measure External.Configuration} (hμ : invariantLaw μ) (horizontal : Bool) :
    IntegerShift (SpinHilbert μ) where
  translate i := translation hμ (axisSite horizontal i)
  zero_apply x := by rw [axis_zero,translation_zero]
  add_apply i j x := by rw [axis_add,translation_add]

theorem actions_commute {μ : Measure External.Configuration} (hμ : invariantLaw μ)
    (i j : ℤ) (f : SpinHilbert μ) :
    (shiftAction hμ false).translate j ((shiftAction hμ true).translate i f) =
      (shiftAction hμ true).translate i ((shiftAction hμ false).translate j f) := by
  change translation hμ _ (translation hμ _ f)=translation hμ _ (translation hμ _ f)
  rw [←translation_add,←translation_add,add_comm]

theorem spin_mem (μ : Measure External.Configuration) [IsProbabilityMeasure μ] (v : LatticeSite) :
    MemLp (fun σ => External.spin σ v) 2 μ :=
  MemLp.of_bound (measurable_spin v).aestronglyMeasurable 1 (Eventually.of_forall fun σ => (spin_norm σ v).le)

def spinVector (μ : Measure External.Configuration) [IsProbabilityMeasure μ] (v : LatticeSite) : SpinHilbert μ :=
  (spin_mem μ v).toLp _

theorem translate_spin {μ : Measure External.Configuration} [IsProbabilityMeasure μ] (hμ : invariantLaw μ)
    (v w : LatticeSite) : translation hμ v (spinVector μ w)=spinVector μ (w+v) := by
  change Lp.compMeasurePreserving (latticeShift v) (hμ v) ((spin_mem μ w).toLp _)=_
  rw [Lp.toLp_compMeasurePreserving]
  rfl

theorem centered_range_sum {A : Type*} [AddCommMonoid A] (L : ℕ) (f : ℤ→A) :
    (∑ i∈Finset.range (2*L+1),f ((i:ℤ)-L))=∑ j∈Finset.Icc (-(L:ℤ)) L,f j := by
  apply Finset.sum_bij' (fun (i:ℕ) _ => (i:ℤ)-L) (fun (j:ℤ) _ => (j+L).toNat)
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  · intro i _
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    omega
  · intros
    rfl

def boxVector (μ : Measure External.Configuration) [IsProbabilityMeasure μ] (L : ℕ) : SpinHilbert μ :=
  ((squareBox L).card:ℝ)⁻¹ • ∑ v∈squareBox L,spinVector μ v

theorem box_as_average {μ : Measure External.Configuration} [IsProbabilityMeasure μ] (hμ : invariantLaw μ) (L : ℕ) :
    (shiftAction hμ true).centered L ((shiftAction hμ false).centered L (spinVector μ 0))=boxVector μ L := by
  let s := Finset.Icc (-(L:ℤ)) L
  rw [IntegerShift.centered,IntegerShift.centered,boxVector,box_cardinality]
  simp only [map_smul,map_sum,←Finset.smul_sum,smul_smul,Nat.cast_pow]
  have hv (i j : ℤ) : (shiftAction hμ true).translate i ((shiftAction hμ false).translate j (spinVector μ 0)) =
      spinVector μ (i,j) := by
    change translation hμ (i,0) (translation hμ (0,j) (spinVector μ 0))=_
    rw [translate_spin,translate_spin,zero_add]
    congr 1
    ext <;> simp
  simp_rw [hv]
  rw [show ((2*L+1:ℕ):ℝ)⁻¹*((2*L+1:ℕ):ℝ)⁻¹=(((2*L+1:ℕ):ℝ)^2)⁻¹ by rw [←pow_two,inv_pow]]
  congr 1
  have hins (i : ℤ) : (∑ j∈Finset.range (2*L+1),spinVector μ (i,(j:ℤ)-L))=∑ j∈s,spinVector μ (i,j) :=
    centered_range_sum L (fun j => spinVector μ (i,j))
  simp_rw [hins]
  rw [centered_range_sum L (fun i => ∑ j∈s,spinVector μ (i,j))]
  exact (Finset.sum_product' s s (fun a b => spinVector μ (a,b))).symm

theorem box_vector_ae (μ : Measure External.Configuration) [IsProbabilityMeasure μ] (L : ℕ) :
    (boxVector μ L : External.Configuration→ℝ)=ᵐ[μ] boxAverage L := by
  apply (Lp.coeFn_smul ((squareBox L).card:ℝ)⁻¹ (∑ v∈squareBox L,spinVector μ v)).trans
  filter_upwards [Lp.coeFn_finsetSum (squareBox L) (spinVector μ),
    eventuallyEq_sum (fun v (_ : v∈squareBox L) => (spin_mem μ v).coeFn_toLp)] with σ hsum hspin
  change ((squareBox L).card:ℝ)⁻¹*((∑ v∈squareBox L,spinVector μ v : SpinHilbert μ) σ)=_
  rw [hsum]
  apply congrArg (fun t : ℝ => ((squareBox L).card:ℝ)⁻¹*t)
  simpa only [Finset.sum_apply,spinVector] using hspin

end LinIsing.UISDC.Gibbs
