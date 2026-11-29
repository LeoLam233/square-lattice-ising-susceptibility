import IsingCommon.UISDCGibbsLocalIdentification
import IsingCommon.UISDCGibbsSiteMeans

/-! Real square-lattice probability functionals on one fixed finite
set of test sites, evaluated in actual finite and infinite states. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Set Filter MeasureTheory BoundaryJets.Physical
open scoped Topology BigOperators

def fillBox (sign : Bool) (L : ℕ) (a : squareBox L→Bool) : External.Configuration :=
  External.splice (squareBox L) (fun _ => sign) a

def finiteLaw (x y : ℝ) (V : Finset LatticeSite) (sign : Bool) (L : ℕ) :
    ((V→Bool)→ℝ)→ₗ[ℝ]ℝ where
  toFun f := boundaryMean x y (squareBox L) (fun _ => sign) (fun a => f (localSpins V (fillBox sign L a)))
  map_add' f g := by simp [boundaryMean,add_mul,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [boundaryMean,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,←mul_assoc,Finset.mul_sum]

theorem integrable_cylinder (μ : Measure External.Configuration) [IsProbabilityMeasure μ] (V : Finset LatticeSite) (f : (V→Bool)→ℝ) :
    Integrable (fun σ => f (localSpins V σ)) μ := by
  classical
  apply (integrable_const (∑ a : V→Bool,|f a|)).mono' (((measurable_of_countable f).comp (measurable_local_spins V)).aestronglyMeasurable)
  exact Eventually.of_forall (fun σ => Finset.single_le_sum (fun a (_ : a∈Finset.univ) => abs_nonneg (f a)) (Finset.mem_univ (localSpins V σ)))

def infiniteLaw (μ : Measure External.Configuration) [IsProbabilityMeasure μ] (V : Finset LatticeSite) :
    ((V→Bool)→ℝ)→ₗ[ℝ]ℝ where
  toFun f := ∫ σ,f (localSpins V σ) ∂μ
  map_add' f g := integral_add (integrable_cylinder μ V f) (integrable_cylinder μ V g)
  map_smul' c f := integral_const_mul c (fun σ => f (localSpins V σ))

theorem finite_spin_flip (x y : ℝ) (V : Finset LatticeSite) (L : ℕ) (f : (V→Bool)→ℝ) :
    finiteLaw x y V false L f=finiteLaw x y V true L (fun a => f (flip a)) := by
  change boundaryMean x y (squareBox L) (fun _ => false) _=_
  rw [minus_boundaryMean]
  apply congrArg (boundaryMean x y (squareBox L) (fun _ => true))
  funext a
  change f (localSpins V (External.splice _ (flip (fun _ => true)) (flip a)))=_
  rw [flip_splice]
  rfl

theorem finite_spin_mean (x y : ℝ) (V : Finset LatticeSite) (L : ℕ) (v : V) :
    finiteLaw x y V true L (localSpin v)=plusCoordinate x y (squareBox L) v := by
  change boundaryMean _ _ _ _ _=_
  rw [plus_boundaryMean]
  apply congrArg (isingExpectation (squareBox L) 1 x y (fun _ => 0))
  funext a
  exact plus_splice a v

theorem minus_finite_spin_mean (x y : ℝ) (V : Finset LatticeSite) (L : ℕ) (v : V) :
    finiteLaw x y V false L (localSpin v)= -plusCoordinate x y (squareBox L) v := by
  rw [finite_spin_flip,←finite_spin_mean x y V L v,←map_neg]
  apply congrArg (finiteLaw x y V true L)
  funext a
  cases h : a v <;> simp [localSpin,flip,h]

theorem finiteComparison {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    {μ : Measure External.Configuration} [IsProbabilityMeasure μ] (hg : External.homogeneousGibbs x y μ)
    (V : Finset LatticeSite) (f : (V→Bool)→ℝ) (hf : Monotone f) :
    ∀ᶠ L : ℕ in atTop,finiteLaw x y V false L f≤ infiniteLaw μ V f ∧ infiniteLaw μ V f≤finiteLaw x y V true L f := by
  filter_upwards [finite_in_box V] with L hL
  let h := fun b : squareBox L→Bool => f (innerSpins hL b)
  have hm : Monotone h := fun a b hab => hf (fun i => hab ⟨i,hL i.property⟩)
  have he (t : Bool) : finiteLaw x y V t L f=boundaryMean x y (squareBox L) (fun _ => t) h := by
    apply congrArg (boundaryMean x y (squareBox L) (fun _ => t))
    funext a
    apply congrArg f
    funext i
    simp [localSpins,fillBox,External.splice,innerSpins,hL i.property]
  rw [he false,he true]
  exact sandwich_local hx hy hg (squareBox L) h hm

theorem physical_local_limit {x y M : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hM : Tendsto (External.plusMean x y) atTop (𝓝 M))
    {ν : Measure External.Configuration} [IsProbabilityMeasure ν] (hg : External.homogeneousGibbs x y ν)
    (s : Bool) (hm : ∀ v, (∫ σ,External.spin σ v ∂ν)=if s then M else -M)
    (V : Finset LatticeSite) (f : (V→Bool)→ℝ) :
    Tendsto (fun L => finiteLaw x y V s L f) atTop (𝓝 (infiniteLaw ν V f)) := by
  apply cylinder_limit_of_order (infiniteLaw ν V) (finiteLaw x y V s) _ _ f
  · intro i
    have he : infiniteLaw ν V (localSpin i)=(if s then M else -M) := hm i
    rw [he]
    cases s with
    | false => simpa only [minus_finite_spin_mean,Bool.false_eq_true,ite_false] using (coordinate_mean_limit hx hy hM i).neg
    | true => simpa only [finite_spin_mean,ite_true] using coordinate_mean_limit hx hy hM i
  · cases s with
    | false => exact Or.inr (fun g hh => (finiteComparison hx hy hg V g hh).mono (fun _ h => h.1))
    | true => exact Or.inl (fun g hh => (finiteComparison hx hy hg V g hh).mono (fun _ h => h.2))

end LinIsing.UISDC.Gibbs
