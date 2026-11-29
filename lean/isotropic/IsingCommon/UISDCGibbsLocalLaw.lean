import IsingCommon.UISDCGibbsHeatBath
import IsingCommon.UISDCGibbsConditional

/-! The finite-volume DLR expectation formula, fixed-boundary comparisons
for all increasing local observables and the actual plus Hamiltonian. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Set Filter MeasureTheory BoundaryJets.Physical
open scoped Topology BigOperators

def localSpins (V : Finset LatticeSite) (σ : External.Configuration) : V→Bool := fun i => σ i

theorem measurable_local_spins (V : Finset LatticeSite) : Measurable (localSpins V) :=
  Measurable.of_eval (fun i => measurable_pi_apply i.val)

theorem measurable_splice (V : Finset LatticeSite) (a : V→Bool) : Measurable (fun ξ => External.splice V ξ a) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i∈V
  · simp only [External.splice,dite_eq_left hi]
    exact measurable_const
  · simp only [External.splice,dite_eq_right hi]
    exact measurable_pi_apply i

theorem measurable_probability (x y : ℝ) (V : Finset LatticeSite) (a : V→Bool) :
    Measurable (fun ξ => External.conditionalWeight x y V ξ a) := by
  have he (b : V→Bool) : Measurable (fun ξ => Real.exp (physicalLogWeight x y V ξ b)) := by
    unfold physicalLogWeight External.finiteLocalEnergy
    have h (i) := (measurable_spin i).comp (measurable_splice V b)
    exact Real.measurable_exp.comp (((measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ => (h i).mul (h _)))).sub
      (measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ => (h i).mul (h _))))).neg)
  exact (he a).div (Finset.measurable_fun_sum _ (fun b _ => he b))

theorem conditional_unit (x y : ℝ) (V : Finset LatticeSite) (ξ : External.Configuration) (a : V→Bool) :
    0≤External.conditionalWeight x y V ξ a ∧ External.conditionalWeight x y V ξ a≤1 := by
  change 0≤boltzmann (physicalLogWeight x y V ξ) a ∧ boltzmann (physicalLogWeight x y V ξ) a≤1
  have h (b : V→Bool) : 0≤boltzmann (physicalLogWeight x y V ξ) b := by unfold boltzmann;positivity
  exact ⟨h a,(Finset.single_le_sum (fun b (_:b∈Finset.univ) => h b) (Finset.mem_univ a)).trans_eq (boltzmann_total _)⟩

theorem conditional_integrable {μ : Measure External.Configuration} [IsProbabilityMeasure μ]
    (x y : ℝ) (V : Finset LatticeSite) (a : V→Bool) : Integrable (fun ξ => External.conditionalWeight x y V ξ a) μ := by
  apply (integrable_const (1:ℝ)).mono' (measurable_probability x y V a).aestronglyMeasurable
  exact Eventually.of_forall (fun ξ => by rw [Real.norm_of_nonneg (conditional_unit x y V ξ a).1];exact (conditional_unit x y V ξ a).2)

theorem gibbs_local_expectation {x y : ℝ} {μ : Measure External.Configuration} (hg : External.homogeneousGibbs x y μ)
    (V : Finset LatticeSite) (f : (V→Bool)→ℝ) :
    (∫ σ,f (localSpins V σ) ∂μ)=∫ ξ,∑ a,f a*External.conditionalWeight x y V ξ a ∂μ := by
  classical
  let _ := hg.1
  let I := fun (a : V→Bool) (σ : External.Configuration) => if localSpins V σ=a then (1:ℝ) else 0
  have hI (a : V→Bool) : Integrable (I a) μ := by
    let E := localSpins V ⁻¹' ({a} : Set (V→Bool))
    have he : MeasurableSet E := (measurable_local_spins V) (measurableSet_singleton a)
    have eq : I a=E.indicator (fun _ => (1:ℝ)) := by
      funext σ
      by_cases hh : localSpins V σ=a <;> simp [I,E,Set.indicator,hh]
    rw [eq]
    exact (integrable_const (μ:=μ) (1:ℝ)).indicator he
  have hf (σ) : f (localSpins V σ)=∑ a,f a*I a σ := by simp [I,mul_ite,eq_comm]
  simp_rw [hf]
  rw [integral_finsetSum _ (fun a _ => (hI a).const_mul _),
    integral_finsetSum _ (fun a _ => (conditional_integrable x y V a).const_mul _)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_const_mul,integral_const_mul]
  congr 1
  change (∫ σ,(if (fun i : V => σ i)=a then (1:ℝ) else 0) ∂μ)=_
  simpa only [Measure.restrict_univ] using hg.2.2 V a univ MeasurableSet.univ (by simp)

def boundaryMean (x y : ℝ) (V : Finset LatticeSite) (ξ : External.Configuration) (f : (V→Bool)→ℝ) :=
  ∑ a,f a*External.conditionalWeight x y V ξ a

theorem sandwich_local {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    {μ : Measure External.Configuration} (hg : External.homogeneousGibbs x y μ)
    (V : Finset LatticeSite) (f : (V→Bool)→ℝ) (hf : Monotone f) :
    boundaryMean x y V (fun _ => false) f≤∫ σ,f (localSpins V σ) ∂μ ∧
    (∫ σ,f (localSpins V σ) ∂μ)≤boundaryMean x y V (fun _ => true) f := by
  let _ := hg.1
  rw [gibbs_local_expectation hg V f]
  have hi : Integrable (fun ξ => ∑ a,f a*External.conditionalWeight x y V ξ a) μ :=
    integrable_finsetSum _ (fun a _ => (conditional_integrable x y V a).const_mul _)
  have hleft (ξ : External.Configuration) := physical_boundary_order hx hy (show (fun _ => false)≤ξ from fun i => Bool.false_le _) f hf
  have hright (ξ : External.Configuration) := physical_boundary_order hx hy (show ξ≤(fun _ => true) from fun i => Bool.le_true _) f hf
  unfold boundaryMean
  exact ⟨by simpa only [integral_const,probReal_univ,one_smul] using integral_mono (integrable_const _) hi hleft,
    by simpa only [integral_const,probReal_univ,one_smul] using integral_mono hi (integrable_const _) hright⟩

theorem plus_splice {V : Finset LatticeSite} (a : V→Bool) (v : LatticeSite) :
    External.spin (External.splice V (fun _ => true) a) v=plusSpin a v := by
  by_cases h : v∈V <;> simp [External.spin,External.splice,plusSpin,h]

theorem plus_weight_eq (x y : ℝ) (V : Finset LatticeSite) (a : V→Bool) :
    External.conditionalWeight x y V (fun _ => true) a=isingWeight V 1 x y (fun _ => 0) a := by
  have he (b : V→Bool) : External.finiteLocalEnergy x y V (External.splice V (fun _ => true) b)=
      isingHamiltonian V x y (fun _ => 0) b := by simp [External.finiteLocalEnergy,isingHamiltonian,plus_splice,fieldObservable]
  simp [External.conditionalWeight,isingWeight,isingPartition,he]

theorem plus_boundaryMean (x y : ℝ) (V : Finset LatticeSite) (f : (V→Bool)→ℝ) :
    boundaryMean x y V (fun _ => true) f=isingExpectation V 1 x y (fun _ => 0) f := by
  simp only [boundaryMean,plus_weight_eq,isingExpectation,IsingBulk.Anisotropic.PhysicalField.mean]
  exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)

end LinIsing.UISDC.Gibbs
