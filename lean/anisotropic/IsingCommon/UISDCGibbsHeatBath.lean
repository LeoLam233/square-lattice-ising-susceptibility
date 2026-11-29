import IsingCommon.UISDCGibbsBoundaryOrder

/-! Single-spin heat-bath monotonicity for the horizontal and vertical
bonds of the physical finite-volume Hamiltonian with arbitrary exterior. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Set Finset BoundaryJets.Physical
open scoped BigOperators

def physicalLogWeight (x y : ℝ) (V : Finset LatticeSite) (ξ : External.Configuration) (a : V→Bool) :=
  -External.finiteLocalEnergy x y V (External.splice V ξ a)

theorem spin_order {σ τ : External.Configuration} (h : σ≤τ) (p : LatticeSite) :
    External.spin σ p≤External.spin τ p := by
  have hp := h p
  cases hx : σ p <;> cases hy : τ p <;> simp_all [External.spin]
  exact ((by decide : ¬(true≤false)) hp).elim

theorem splice_order {V : Finset LatticeSite} {ξ ζ : External.Configuration} {a b : V→Bool}
    (he : ξ≤ζ) (hi : a≤b) : External.splice V ξ a≤External.splice V ζ b := by
  intro p
  by_cases hp : p∈V
  · simpa only [External.splice,dite_eq_left hp] using hi ⟨p,hp⟩
  · simpa only [External.splice,dite_eq_right hp] using he p

theorem splice_raise {V : Finset LatticeSite} (ξ : External.Configuration) (a : V→Bool) (p : V) :
    External.splice V ξ (raiseSites {p} a)=raiseSites {p.val} (External.splice V ξ a) := by
  funext i
  by_cases hi : i=p.val
  · subst i
    simp [External.splice,p.property,raiseSites]
  · by_cases hV : i∈V
    · have he : (⟨i,hV⟩:V)≠p := fun hh => hi (congrArg Subtype.val hh)
      simp [External.splice,raiseSites,hV,hi,he]
    · simp [External.splice,raiseSites,hV,hi]

theorem spin_raise_self (p : LatticeSite) (σ : External.Configuration) : External.spin (raiseSites {p} σ) p=1 := by simp [External.spin,raiseSites]

theorem spin_raise_other (p j : LatticeSite) (h : j≠p) (σ : External.Configuration) :
    External.spin (raiseSites {p} σ) j=External.spin σ j := by simp [External.spin,raiseSites,h]

def bondIncrement (p i j : LatticeSite) (σ : External.Configuration) :=
  External.spin (raiseSites {p} σ) i * External.spin (raiseSites {p} σ) j -
    External.spin σ i*External.spin σ j

/-- Each affected bond contributes twice its neighbor spin. -/
theorem bond_increment_order {σ τ : External.Configuration} (p i j : LatticeSite)
    (ho : σ≤τ) (hσ : σ p=false) (hτ : τ p=false) : bondIncrement p i j σ≤bondIncrement p i j τ := by
  by_cases hi : i=p <;> by_cases hj : j=p
  · subst i
    subst j
    simp [bondIncrement,External.spin,raiseSites,hσ,hτ]
  · subst i
    have h := spin_order ho j
    have h₁ : External.spin σ p = -1 := by simp [External.spin,hσ]
    have h₂ : External.spin τ p = -1 := by simp [External.spin,hτ]
    simp only [bondIncrement,spin_raise_self,spin_raise_other p j hj,h₁,h₂,one_mul,neg_one_mul,sub_neg_eq_add]
    exact add_le_add h h
  · subst j
    have h := spin_order ho i
    simp [bondIncrement,External.spin,raiseSites,hi,hσ,hτ]
    unfold External.spin at h
    linarith
  · simp [bondIncrement,External.spin,raiseSites,hi,hj]

theorem log_increment (x y : ℝ) (V : Finset LatticeSite) (ξ : External.Configuration) (a : V→Bool) (p : V) :
    physicalLogWeight x y V ξ (raiseSites {p} a)-physicalLogWeight x y V ξ a=
      x*(∑ i∈horizontalBondAnchors V,bondIncrement p i (i.1+1,i.2) (External.splice V ξ a))+
      y*(∑ i∈verticalBondAnchors V,bondIncrement p i (i.1,i.2+1) (External.splice V ξ a)) := by
  simp only [physicalLogWeight,External.finiteLocalEnergy,splice_raise,bondIncrement,Finset.sum_sub_distrib]
  ring

theorem physical_single_update {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    {V : Finset LatticeSite} {ξ ζ : External.Configuration} (hb : ξ≤ζ) {a b : V→Bool}
    (hi : a≤b) (p : V) (ha : a p=false) (hb' : b p=false) :
    singleUpdate (physicalLogWeight x y V ξ) a p≤singleUpdate (physicalLogWeight x y V ζ) b p := by
  rw [single_update_eq,single_update_eq,heatProbability_le,log_increment,log_increment]
  have hh := splice_order hb hi
  have h₁ : External.splice V ξ a p=false := by simpa only [External.splice,dite_eq_left p.property] using ha
  have h₂ : External.splice V ζ b p=false := by simpa only [External.splice,dite_eq_left p.property] using hb'
  exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => bond_increment_order p i _ hh h₁ h₂)) hx)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => bond_increment_order p i _ hh h₁ h₂)) hy)

theorem physical_boundary_order {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    {V : Finset LatticeSite} {ξ ζ : External.Configuration} (hb : ξ≤ζ) (f : (V→Bool)→ℝ) (hf : Monotone f) :
    ∑ a,f a*External.conditionalWeight x y V ξ a≤∑ a,f a*External.conditionalWeight x y V ζ a :=
  monotone_expectation_of_updates _ _ (fun _ _ hi p ha hb' => physical_single_update hx hy hb hi p ha hb') f hf

end LinIsing.UISDC.Gibbs
