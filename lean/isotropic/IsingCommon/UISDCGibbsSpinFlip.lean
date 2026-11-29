import IsingCommon.UISDCGibbsLocalLaw

/-! Physical spin inversion on every finite local law. At the origin the
two extremal boundary expectations converge to ± the published plus mean. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Set Filter MeasureTheory BoundaryJets.Physical
open scoped Topology BigOperators

def flip {ι : Type*} (a : ι→Bool) : ι→Bool := fun i => !(a i)

theorem flip_twice {ι : Type*} (a : ι→Bool) : flip (flip a)=a := by
  funext i
  simp [flip]

def flipEquiv (ι : Type*) : (ι→Bool)≃(ι→Bool) where
  toFun := flip
  invFun := flip
  left_inv a := by funext i;simp [flip]
  right_inv a := by funext i;simp [flip]

theorem flip_spin (σ : External.Configuration) (v : LatticeSite) : External.spin (flip σ) v= -External.spin σ v := by
  cases h : σ v <;> simp [flip,External.spin,h]

theorem flip_splice (V : Finset LatticeSite) (ξ : External.Configuration) (a : V→Bool) :
    External.splice V (flip ξ) (flip a)=flip (External.splice V ξ a) := by
  funext i
  by_cases hi : i∈V <;> simp [External.splice,flip,hi]

theorem physicalLogWeight_flip (x y : ℝ) (V : Finset LatticeSite) (ξ : External.Configuration) (a : V→Bool) :
    physicalLogWeight x y V (flip ξ) (flip a)=physicalLogWeight x y V ξ a := by
  simp [physicalLogWeight,External.finiteLocalEnergy,flip_splice,flip_spin]

theorem conditional_flip (x y : ℝ) (V : Finset LatticeSite) (ξ : External.Configuration) (a : V→Bool) :
    External.conditionalWeight x y V (flip ξ) (flip a)=External.conditionalWeight x y V ξ a := by
  change boltzmann (physicalLogWeight x y V (flip ξ)) (flip a)=boltzmann (physicalLogWeight x y V ξ) a
  unfold boltzmann
  rw [physicalLogWeight_flip]
  congr 1
  exact Fintype.sum_equiv (flipEquiv V) _ _ (fun b => by
    change Real.exp (physicalLogWeight x y V (flip ξ) b)=Real.exp (physicalLogWeight x y V ξ (flip b))
    rw [←physicalLogWeight_flip x y V ξ (flip b)]
    rw [flip_twice])

theorem minus_boundaryMean (x y : ℝ) (V : Finset LatticeSite) (f : (V→Bool)→ℝ) :
    boundaryMean x y V (fun _ => false) f=boundaryMean x y V (fun _ => true) (fun a => f (flip a)) := by
  unfold boundaryMean
  symm
  apply Fintype.sum_equiv (flipEquiv V)
  intro a
  change _=f (flip a)*External.conditionalWeight x y V (fun _ => false) (flip a)
  rw [show (fun _ : LatticeSite => false)=flip (fun _ => true) from rfl,conditional_flip]

def localSpin {V : Finset LatticeSite} (v : V) (a : V→Bool) : ℝ := if a v then 1 else -1

theorem localSpin_monotone {V : Finset LatticeSite} (v : V) : Monotone (localSpin v) := by
  intro a b hab
  have h := hab v
  cases ha : a v <;> cases hb : b v <;> norm_num [localSpin,ha,hb] at h ⊢
  exact ((by decide : ¬(true≤false)) h).elim

theorem square_origin (L : ℕ) : (0:LatticeSite)∈squareBox L := by change ((0:ℤ),(0:ℤ))∈squareBox L;simp [squareBox]

theorem single_site_sandwich {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    {μ : Measure External.Configuration} (hg : External.homogeneousGibbs x y μ) (L : ℕ) :
    -External.plusMean x y L≤∫ σ,External.spin σ 0 ∂μ ∧ (∫ σ,External.spin σ 0 ∂μ)≤External.plusMean x y L := by
  let V := squareBox L
  let v : V := ⟨0,square_origin L⟩
  have h := sandwich_local hx hy hg V (localSpin v) (localSpin_monotone v)
  have hp : boundaryMean x y V (fun _ => true) (localSpin v)=External.plusMean x y L := by
    rw [plus_boundaryMean]
    apply congrArg (isingExpectation V 1 x y (fun _ => 0))
    funext a
    simp [localSpin,plusSpin,v,V,square_origin L,show ((0,0):LatticeSite)=0 from rfl]
  have hn : boundaryMean x y V (fun _ => false) (localSpin v)= -External.plusMean x y L := by
    rw [minus_boundaryMean,←hp]
    unfold boundaryMean
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    cases ha : a v <;> simp [localSpin,flip,ha]
  rw [hp,hn] at h
  exact h

theorem infinite_one_site_bound {x y M : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hM : Tendsto (External.plusMean x y) atTop (𝓝 M))
    {μ : Measure External.Configuration} (hg : External.homogeneousGibbs x y μ) :
    |∫ σ,External.spin σ 0 ∂μ|≤M := by
  rw [abs_le]
  exact ⟨le_of_tendsto hM.neg (Eventually.of_forall (fun L => (single_site_sandwich hx hy hg L).1)),
      ge_of_tendsto hM (Eventually.of_forall (fun L => (single_site_sandwich hx hy hg L).2))⟩

end LinIsing.UISDC.Gibbs
