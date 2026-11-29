import IsingCommon.UISDCGibbsSpinFlip

/-! Conditioning a larger physical box on the spins outside an inner
box leaves exactly the inner DLR kernel. This is the finite exhaustion
used to compare plus one-site expectations in shifted squares. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Set Finset BoundaryJets.Physical
open scoped BigOperators

def mergeSpins {V W : Finset LatticeSite} (a : V→Bool) (t : ↥(W\V)→Bool) (j : W) : Bool :=
  if h : j.val∈V then a ⟨j,h⟩ else t ⟨j,Finset.mem_sdiff.mpr ⟨j.property,h⟩⟩

def spinSplit {V W : Finset LatticeSite} (h : V⊆W) :
    ((V→Bool)×(↥(W\V)→Bool))≃(W→Bool) where
  toFun z := mergeSpins z.1 z.2
  invFun b := (fun i => b ⟨i,h i.property⟩,fun i => b ⟨i,(Finset.mem_sdiff.mp i.property).1⟩)
  left_inv z := by
    rcases z with ⟨a,t⟩
    apply Prod.ext
    · funext i
      simp [mergeSpins,i.property]
    · funext i
      simp [mergeSpins,(Finset.mem_sdiff.mp i.property).2]
  right_inv b := by
    funext j
    by_cases h : j.val∈V <;> simp [mergeSpins,h]

def exteriorSpins {W V : Finset LatticeSite} (ξ : External.Configuration) (t : ↥(W\V)→Bool) :=
  External.splice (W\V) ξ t

theorem spliced_merge {V W : Finset LatticeSite} (h : V⊆W) (ξ : External.Configuration)
    (a : V→Bool) (t : ↥(W\V)→Bool) :
    External.splice W ξ (mergeSpins a t)=External.splice V (exteriorSpins (V:=V) (W:=W) ξ t) a := by
  funext i
  by_cases hv : i∈V
  · simp [External.splice,mergeSpins,hv,h hv]
  · by_cases hw : i∈W <;> simp [External.splice,mergeSpins,exteriorSpins,hv,hw]

theorem horizontal_incident {V : Finset LatticeSite} {i : LatticeSite} :
    i∈horizontalBondAnchors V ↔ i∈V ∨ (i.1+1,i.2)∈V := by
  simp only [horizontalBondAnchors,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro (h|⟨z,hz,he⟩)
    · exact Or.inl h
    · right;subst i;simpa only [sub_add_cancel] using hz
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨(i.1+1,i.2),h,by ext <;> simp⟩

theorem vertical_incident {V : Finset LatticeSite} {i : LatticeSite} :
    i∈verticalBondAnchors V ↔ i∈V ∨ (i.1,i.2+1)∈V := by
  simp only [verticalBondAnchors,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro (h|⟨z,hz,he⟩)
    · exact Or.inl h
    · right;subst i;simpa only [sub_add_cancel] using hz
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨(i.1,i.2+1),h,by ext <;> simp⟩

def omittedBonds (x y : ℝ) (V W : Finset LatticeSite) (ζ : External.Configuration) :=
  x*(∑ i∈horizontalBondAnchors W\horizontalBondAnchors V,External.spin ζ i*External.spin ζ (i.1+1,i.2))+
  y*(∑ i∈verticalBondAnchors W\verticalBondAnchors V,External.spin ζ i*External.spin ζ (i.1,i.2+1))

theorem boundary_energy_decomposition {V W : Finset LatticeSite} (h : V⊆W) (x y : ℝ)
    (ξ : External.Configuration) (a : V→Bool) (t : ↥(W\V)→Bool) :
    physicalLogWeight x y W ξ (mergeSpins a t)=
      physicalLogWeight x y V (exteriorSpins (V:=V) (W:=W) ξ t) a+omittedBonds x y V W (exteriorSpins (V:=V) (W:=W) ξ t) := by
  let ζ := exteriorSpins (V:=V) (W:=W) ξ t
  let σ := External.splice V ζ a
  have hm : horizontalBondAnchors V⊆horizontalBondAnchors W :=
    fun i hi => horizontal_incident.mpr ((horizontal_incident.mp hi).imp (fun hh => h hh) (fun hh => h hh))
  have hn : verticalBondAnchors V⊆verticalBondAnchors W :=
    fun i hi => vertical_incident.mpr ((vertical_incident.mp hi).imp (fun hh => h hh) (fun hh => h hh))
  have ho (i : LatticeSite) (hi : i∉V) : External.spin σ i=External.spin ζ i := by
    simp [σ,External.spin,External.splice,hi]
  have he (A B : Finset LatticeSite) (T : LatticeSite→LatticeSite) (hs : A⊆B)
      (ha : ∀ {i},i∈A ↔ i∈V ∨ T i∈V) :
      (∑ i∈B,External.spin σ i*External.spin σ (T i)) =
      (∑ i∈A,External.spin σ i*External.spin σ (T i))+
      ∑ i∈B\A,External.spin ζ i*External.spin ζ (T i) := by
    rw [←Finset.sum_sdiff hs (f:=fun i => External.spin σ i*External.spin σ (T i)),add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hp := not_or.mp (mt ha.mpr (Finset.mem_sdiff.mp hi).2)
    rw [ho i hp.1,ho _ hp.2]
  have heh := he _ _ (fun i => (i.1+1,i.2)) hm (fun {_} => horizontal_incident)
  have hev := he _ _ (fun i => (i.1,i.2+1)) hn (fun {_} => vertical_incident)
  unfold physicalLogWeight External.finiteLocalEnergy omittedBonds
  rw [spliced_merge h]
  change -(-x*(∑ i∈horizontalBondAnchors W,External.spin σ i*External.spin σ (i.1+1,i.2))-
    y*(∑ i∈verticalBondAnchors W,External.spin σ i*External.spin σ (i.1,i.2+1)))=_
  rw [heh,hev]
  ring

end LinIsing.UISDC.Gibbs
