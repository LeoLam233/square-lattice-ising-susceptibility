import IsingCommon.StateCoupled

/-! A single Hamiltonian for free, plus and every signed exterior. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

abbrev Exterior := Option Configuration
def top : Exterior := some (fun _=>true)
def field (b : Exterior) (i : Λ) : ℝ :=
  match b with
  | none => 0
  | some ξ => spin ξ i

theorem field_abs (b : Exterior) (i : Λ) : |field b i|≤1 := by
  cases b with
  | none => simp [field]
  | some ξ => cases h : ξ i <;> simp [field,spin,h]

variable {D : Finset Λ} {x y : ℝ}

def site (D : Finset Λ) (b : Exterior) (i : Λ) : Obs D :=
  fun σ=>if h : i∈D then sgn σ ⟨i,h⟩ else field b i

theorem site_inside {i : Λ} (hi : i∈D) (b : Exterior) :
    site D b i = fun σ => sgn σ ⟨i,hi⟩ := by funext σ; simp [site,hi]

theorem site_abs (b : Exterior) (i : Λ) (σ : D→Bool) :
    |site D b i σ|≤1 := by
  by_cases hi : i∈D
  · rw [site_inside hi]
    cases h : σ ⟨i,hi⟩ <;> simp [sgn,h]
  simpa only [site,dite_eq_right hi] using field_abs b i

theorem site_top (i : Λ) (σ : D→Bool) : site D top i σ = plusSpin σ i := by
  simp [site,sgn,plusSpin,top,field,spin]

theorem site_some (i : Λ) (ξ : Configuration) (σ : D→Bool) :
    site D (some ξ) i σ = spin (splice D ξ σ) i := by
  by_cases hi : i∈D <;> simp [site,sgn,splice,field,spin,hi]

theorem site_coupled (b : Exterior) (i : Λ) :
    Coupled (site D top i) (site D b i) := by
  by_cases hi : i∈D
  · rw [site_inside hi,site_inside hi]
    exact same (Positive.spin _)
  unfold site
  simpa only [dite_eq_right hi,top,field,spin,ite_true] using
    (Coupled.const (V:=D) (field_abs b i))

def link (D : Finset Λ) (b : Exterior) (i d : Λ) : Obs D :=
  fun σ=>site D b i σ * site D b (i+d) σ

def strand (D : Finset Λ) (b : Exterior) (d : Λ) : Obs D :=
  fun σ=>∑ i∈anchors D d,link D b i d σ

def energy (D : Finset Λ) (b : Exterior) (x y : ℝ) : Obs D :=
  fun σ=> x*strand D b east σ+y*strand D b north σ

theorem energy_top (D : Finset Λ) (x y : ℝ) : energy D top x y = fixed D x y := by
  funext σ
  simp only [energy,strand,link,site_top,fixed,plusPart]

theorem energy_some (D : Finset Λ) (ξ : Configuration) (x y : ℝ) :
    energy D (some ξ) x y = physicalLogWeight x y D ξ := by
  funext σ
  simp [energy,strand,link,site_some,physicalLogWeight,finiteLocalEnergy,east_anchors,north_anchors]
  simp [east,north,Prod.add_def]
  ring

theorem strand_none (D : Finset Λ) (d : Λ) (σ : D→Bool) :
    strand D none d σ = freePart D d σ := by
  have hi : Edges.inner D d ⊆ anchors D d := fun i h=>mem_anchors.mpr (.inl (Finset.mem_filter.mp h).1)
  rw [strand,←Finset.sum_subset hi (by
    intro i _ hn
    simp only [Edges.inner,Finset.mem_filter] at hn
    by_cases h : i∈D
    · have hn' : i+d∉D := fun e=>hn ⟨h,e⟩
      simp [link,site,hn',field]
    simp [link,site,h,field])]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hi
  simp only [link,site_inside ha,site_inside hb,plusSpin,dite_eq_left ha,dite_eq_left hb,sgn]

theorem energy_none (D : Finset Λ) (x y : ℝ) : energy D none x y = free D x y := by
  funext σ
  simp only [energy,strand_none,free]

theorem strand_coupled (b : Exterior) (d : Λ) :
    Coupled (strand D top d) (strand D b d) :=
  Coupled.sum (anchors D d) (fun i=>link D top i d) (fun i=>link D b i d)
    (fun i _=>(site_coupled b i).mul (site_coupled b (i+d)))

theorem energy_coupled (hx : 0≤x) (hy : 0≤y) (D : Finset Λ) (b : Exterior) :
    Coupled (energy D top x y) (energy D b x y) :=
  ((same (Positive.const hx)).mul (strand_coupled b east)).add
    ((same (Positive.const hy)).mul (strand_coupled b north))

end
end LinIsing.UISDC.RealSpin.Equality

