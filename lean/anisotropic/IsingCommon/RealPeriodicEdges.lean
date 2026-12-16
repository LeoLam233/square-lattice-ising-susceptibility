import IsingCommon.RealSubsystem
import IsingCommon.ManuscriptPeriodicModel
import IsingCommon.UISDCGibbsNestedBoxes

/-!
# An embedded square in an even rectangular torus

Both oriented bond sets are counted once. The same algebra works for a
non-square finite set with any one-step displacement. The pinned constant
is independent of the interior configuration.
-/
namespace LinIsing.UISDC.RealSpin.Edges
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs
open scoped BigOperators

abbrev Λ := LatticeSite
def east : Λ := (1,0)
def north : Λ := (0,1)
def inner (D : Finset Λ) (d : Λ) := D.filter fun i => i + d ∈ D
def anchors (D : Finset Λ) (d : Λ) := D ∪ D.image (· - d)
def surround (D : Finset Λ) (d : Λ) := anchors D d ∪ (anchors D d).image (· + d)
def collar (D : Finset Λ) := surround D east ∪ surround D north

theorem mem_anchors {i d : Λ} {D : Finset Λ} :
    i ∈ anchors D d ↔ i ∈ D ∨ i+d ∈ D := by
  simp only [anchors, Finset.mem_union, Finset.mem_image, sub_eq_iff_eq_add]
  rw [show (∃ a ∈ D, a = i+d) ↔ i+d ∈ D by simp]

theorem east_anchors (D : Finset Λ) : anchors D east = horizontalBondAnchors D := by
  ext i
  rw [mem_anchors, horizontal_incident]
  simp [east, Prod.add_def]

theorem north_anchors (D : Finset Λ) : anchors D north = verticalBondAnchors D := by
  ext i
  rw [mem_anchors, vertical_incident]
  simp [north, Prod.add_def]

theorem inside {D : Finset Λ} (d : Λ) : D ⊆ surround D d := by
  intro i hi
  exact Finset.mem_union_left _ (mem_anchors.mpr (Or.inl hi))

theorem inside_collar (D : Finset Λ) : D ⊆ collar D :=
  (inside east).trans Finset.subset_union_left

def freePart (D : Finset Λ) (d : Λ) (σ : D → Bool) :=
  ∑ i ∈ inner D d, plusSpin σ i * plusSpin σ (i + d)

def plusPart (D : Finset Λ) (d : Λ) (σ : D → Bool) :=
  ∑ i ∈ anchors D d, plusSpin σ i * plusSpin σ (i + d)

def free (D : Finset Λ) (x y : ℝ) (σ : D → Bool) :=
  x * freePart D east σ + y * freePart D north σ

def fixed (D : Finset Λ) (x y : ℝ) (σ : D → Bool) :=
  x * plusPart D east σ + y * plusPart D north σ

theorem fixed_eq (D : Finset Λ) (x y : ℝ) (σ : D → Bool) :
    fixed D x y σ = - 1 * isingHamiltonian D x y (fun _ => 0) σ := by
  simp [fixed, plusPart, east_anchors, north_anchors, isingHamiltonian, fieldObservable]
  simp [east,north,Prod.add_def]
  ring

theorem free_weight (x y : ℝ) (R : ℕ) (σ : squareBox R → Bool) :
    Real.exp (free (squareBox R) x y σ) =
      Real.exp (x * ∑ i ∈ squareBox R, if (i.1 + 1,i.2) ∈ squareBox R then
        plusSpin σ i * plusSpin σ (i.1+1,i.2) else 0) *
      Real.exp (y * ∑ i ∈ squareBox R, if (i.1,i.2 + 1) ∈ squareBox R then
        plusSpin σ i * plusSpin σ (i.1,i.2+1) else 0) := by
  simp only [free, freePart, inner, Finset.sum_filter, east, north, Prod.add_def, add_zero,
    Real.exp_add]

variable {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]

def bond (d i : W) (σ : W → Bool) := sgn σ i * sgn σ (i + d)
def dir (d : W) (σ : W → Bool) := ∑ i : W, bond d i σ
def periodic (φ : Λ →+ W) (x y : ℝ) (σ : W → Bool) :=
  x * dir (φ east) σ + y * dir (φ north) σ

theorem bond_pos (d i : W) : Positive (bond d i) :=
  (Positive.spin i).mul (Positive.spin (i+d))

theorem dir_pos (d : W) : Positive (dir d) :=
  Positive.sum Finset.univ _ (fun i _ => bond_pos d i)

theorem periodic_pos (φ : Λ →+ W) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Positive (periodic φ x y) :=
  ((Positive.const hx).mul (dir_pos _)).add ((Positive.const hy).mul (dir_pos _))

def incl (D : Finset Λ) (φ : Λ →+ W) (h : Set.InjOn φ (↑D : Set Λ)) : D ↪ W :=
  ⟨fun i => φ i, fun i j e => Subtype.ext (h i.property j.property e)⟩

omit [DecidableEq W] [Fintype W] in
theorem pull_spin (D : Finset Λ) (φ : Λ →+ W) (h : Set.InjOn φ (↑D : Set Λ))
    (σ : W → Bool) (i : Λ) (hi : i ∈ D) :
    plusSpin (σ ∘ incl D φ h) i = sgn σ (φ i) := by
  simp [plusSpin,hi,sgn,incl]
  rfl

omit [Fintype W] in
theorem freePart_pull (D : Finset Λ) (φ : Λ →+ W) (h : Set.InjOn φ (↑D : Set Λ))
    (d : Λ) (σ : W → Bool) :
    freePart D d (σ ∘ incl D φ h) =
      ∑ j ∈ (inner D d).image φ, bond (φ d) j σ := by
  unfold inner freePart
  rw [Finset.sum_image (fun i hi j hj e =>
    h (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 e)]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
  rw [pull_spin _ _ _ _ _ h₁, pull_spin _ _ _ _ _ h₂, map_add]
  rfl

theorem freePart_pos (D : Finset Λ) (φ : Λ →+ W) (h : Set.InjOn φ (↑D : Set Λ)) (d : Λ) :
    Positive (fun σ => freePart D d (σ ∘ incl D φ h)) := by
  simp_rw [freePart_pull]
  exact Positive.sum _ _ (fun i _ => bond_pos _ i)

theorem deleted_pos (D : Finset Λ) (φ : Λ →+ W) (h : Set.InjOn φ (↑D : Set Λ)) (d : Λ) :
    Positive (fun σ => dir (φ d) σ - freePart D d (σ ∘ incl D φ h)) := by
  let S := (inner D d).image φ
  have he : (fun σ => dir (φ d) σ - freePart D d (σ ∘ incl D φ h)) =
      (fun σ => ∑ j ∈ Finset.univ \ S, bond (φ d) j σ) := by
    funext σ
    rw [freePart_pull, Finset.sum_sdiff_eq_sub (Finset.subset_univ S)]
    rfl
  rw [he]
  exact Positive.sum _ _ (fun i _ => bond_pos _ i)

theorem free_pos (D : Finset Λ) (φ : Λ →+ W) (h : Set.InjOn φ (↑D : Set Λ))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : Positive (fun σ => free D x y (σ ∘ incl D φ h)) :=
  ((Positive.const hx).mul (freePart_pos D φ h east)).add
    ((Positive.const hy).mul (freePart_pos D φ h north))

theorem extra_pos (D : Finset Λ) (φ : Λ →+ W) (h : Set.InjOn φ (↑D : Set Λ))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Positive (fun σ => periodic φ x y σ - free D x y (σ ∘ incl D φ h)) := by
  have hh := ((Positive.const hx).mul (deleted_pos D φ h east)).add
    ((Positive.const hy).mul (deleted_pos D φ h north))
  convert hh using 1
  funext σ
  unfold periodic free
  ring

omit [Fintype W] in
theorem paste_value (D : Finset Λ) (φ : Λ →+ W) (h : Set.InjOn φ (↑D : Set Λ))
    (a : D → Bool) (j : Λ) (hj : ∀ i ∈ D, φ i = φ j → i = j) :
    sgn (paste (incl D φ h) a (fun _ => true)) (φ j) = plusSpin a j := by
  by_cases hm : j ∈ D
  · have e := paste_inner (incl D φ h) a (fun _ => true) ⟨j,hm⟩
    change paste _ a _ (φ j) = a ⟨j,hm⟩ at e
    simp [sgn,e,plusSpin,hm]
  · have he : φ j ∉ Set.range (incl D φ h) := by
      rintro ⟨i, hi⟩
      exact hm ((hj i i.property hi) ▸ i.property)
    simp [sgn,paste_outer _ _ _ _ he,plusSpin,hm]

omit [Fintype W] in
theorem omitted (D : Finset Λ) (d : Λ) (φ : Λ →+ W) (h : Set.InjOn φ (↑D : Set Λ))
    (a : D → Bool) {j : W} (hj : j ∉ (anchors D d).image φ) :
    bond (φ d) j (paste (incl D φ h) a (fun _ => true)) = 1 := by
  have h₁ : j ∉ Set.range (incl D φ h) := by
    rintro ⟨i,rfl⟩
    exact hj (Finset.mem_image.mpr ⟨i, mem_anchors.mpr (Or.inl i.property), rfl⟩)
  have h₂ : j + φ d ∉ Set.range (incl D φ h) := by
    rintro ⟨i,hi⟩
    change φ i.val = j + φ d at hi
    apply hj
    refine Finset.mem_image.mpr ⟨i.val - d, mem_anchors.mpr (Or.inr ?_), ?_⟩
    · simp
    · rw [map_sub, hi, add_sub_cancel_right]
  simp [bond,sgn,paste_outer _ _ _ _ h₁,paste_outer _ _ _ _ h₂]

def fee (D : Finset Λ) (d : Λ) (φ : Λ →+ W) : ℝ :=
  ((Finset.univ \ (anchors D d).image φ).card : ℝ)

theorem pinned_dir (D : Finset Λ) (d : Λ) (φ : Λ →+ W) (h : Set.InjOn φ (↑D : Set Λ))
    (hs : Set.InjOn φ (↑(surround D d) : Set Λ)) (a : D → Bool) :
    dir (φ d) (paste (incl D φ h) a (fun _ => true)) =
      plusPart D d a + fee D d φ := by
  let S := (anchors D d).image φ
  let F := fun j => bond (φ d) j (paste (incl D φ h) a (fun _ => true))
  have h₁ : ∑ j ∈ S, F j = plusPart D d a := by
    unfold S
    rw [Finset.sum_image (fun _ hi _ hj h' =>
      hs (Finset.mem_union_left _ hi) (Finset.mem_union_left _ hj) h')]
    apply Finset.sum_congr rfl
    intro i hi
    have ha : i ∈ surround D d := Finset.mem_union_left _ hi
    have hb : i+d ∈ surround D d := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
    unfold F bond
    rw [← map_add, paste_value D φ h a _ (fun _ hj e => hs (inside d hj) ha e),
      paste_value D φ h a _ (fun _ hj e => hs (inside d hj) hb e)]
  have h₂ : ∑ j ∈ Finset.univ \ S, F j = fee D d φ := by
    have e : ∑ j ∈ Finset.univ \ S, F j = ∑ _j ∈ Finset.univ \ S, (1:ℝ) :=
      Finset.sum_congr rfl (fun _ hj => omitted D d φ h a (Finset.mem_sdiff.mp hj).2)
    simpa [fee,S] using e
  rw [← h₁, ← h₂, add_comm]
  exact (Finset.sum_sdiff (Finset.subset_univ S) (f:=F)).symm

theorem pinned_periodic (D : Finset Λ) (φ : Λ →+ W) (h : Set.InjOn φ (↑D : Set Λ))
    (hc : Set.InjOn φ (↑(collar D) : Set Λ)) (x y : ℝ) (a : D → Bool) :
    periodic φ x y (paste (incl D φ h) a (fun _ => true)) =
      fixed D x y a + (x * fee D east φ + y * fee D north φ) := by
  unfold periodic fixed
  rw [pinned_dir D east φ h (hc.mono (fun _ hi => Finset.mem_union_left _ hi)),
    pinned_dir D north φ h (hc.mono (fun _ hi => Finset.mem_union_right _ hi))]
  ring

end
end LinIsing.UISDC.RealSpin.Edges
