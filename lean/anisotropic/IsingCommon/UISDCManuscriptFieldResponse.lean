import IsingCommon.UISDCGraphGHS
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Order.MonotoneConvergence
import IsingCommon.UISDCPhysicalIdentification

/-! The uniform energy-field derivative of the actual anisotropic plus state.
Limits on finite cylinders and finite local field tilts use the same plus boundary. -/

/- UISDCFieldPinningSupport -/

/-! Actual finite-plus conditioning, pin release and the covariance upper bound,
for manuscript lines 1191–1204. Per-declaration source and use are recorded in
workers/B/field-pinning-reuse.tsv. -/
namespace BoundaryJets.Physical
noncomputable section
open Set Filter
open scoped Topology BigOperators
open IsingBulk.Anisotropic.PhysicalField
def maximizingConditionalMean {Ω : Type*} [Fintype Ω]
    (p A S : Ω → ℝ) (M : ℝ) : ℝ :=
  (∑ σ, if S σ = M then p σ * A σ else 0) /
    (∑ σ, if S σ = M then p σ else 0)

theorem tiltedMean_sub_max {Ω : Type*} [Fintype Ω]
    (β M u : ℝ) (p A S : Ω → ℝ) :
    tiltedMean β p A S u =
      (∑ σ, p σ * A σ * Real.exp ((β * (S σ - M)) * u)) /
        (∑ σ, p σ * Real.exp ((β * (S σ - M)) * u)) := by
  have he (σ : Ω) : Real.exp ((β * S σ) * u) =
      Real.exp ((β * (S σ - M)) * u) * Real.exp ((β * M) * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold tiltedMean
  simp_rw [he, ← mul_assoc]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero _)

/-- Finite exponential tilting concentrates on precisely the maximizers of
the field observable. All normalizations are retained in the limit. -/
theorem tiltedMean_tendsto_maximizing_conditional {Ω : Type*} [Fintype Ω]
    {β : ℝ} (hβ : 0 < β) (p A S : Ω → ℝ) (M : ℝ)
    (hp : ∀ σ, 0 < p σ) (hS : ∀ σ, S σ ≤ M) (hatt : ∃ σ, S σ = M) :
    Tendsto (tiltedMean β p A S) atTop (𝓝 (maximizingConditionalMean p A S M)) := by
  have he (σ : Ω) : Tendsto (fun u : ℝ => Real.exp ((β * (S σ - M)) * u)) atTop
      (𝓝 (if S σ = M then 1 else 0)) := by
    by_cases hs : S σ = M
    · simpa only [hs, sub_self, mul_zero, zero_mul, Real.exp_zero, ite_true] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1))
    · have hneg : β * (S σ - M) < 0 := mul_neg_of_pos_of_neg hβ (sub_neg.mpr
        (lt_of_le_of_ne (hS σ) hs))
      simpa only [hs, ite_false, Function.comp_def, id_eq] using Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg hneg)
  have hnum : Tendsto
      (fun u : ℝ => ∑ σ, p σ * A σ * Real.exp ((β * (S σ - M)) * u)) atTop
      (𝓝 (∑ σ, if S σ = M then p σ * A σ else 0)) := by
    simpa only [mul_ite, mul_one, mul_zero] using
      tendsto_finsetSum Finset.univ (fun σ _ => (he σ).const_mul (p σ * A σ))
  have hden : Tendsto
      (fun u : ℝ => ∑ σ, p σ * Real.exp ((β * (S σ - M)) * u)) atTop
      (𝓝 (∑ σ, if S σ = M then p σ else 0)) := by
    simpa only [mul_ite, mul_one, mul_zero] using
      tendsto_finsetSum Finset.univ (fun σ _ => (he σ).const_mul (p σ))
  have hpos : 0 < ∑ σ, if S σ = M then p σ else 0 := by
    apply Finset.sum_pos'
    · intro σ _
      split_ifs
      · exact (hp σ).le
      · rfl
    · obtain ⟨σ, hσ⟩ := hatt
      exact ⟨σ, Finset.mem_univ _, by simpa only [hσ, ite_true] using hp σ⟩
  convert hnum.div hden hpos.ne' using 1
  · funext u
    exact tiltedMean_sub_max β M u p A S
  · rfl

theorem plusSpin_le_one {V : Finset LatticeSite} (σ : IsingConfiguration V) (x : LatticeSite) :
    plusSpin σ x ≤ 1 := by
  unfold plusSpin
  split_ifs <;> norm_num

theorem plusSpin_all_plus (V : Finset LatticeSite) (x : LatticeSite) :
    plusSpin (V := V) (fun _ => true) x = 1 := by
  simp [plusSpin]

theorem fieldObservable_le_max (V : Finset LatticeSite) (g : LatticeSite → ℝ)
    (hg : ∀ x, 0 ≤ g x) (σ : IsingConfiguration V) :
    fieldObservable V g σ ≤ ∑ x : V, g x := by
  apply Finset.sum_le_sum
  intro x _
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (plusSpin_le_one σ x) (hg x)

theorem fieldObservable_max_event (V : Finset LatticeSite) (g : LatticeSite → ℝ)
    (hg : ∀ x, 0 ≤ g x) (σ : IsingConfiguration V) :
    fieldObservable V g σ = ∑ x : V, g x ↔
      ∀ x : V, g x ≠ 0 → plusSpin σ x = 1 := by
  constructor
  · intro heq
    have hzero : ∑ x : V, g x * (1 - plusSpin σ x) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr heq.symm
    have heach := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (x : V) _ => mul_nonneg (hg x) (sub_nonneg.mpr (plusSpin_le_one σ x)))).mp hzero
    intro x hx
    have hz := (mul_eq_zero.mp (heach x (Finset.mem_univ _))).resolve_left hx
    linarith
  · intro hplus
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : g x = 0
    · simp only [hx, zero_mul]
    · rw [hplus x hx, mul_one]

/-- The conditional measure obtained by pinning the sites where `g > 0` to
plus. For an indicator `g`, these are exactly the chosen finite spin pins. -/
def pinnedIsingExpectation (V : Finset LatticeSite) (β Jx Jy : ℝ)
    (h g : LatticeSite → ℝ) (A : IsingConfiguration V → ℝ) : ℝ :=
  maximizingConditionalMean (isingWeight V β Jx Jy h) A
    (fieldObservable V g) (∑ x : V, g x)

theorem ising_large_field_pins_plus (V : Finset LatticeSite) {β : ℝ} (hβ : 0 < β)
    (Jx Jy : ℝ) (h g : LatticeSite → ℝ) (hg : ∀ x, 0 ≤ g x)
    (A : IsingConfiguration V → ℝ) :
    Tendsto (fun u : ℝ => isingExpectation V β Jx Jy (fun x => h x + u * g x) A) atTop
      (𝓝 (pinnedIsingExpectation V β Jx Jy h g A)) := by
  simp_rw [isingExpectation_add_field]
  apply tiltedMean_tendsto_maximizing_conditional hβ
  · exact isingWeight_pos V β Jx Jy h
  · exact fieldObservable_le_max V g hg
  · refine ⟨(fun _ => true), ?_⟩
    simp only [fieldObservable, plusSpin_all_plus, mul_one]

/-- The covariance in the actual pinned finite law is bounded above by the
covariance after releasing the pins. No pinning comparison is assumed. -/
theorem pinned_ising_covariance_le (hGHS : FiniteIsingGHS)
    (V : Finset LatticeSite) {β Jx Jy : ℝ} (hβ : 0 < β) (hJx : 0 ≤ Jx) (hJy : 0 ≤ Jy)
    (h g : LatticeSite → ℝ) (hh : ∀ x, 0 ≤ h x) (hg : ∀ x, 0 ≤ g x)
    (x y : LatticeSite) :
    pinnedIsingExpectation V β Jx Jy h g (fun σ => plusSpin σ x * plusSpin σ y) -
        pinnedIsingExpectation V β Jx Jy h g (fun σ => plusSpin σ x) *
          pinnedIsingExpectation V β Jx Jy h g (fun σ => plusSpin σ y) ≤
      isingCovariance V β Jx Jy h (fun σ => plusSpin σ x) (fun σ => plusSpin σ y) := by
  have hc := (ising_large_field_pins_plus V hβ Jx Jy h g hg
    (fun σ => plusSpin σ x * plusSpin σ y)).sub
    ((ising_large_field_pins_plus V hβ Jx Jy h g hg (fun σ => plusSpin σ x)).mul
      (ising_large_field_pins_plus V hβ Jx Jy h g hg (fun σ => plusSpin σ y)))
  apply le_of_tendsto hc
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  have hanti := finite_ising_covariance_antitone hGHS V hβ.le hJx hJy h g hh hg x y
  have hle := hanti (show (0 : ℝ) ∈ Ici 0 by simp) hu hu
  simpa only [zero_mul, add_zero, isingCovariance, covariance, isingExpectation] using hle

def extendPlusConfiguration {V W : Finset LatticeSite} (_hVW : V ⊆ W)
    (σ : IsingConfiguration V) : IsingConfiguration W :=
  fun x => if hx : (x : LatticeSite) ∈ V then σ ⟨x, hx⟩ else true

def restrictConfiguration {V W : Finset LatticeSite} (hVW : V ⊆ W)
    (τ : IsingConfiguration W) : IsingConfiguration V := fun x => τ ⟨x, hVW x.property⟩

def exteriorPlusEvent (V W : Finset LatticeSite) (τ : IsingConfiguration W) : Prop :=
  ∀ x : W, (x : LatticeSite) ∉ V → τ x = true

local instance (V W : Finset LatticeSite) (τ : IsingConfiguration W) :
    Decidable (exteriorPlusEvent V W τ) := Classical.propDecidable _

theorem restrict_extendPlus {V W : Finset LatticeSite} (hVW : V ⊆ W)
    (σ : IsingConfiguration V) : restrictConfiguration hVW (extendPlusConfiguration hVW σ) = σ := by
  funext x
  simp only [restrictConfiguration, extendPlusConfiguration, dite_eq_left x.property]

theorem extendPlus_exterior {V W : Finset LatticeSite} (hVW : V ⊆ W)
    (σ : IsingConfiguration V) : exteriorPlusEvent V W (extendPlusConfiguration hVW σ) := by
  intro x hx
  simp only [extendPlusConfiguration, dite_eq_right hx]

theorem extendPlus_restrict {V W : Finset LatticeSite} (hVW : V ⊆ W)
    (τ : IsingConfiguration W) (hτ : exteriorPlusEvent V W τ) :
    extendPlusConfiguration hVW (restrictConfiguration hVW τ) = τ := by
  funext x
  by_cases hx : (x : LatticeSite) ∈ V
  · simp only [extendPlusConfiguration, dite_eq_left hx, restrictConfiguration]
  · simp only [extendPlusConfiguration, dite_eq_right hx, hτ x hx]

def plusPinEquiv {V W : Finset LatticeSite} (hVW : V ⊆ W) :
    IsingConfiguration V ≃ {τ : IsingConfiguration W // exteriorPlusEvent V W τ} where
  toFun σ := ⟨extendPlusConfiguration hVW σ, extendPlus_exterior hVW σ⟩
  invFun τ := restrictConfiguration hVW τ
  left_inv := restrict_extendPlus hVW
  right_inv τ := Subtype.ext (extendPlus_restrict hVW τ τ.property)

theorem plusSpin_extendPlus {V W : Finset LatticeSite} (hVW : V ⊆ W)
    (σ : IsingConfiguration V) (x : LatticeSite) :
    plusSpin (extendPlusConfiguration hVW σ) x = plusSpin σ x := by
  by_cases hx : x ∈ V
  · simp only [plusSpin, dite_eq_left hx, dite_eq_left (hVW hx), extendPlusConfiguration]
  · by_cases hxW : x ∈ W
    · simp only [plusSpin, dite_eq_right hx, dite_eq_left hxW, extendPlusConfiguration, ite_true]
    · simp only [plusSpin, dite_eq_right hx, dite_eq_right hxW]

theorem mem_horizontalBondAnchors (V : Finset LatticeSite) (x : LatticeSite) :
    x ∈ horizontalBondAnchors V ↔ x ∈ V ∨ (x.1 + 1, x.2) ∈ V := by
  simp only [horizontalBondAnchors, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (hx | ⟨y, hy, he⟩)
    · exact Or.inl hx
    · right
      have hx : (x.1 + 1, x.2) = y := by
        rw [← he]
        simp only [sub_add_cancel]
      rwa [hx]
  · rintro (hx | hx)
    · exact Or.inl hx
    · exact Or.inr ⟨(x.1 + 1, x.2), hx, by simp⟩

theorem mem_verticalBondAnchors (V : Finset LatticeSite) (x : LatticeSite) :
    x ∈ verticalBondAnchors V ↔ x ∈ V ∨ (x.1, x.2 + 1) ∈ V := by
  simp only [verticalBondAnchors, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (hx | ⟨y, hy, he⟩)
    · exact Or.inl hx
    · right
      have hx : (x.1, x.2 + 1) = y := by
        rw [← he]
        simp only [sub_add_cancel]
      rwa [hx]
  · rintro (hx | hx)
    · exact Or.inl hx
    · exact Or.inr ⟨(x.1, x.2 + 1), hx, by simp⟩

theorem horizontalBondAnchors_mono {V W : Finset LatticeSite} (hVW : V ⊆ W) :
    horizontalBondAnchors V ⊆ horizontalBondAnchors W := by
  intro x hx
  rcases (mem_horizontalBondAnchors V x).mp hx with hx | hx
  · exact (mem_horizontalBondAnchors W x).mpr (Or.inl (hVW hx))
  · exact (mem_horizontalBondAnchors W x).mpr (Or.inr (hVW hx))

theorem verticalBondAnchors_mono {V W : Finset LatticeSite} (hVW : V ⊆ W) :
    verticalBondAnchors V ⊆ verticalBondAnchors W := by
  intro x hx
  rcases (mem_verticalBondAnchors V x).mp hx with hx | hx
  · exact (mem_verticalBondAnchors W x).mpr (Or.inl (hVW hx))
  · exact (mem_verticalBondAnchors W x).mpr (Or.inr (hVW hx))

theorem plusSpin_of_not_mem {V : Finset LatticeSite} (σ : IsingConfiguration V)
    {x : LatticeSite} (hx : x ∉ V) : plusSpin σ x = 1 := by
  simp only [plusSpin, dite_eq_right hx]

private theorem bond_sum_difference {α : Type*} [DecidableEq α]
    {s t : Finset α} (hst : s ⊆ t) (f : α → ℝ)
    (hf : ∀ x ∈ t \ s, f x = 1) :
    ∑ x ∈ t, f x = ∑ x ∈ s, f x + (t \ s).card := by
  have he := Finset.sum_sdiff (f := f) hst
  have hone : ∑ x ∈ t \ s, f x = ((t \ s).card : ℝ) := by
    rw [Finset.sum_congr rfl hf]
    simp
  rw [hone] at he
  linarith

def exteriorEnergyConstant (V W : Finset LatticeSite) (Jx Jy : ℝ) (h : LatticeSite → ℝ) : ℝ :=
  -Jx * (horizontalBondAnchors W \ horizontalBondAnchors V).card -
    Jy * (verticalBondAnchors W \ verticalBondAnchors V).card - ∑ x ∈ W \ V, h x

/-- The dependence on the unpinned configuration is exactly the smaller
plus-boundary Hamiltonian; all additional bonds and fields are constant. -/
theorem isingHamiltonian_extendPlus {V W : Finset LatticeSite} (hVW : V ⊆ W)
    (Jx Jy : ℝ) (h : LatticeSite → ℝ) (σ : IsingConfiguration V) :
    isingHamiltonian W Jx Jy h (extendPlusConfiguration hVW σ) =
      isingHamiltonian V Jx Jy h σ + exteriorEnergyConstant V W Jx Jy h := by
  have hx := bond_sum_difference (horizontalBondAnchors_mono hVW)
    (fun x => plusSpin σ x * plusSpin σ (x.1 + 1, x.2)) (by
      intro x hx
      have hxn := (Finset.mem_sdiff.mp hx).2
      have hn := not_or.mp (fun he => hxn ((mem_horizontalBondAnchors V x).mpr he))
      rw [plusSpin_of_not_mem σ hn.1, plusSpin_of_not_mem σ hn.2, mul_one])
  have hy := bond_sum_difference (verticalBondAnchors_mono hVW)
    (fun x => plusSpin σ x * plusSpin σ (x.1, x.2 + 1)) (by
      intro x hx
      have hxn := (Finset.mem_sdiff.mp hx).2
      have hn := not_or.mp (fun he => hxn ((mem_verticalBondAnchors V x).mpr he))
      rw [plusSpin_of_not_mem σ hn.1, plusSpin_of_not_mem σ hn.2, mul_one])
  have hfield : fieldObservable W h (extendPlusConfiguration hVW σ) =
      fieldObservable V h σ + ∑ x ∈ W \ V, h x := by
    simp only [fieldObservable, plusSpin_extendPlus]
    rw [Finset.sum_coe_sort W (fun x => h x * plusSpin σ x),
      Finset.sum_coe_sort V (fun x => h x * plusSpin σ x)]
    have he := Finset.sum_sdiff (f := fun x => h x * plusSpin σ x) hVW
    have hout : ∑ x ∈ W \ V, h x * plusSpin σ x = ∑ x ∈ W \ V, h x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [plusSpin_of_not_mem σ (Finset.mem_sdiff.mp hx).2, mul_one]
    rw [hout] at he
    linarith
  simp only [isingHamiltonian, plusSpin_extendPlus, hx, hy, hfield, exteriorEnergyConstant]
  ring

theorem sum_exterior_plus_event {V W : Finset LatticeSite} (hVW : V ⊆ W)
    (f : IsingConfiguration W → ℝ) :
    (∑ τ, if exteriorPlusEvent V W τ then f τ else 0) =
      ∑ σ : IsingConfiguration V, f (extendPlusConfiguration hVW σ) := by
  classical
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := exteriorPlusEvent V W)
    (Finset.univ.filter (exteriorPlusEvent V W)) (by simp) f]
  exact ((plusPinEquiv hVW).sum_comp (fun τ => f τ.val)).symm

def exteriorConditionalExpectation (V W : Finset LatticeSite) (β Jx Jy : ℝ)
    (h : LatticeSite → ℝ) (A : IsingConfiguration W → ℝ) : ℝ :=
  (∑ τ, if exteriorPlusEvent V W τ then isingWeight W β Jx Jy h τ * A τ else 0) /
    (∑ τ, if exteriorPlusEvent V W τ then isingWeight W β Jx Jy h τ else 0)

/-- The conditional probability distribution itself is exactly the smaller
plus-volume law, including its partition-function normalization. -/
theorem exterior_conditional_eq_smaller {V W : Finset LatticeSite} (hVW : V ⊆ W)
    (β Jx Jy : ℝ) (h : LatticeSite → ℝ) (A : IsingConfiguration W → ℝ) :
    exteriorConditionalExpectation V W β Jx Jy h A =
      isingExpectation V β Jx Jy h (fun σ => A (extendPlusConfiguration hVW σ)) := by
  let d := Real.exp (-β * exteriorEnergyConstant V W Jx Jy h) *
    isingPartition V β Jx Jy h / isingPartition W β Jx Jy h
  have hd : d ≠ 0 := by
    dsimp [d]
    exact div_ne_zero (mul_ne_zero (Real.exp_ne_zero _)
      (isingPartition_pos V β Jx Jy h).ne') (isingPartition_pos W β Jx Jy h).ne'
  have hweight (σ : IsingConfiguration V) :
      isingWeight W β Jx Jy h (extendPlusConfiguration hVW σ) = d * isingWeight V β Jx Jy h σ := by
    unfold isingWeight
    rw [isingHamiltonian_extendPlus hVW]
    rw [show -β * (isingHamiltonian V Jx Jy h σ + exteriorEnergyConstant V W Jx Jy h) =
      -β * exteriorEnergyConstant V W Jx Jy h + -β * isingHamiltonian V Jx Jy h σ by ring,
      Real.exp_add]
    dsimp [d]
    have hZ := (isingPartition_pos V β Jx Jy h).ne'
    field_simp
  unfold exteriorConditionalExpectation
  rw [sum_exterior_plus_event hVW, sum_exterior_plus_event hVW]
  simp_rw [hweight, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, isingWeight_normalized, mul_one]
  exact mul_div_cancel_left₀ _ hd

def exteriorPinField (V : Finset LatticeSite) (x : LatticeSite) : ℝ := if x ∈ V then 0 else 1

theorem exteriorPinField_nonneg (V : Finset LatticeSite) (x : LatticeSite) :
    0 ≤ exteriorPinField V x := by
  unfold exteriorPinField
  split_ifs <;> norm_num

theorem exteriorPinField_max_event (V W : Finset LatticeSite) (τ : IsingConfiguration W) :
    fieldObservable W (exteriorPinField V) τ = ∑ x : W, exteriorPinField V x ↔
      exteriorPlusEvent V W τ := by
  rw [fieldObservable_max_event W (exteriorPinField V) (exteriorPinField_nonneg V)]
  constructor
  · intro hpin x hx
    have hs := hpin x (by simp [exteriorPinField, hx])
    cases he : τ x with
    | false =>
      have hfalse : (-1 : ℝ) = 1 := by
        simpa only [plusSpin, dite_eq_left x.property, he, Bool.false_eq_true, ite_false] using hs
      norm_num at hfalse
    | true => rfl
  · intro hpin x hg
    have hx : (x : LatticeSite) ∉ V := by
      intro hx
      exact hg (by simp only [exteriorPinField, ite_eq_left hx])
    simp only [plusSpin, dite_eq_left x.property, hpin x hx, ite_true]

theorem pinned_exterior_eq_smaller {V W : Finset LatticeSite} (hVW : V ⊆ W)
    (β Jx Jy : ℝ) (h : LatticeSite → ℝ) (A : IsingConfiguration W → ℝ) :
    pinnedIsingExpectation W β Jx Jy h (exteriorPinField V) A =
      isingExpectation V β Jx Jy h (fun σ => A (extendPlusConfiguration hVW σ)) := by
  unfold pinnedIsingExpectation maximizingConditionalMean
  simp_rw [exteriorPinField_max_event]
  exact exterior_conditional_eq_smaller hVW β Jx Jy h A

/-- GHS and the proved pinning identity imply covariance monotonicity under
increasing the finite plus volume. This comparison is not an input field. -/
theorem finite_ising_covariance_volume_mono (hGHS : FiniteIsingGHS)
    {V W : Finset LatticeSite} (hVW : V ⊆ W) {β Jx Jy : ℝ}
    (hβ : 0 < β) (hJx : 0 ≤ Jx) (hJy : 0 ≤ Jy)
    (h : LatticeSite → ℝ) (hh : ∀ x, 0 ≤ h x) (x y : LatticeSite) :
    isingCovariance V β Jx Jy h (fun σ => plusSpin σ x) (fun σ => plusSpin σ y) ≤
      isingCovariance W β Jx Jy h (fun σ => plusSpin σ x) (fun σ => plusSpin σ y) := by
  have he := pinned_ising_covariance_le hGHS W hβ hJx hJy h (exteriorPinField V) hh
    (exteriorPinField_nonneg V) x y
  simp_rw [pinned_exterior_eq_smaller hVW, plusSpin_extendPlus] at he
  exact he

theorem finite_ising_mean_volume_antitone (hGKS : FiniteIsingGKS2)
    {V W : Finset LatticeSite} (hVW : V ⊆ W) {β Jx Jy : ℝ}
    (hβ : 0 < β) (hJx : 0 ≤ Jx) (hJy : 0 ≤ Jy)
    (h : LatticeSite → ℝ) (hh : ∀ x, 0 ≤ h x) (o : LatticeSite) :
    isingExpectation W β Jx Jy h (fun σ => plusSpin σ o) ≤
      isingExpectation V β Jx Jy h (fun σ => plusSpin σ o) := by
  have hlim := ising_large_field_pins_plus W hβ Jx Jy h (exteriorPinField V)
    (exteriorPinField_nonneg V) (fun σ => plusSpin σ o)
  rw [pinned_exterior_eq_smaller hVW] at hlim
  simp_rw [plusSpin_extendPlus] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  exact finite_ising_field_monotonicity hGKS W hβ.le hJx hJy h
    (fun x => h x + u * exteriorPinField V x) hh
    (fun x => le_add_of_nonneg_right (mul_nonneg hu (exteriorPinField_nonneg V x))) o

theorem squareBox_mono {L M : ℕ} (hLM : L ≤ M) : squareBox L ⊆ squareBox M := by
  intro x hx
  have hLM' : (L : ℤ) ≤ M := by exact_mod_cast hLM
  obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
  obtain ⟨hx1a, hx1b⟩ := Finset.mem_Icc.mp hx1
  obtain ⟨hx2a, hx2b⟩ := Finset.mem_Icc.mp hx2
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

theorem finite_ising_expectation_bounds (V : Finset LatticeSite) (β Jx Jy : ℝ)
    (h : LatticeSite → ℝ) (A : IsingConfiguration V → ℝ)
    (hA : ∀ σ, -1 ≤ A σ ∧ A σ ≤ 1) :
    -1 ≤ isingExpectation V β Jx Jy h A ∧ isingExpectation V β Jx Jy h A ≤ 1 := by
  have hp (σ) := (isingWeight_pos V β Jx Jy h σ).le
  have hnorm := isingWeight_normalized V β Jx Jy h
  constructor
  · have he := Finset.sum_le_sum (s := Finset.univ) (fun σ _ =>
      mul_le_mul_of_nonneg_left (hA σ).1 (hp σ))
    simpa only [← Finset.sum_mul, hnorm, one_mul, isingExpectation, mean] using he
  · have he := Finset.sum_le_sum (s := Finset.univ) (fun σ _ =>
      mul_le_mul_of_nonneg_left (hA σ).2 (hp σ))
    simpa only [← Finset.sum_mul, hnorm, mul_one, isingExpectation, mean] using he

theorem plusSpin_bounds {V : Finset LatticeSite} (σ : IsingConfiguration V) (x : LatticeSite) :
    -1 ≤ plusSpin σ x ∧ plusSpin σ x ≤ 1 := by
  unfold plusSpin
  split_ifs <;> constructor <;> norm_num

theorem plusSpin_mul_bounds {V : Finset LatticeSite} (σ : IsingConfiguration V)
    (x y : LatticeSite) :
    -1 ≤ plusSpin σ x * plusSpin σ y ∧ plusSpin σ x * plusSpin σ y ≤ 1 := by
  unfold plusSpin
  split_ifs <;> constructor <;> norm_num

theorem finite_ising_covariance_le_two (V : Finset LatticeSite) (β Jx Jy : ℝ)
    (h : LatticeSite → ℝ) (x y : LatticeSite) :
    isingCovariance V β Jx Jy h (fun σ => plusSpin σ x) (fun σ => plusSpin σ y) ≤ 2 := by
  have hx := finite_ising_expectation_bounds V β Jx Jy h (fun σ => plusSpin σ x)
    (fun σ => plusSpin_bounds σ x)
  have hy := finite_ising_expectation_bounds V β Jx Jy h (fun σ => plusSpin σ y)
    (fun σ => plusSpin_bounds σ y)
  have hxy := finite_ising_expectation_bounds V β Jx Jy h (fun σ => plusSpin σ x * plusSpin σ y)
    (fun σ => plusSpin_mul_bounds σ x y)
  have hp := mul_nonneg (show 0 ≤ isingExpectation V β Jx Jy h (fun σ => plusSpin σ x) + 1 by linarith)
    (show 0 ≤ isingExpectation V β Jx Jy h (fun σ => plusSpin σ y) + 1 by linarith)
  have hm := mul_nonneg (show 0 ≤ 1 - isingExpectation V β Jx Jy h (fun σ => plusSpin σ x) by linarith)
    (show 0 ≤ 1 - isingExpectation V β Jx Jy h (fun σ => plusSpin σ y) by linarith)
  change isingExpectation V β Jx Jy h (fun σ => plusSpin σ x * plusSpin σ y) -
    isingExpectation V β Jx Jy h (fun σ => plusSpin σ x) *
      isingExpectation V β Jx Jy h (fun σ => plusSpin σ y) ≤ 2
  nlinarith

def boxMean (β Jx Jy : ℝ) (h : LatticeSite → ℝ) (o : LatticeSite) (L : ℕ) : ℝ :=
  isingExpectation (squareBox L) β Jx Jy h (fun σ => plusSpin σ o)

def boxCovariance (β Jx Jy : ℝ) (h : LatticeSite → ℝ) (o x : LatticeSite) (L : ℕ) : ℝ :=
  isingCovariance (squareBox L) β Jx Jy h (fun σ => plusSpin σ o) (fun σ => plusSpin σ x)

def plusMean (β Jx Jy : ℝ) (h : LatticeSite → ℝ) (o : LatticeSite) : ℝ :=
  ⨅ L : ℕ, boxMean β Jx Jy h o L

def plusCovariance (β Jx Jy : ℝ) (h : LatticeSite → ℝ) (o x : LatticeSite) : ℝ :=
  ⨆ L : ℕ, boxCovariance β Jx Jy h o x L

theorem boxMean_bddBelow (β Jx Jy : ℝ) (h : LatticeSite → ℝ) (o : LatticeSite) :
    BddBelow (range (boxMean β Jx Jy h o)) := by
  refine ⟨-1, ?_⟩
  rintro _ ⟨L, rfl⟩
  exact (finite_ising_expectation_bounds _ _ _ _ _ _ (fun σ => plusSpin_bounds σ o)).1

theorem boxCovariance_bddAbove (β Jx Jy : ℝ) (h : LatticeSite → ℝ) (o x : LatticeSite) :
    BddAbove (range (boxCovariance β Jx Jy h o x)) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨L, rfl⟩
  exact finite_ising_covariance_le_two _ _ _ _ _ _ _

theorem boxMean_tendsto_plusMean (hGKS : FiniteIsingGKS2)
    {β Jx Jy : ℝ} (hβ : 0 < β) (hJx : 0 ≤ Jx) (hJy : 0 ≤ Jy)
    (h : LatticeSite → ℝ) (hh : ∀ x, 0 ≤ h x) (o : LatticeSite) :
    Tendsto (boxMean β Jx Jy h o) atTop (𝓝 (plusMean β Jx Jy h o)) := by
  apply tendsto_atTop_ciInf
  · intro L M hLM
    exact finite_ising_mean_volume_antitone hGKS (squareBox_mono hLM) hβ hJx hJy h hh o
  · exact boxMean_bddBelow β Jx Jy h o

theorem boxCovariance_tendsto_plusCovariance (hGHS : FiniteIsingGHS)
    {β Jx Jy : ℝ} (hβ : 0 < β) (hJx : 0 ≤ Jx) (hJy : 0 ≤ Jy)
    (h : LatticeSite → ℝ) (hh : ∀ x, 0 ≤ h x) (o x : LatticeSite) :
    Tendsto (boxCovariance β Jx Jy h o x) atTop (𝓝 (plusCovariance β Jx Jy h o x)) := by
  apply tendsto_atTop_ciSup
  · intro L M hLM
    exact finite_ising_covariance_volume_mono hGHS (squareBox_mono hLM) hβ hJx hJy h hh o x
  · exact boxCovariance_bddAbove β Jx Jy h o x

theorem boxCovariance_le_plusCovariance (β Jx Jy : ℝ) (h : LatticeSite → ℝ)
    (o x : LatticeSite) (L : ℕ) :
    boxCovariance β Jx Jy h o x L ≤ plusCovariance β Jx Jy h o x :=
  le_ciSup (boxCovariance_bddAbove β Jx Jy h o x) L

theorem plusCovariance_nonneg (hGKS : FiniteIsingGKS2)
    {β Jx Jy : ℝ} (hβ : 0 ≤ β) (hJx : 0 ≤ Jx) (hJy : 0 ≤ Jy)
    (h : LatticeSite → ℝ) (hh : ∀ x, 0 ≤ h x) (o x : LatticeSite) :
    0 ≤ plusCovariance β Jx Jy h o x :=
  (hGKS (squareBox 0) β Jx Jy h hβ hJx hJy hh o x).trans
    (boxCovariance_le_plusCovariance β Jx Jy h o x 0)

theorem finite_ising_covariance_outside (V : Finset LatticeSite) (β Jx Jy : ℝ)
    (h : LatticeSite → ℝ) (o x : LatticeSite) (hx : x ∉ V) :
    isingCovariance V β Jx Jy h (fun σ => plusSpin σ o) (fun σ => plusSpin σ x) = 0 := by
  simp only [isingCovariance, covariance, plusSpin_of_not_mem _ hx, mul_one, mean,
    isingWeight_normalized, mul_one, sub_self]

theorem boxCovariance_tsum (β Jx Jy : ℝ) (h : LatticeSite → ℝ) (o : LatticeSite) (L : ℕ) :
    (∑' x : LatticeSite, boxCovariance β Jx Jy h o x L) =
      ∑ x : squareBox L, boxCovariance β Jx Jy h o x L := by
  have hz (x : LatticeSite) (hx : x ∉ squareBox L) : boxCovariance β Jx Jy h o x L = 0 :=
    finite_ising_covariance_outside _ _ _ _ _ _ _ hx
  rw [tsum_eq_sum (s := squareBox L) hz]
  exact (Finset.sum_coe_sort (squareBox L) (fun x => boxCovariance β Jx Jy h o x L)).symm

theorem boxCovariance_sum_tendsto (hGKS : FiniteIsingGKS2) (hGHS : FiniteIsingGHS)
    {β Jx Jy : ℝ} (hβ : 0 < β) (hJx : 0 ≤ Jx) (hJy : 0 ≤ Jy)
    (h : LatticeSite → ℝ) (hh : ∀ x, 0 ≤ h x) (o : LatticeSite)
    (hsum : Summable (plusCovariance β Jx Jy h o)) :
    Tendsto (fun L => ∑ x : squareBox L, boxCovariance β Jx Jy h o x L) atTop
      (𝓝 (∑' x : LatticeSite, plusCovariance β Jx Jy h o x)) := by
  have he := tendsto_tsum_of_dominated_convergence hsum
    (fun x => boxCovariance_tendsto_plusCovariance hGHS hβ hJx hJy h hh o x)
    (Eventually.of_forall (fun L x => show ‖boxCovariance β Jx Jy h o x L‖ ≤
      plusCovariance β Jx Jy h o x by
        have hc : 0 ≤ boxCovariance β Jx Jy h o x L :=
          hGKS (squareBox L) β Jx Jy h hβ.le hJx hJy hh o x
        rw [Real.norm_eq_abs, abs_of_nonneg hc]
        exact boxCovariance_le_plusCovariance β Jx Jy h o x L))
  convert he using 1
  funext L
  exact (boxCovariance_tsum β Jx Jy h o L).symm

end
end BoundaryJets.Physical
namespace IsingBulk.Anisotropic.FormFactors
noncomputable section
open Set Filter
open scoped Topology

theorem uniform_field_right_derivative (m : ℝ → ℝ) (localField : ℕ → ℝ → ℝ)
    (d : ℕ → ℝ) (L : ℝ)
    (hzero : ∀ n, localField n 0 = m 0)
    (hlower : ∀ n h, 0 < h → localField n h ≤ m h)
    (hlocal : ∀ n, HasDerivAt (localField n) (d n) 0)
    (hd : Tendsto d atTop (𝓝 L))
    (hupper : ∀ h, 0 < h → m h-m 0 ≤ L*h) :
    HasDerivWithinAt m L (Ioi 0) 0 := by
  apply (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mpr
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨n,hn⟩ := (hd.eventually (Ioi_mem_nhds ha)).exists
    have hlocalLimit : Tendsto (slope (localField n) 0) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (d n)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp
        (hlocal n).hasDerivWithinAt
    filter_upwards [hlocalLimit.eventually (Ioi_mem_nhds hn),self_mem_nhdsWithin] with h hgt hh
    apply hgt.trans_le
    simp only [slope_def_field,sub_zero,hzero]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hlower n h hh) _) (le_of_lt hh)
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with h hh
    apply lt_of_le_of_lt _ ha
    simp only [slope_def_field,sub_zero]
    exact (div_le_iff₀ hh).mpr (hupper h hh)
end
end IsingBulk.Anisotropic.FormFactors
namespace BoundaryJets.Physical
noncomputable section
open Set Filter
open scoped Topology BigOperators
open IsingBulk.Anisotropic.PhysicalField

theorem fieldObservable_smul (V : Finset LatticeSite) (c : ℝ)
    (h : LatticeSite → ℝ) (σ : IsingConfiguration V) :
    fieldObservable V (fun x => c * h x) σ = c * fieldObservable V h σ := by
  simp only [fieldObservable, mul_assoc, Finset.mul_sum]

theorem isingHamiltonian_smul (V : Finset LatticeSite) (c Jx Jy : ℝ)
    (h : LatticeSite → ℝ) (σ : IsingConfiguration V) :
    isingHamiltonian V (c * Jx) (c * Jy) (fun x => c * h x) σ =
      c * isingHamiltonian V Jx Jy h σ := by
  simp only [isingHamiltonian, fieldObservable_smul]
  ring

theorem isingWeight_beta_scaling (V : Finset LatticeSite) (β Jx Jy : ℝ)
    (h : LatticeSite → ℝ) :
    isingWeight V β Jx Jy h =
      isingWeight V 1 (β * Jx) (β * Jy) (fun x => β * h x) := by
  funext σ
  simp only [isingWeight, isingPartition, isingHamiltonian_smul, neg_mul,
    one_mul]

theorem isingExpectation_beta_scaling (V : Finset LatticeSite) (β Jx Jy : ℝ)
    (h : LatticeSite → ℝ) (A : IsingConfiguration V → ℝ) :
    isingExpectation V β Jx Jy h A =
      isingExpectation V 1 (β * Jx) (β * Jy) (fun x => β * h x) A := by
  unfold isingExpectation
  rw [isingWeight_beta_scaling V β Jx Jy h]

theorem isingCovariance_beta_scaling (V : Finset LatticeSite) (β Jx Jy : ℝ)
    (h : LatticeSite → ℝ) (A B : IsingConfiguration V → ℝ) :
    isingCovariance V β Jx Jy h A B =
      isingCovariance V 1 (β * Jx) (β * Jy) (fun x => β * h x) A B := by
  unfold isingCovariance
  rw [isingWeight_beta_scaling V β Jx Jy h]

end
end BoundaryJets.Physical

/- UISDCFieldComparison -/

/-! Energy-field comparison (1191–1206). The empty subbox pins every site
to plus and has zero covariance. Releasing those pins proves the nonnegative
covariance used both in field monotonicity and in lattice exhaustion. -/
namespace LinIsing.UISDC.EnergyField
noncomputable section
open BoundaryJets.Physical IsingBulk.Anisotropic.PhysicalField Set Filter
open scoped Topology BigOperators

theorem spin_covariance_from_ghs (ghs : Graph.publishedFiniteGraphGHS) : FiniteIsingGKS2 := by
  intro V β Jx Jy h hβ hx hy hh x y
  rw [isingCovariance_beta_scaling]
  have he := finite_ising_covariance_volume_mono (Graph.squareBox_GHS ghs)
    (Finset.empty_subset V) (show 0<(1:ℝ) by norm_num)
    (mul_nonneg hβ hx) (mul_nonneg hβ hy) (fun z=>β*h z) (fun z=>mul_nonneg hβ (hh z)) x y
  rwa [finite_ising_covariance_outside ∅ 1 (β*Jx) (β*Jy) (fun z=>β*h z) x y
    (Finset.notMem_empty _)] at he

theorem physical_box_covariance {β Jx Jy : ℝ} (v : LatticeSite) (n : ℕ) :
    boxCovariance β Jx Jy (fun _=>0) 0 v n =
      finiteTwoSpin (β*Jx) (β*Jy) v n -
      Gibbs.plusCoordinate (β*Jx) (β*Jy) (squareBox n) 0 *
      Gibbs.plusCoordinate (β*Jx) (β*Jy) (squareBox n) v := by
  unfold boxCovariance
  rw [isingCovariance_beta_scaling]
  simp only [mul_zero]
  rfl

set_option maxHeartbeats 1000000 in
theorem physical_covariance_sum (ongp : External.publishedONGP) (ghs : Graph.publishedFiniteGraphGHS)
    (phase : Phase) {β Jx Jy : ℝ} (hβ : 0<β) (hx : 0<Jx) (hy : 0<Jy)
    (hph : realPhase phase (β*Jx) (β*Jy)) :
    plusCovariance β Jx Jy (fun _=>0) 0 = realConnected phase (β*Jx) (β*Jy) ∧
    Summable (plusCovariance β Jx Jy (fun _=>0) 0) ∧
    susceptibility phase (((β*Jx:ℝ):ℂ),((β*Jy:ℝ):ℂ)) =
      ((∑' v,plusCovariance β Jx Jy (fun _=>0) 0 v:ℝ):ℂ) := by
  obtain ⟨h₂,hs,hχ⟩:=physical_real_identification ongp phase hph
  have hM:=(ongp phase _ _ hph).1
  let M:=Real.sqrt (realSquaredMagnetization phase (External.realP (β*Jx) (β*Jy)))
  have hm (v : LatticeSite) := Gibbs.coordinate_mean_limit hph.1.le hph.2.1.le hM v
  have hsq : M*M=realSquaredMagnetization phase (External.realP (β*Jx) (β*Jy)) :=
    (pow_two M).symm.trans (Real.sq_sqrt (magnetization_square_nonneg phase hph))
  have he : plusCovariance β Jx Jy (fun _=>0) 0 = realConnected phase (β*Jx) (β*Jy) := by
    funext v
    apply tendsto_nhds_unique (boxCovariance_tendsto_plusCovariance (Graph.squareBox_GHS ghs)
      hβ hx.le hy.le (fun _=>0) (fun _=>le_rfl) 0 v)
    have ht := (h₂ v).sub ((hm 0).mul (hm v))
    change Tendsto _ _ (𝓝 (realTwoSpin (β*Jx) (β*Jy) v-M*M)) at ht
    rw [hsq] at ht
    apply ht.congr' (.of_forall fun n=>(physical_box_covariance (β:=β) (Jx:=Jx) (Jy:=Jy) v n).symm)
  rw [he]
  exact ⟨rfl,hs.of_abs,hχ⟩

theorem plus_uniform_secant (ghs : Graph.publishedFiniteGraphGHS) {β Jx Jy : ℝ}
    (hβ : 0<β) (hx : 0≤Jx) (hy : 0≤Jy) {u : ℝ} (hu : 0<u)
    (hs : Summable (plusCovariance β Jx Jy (fun _=>0) 0)) :
    plusMean β Jx Jy (fun _=>u) 0 - plusMean β Jx Jy (fun _=>0) 0 ≤
      (β*(∑' v,plusCovariance β Jx Jy (fun _=>0) 0 v))*u := by
  let hG:=Graph.squareBox_GHS ghs
  let hK:=spin_covariance_from_ghs ghs
  apply le_of_tendsto ((boxMean_tendsto_plusMean hK hβ hx hy (fun _=>u) (fun _=>hu.le) 0).sub
    (boxMean_tendsto_plusMean hK hβ hx hy (fun _=>0) (fun _=>le_rfl) 0))
  filter_upwards [] with n
  have hsum :
      (∑ v : squareBox n,boxCovariance β Jx Jy (fun _=>0) 0 v n) ≤
        ∑' v,plusCovariance β Jx Jy (fun _=>0) 0 v := by
    calc
      _≤∑ v : squareBox n,plusCovariance β Jx Jy (fun _=>0) 0 v :=
        Finset.sum_le_sum (fun v _ => boxCovariance_le_plusCovariance _ _ _ _ _ _ _)
      _=∑ v∈squareBox n,plusCovariance β Jx Jy (fun _=>0) 0 v := Finset.sum_coe_sort _ _
      _≤_ := hs.sum_le_tsum _ (fun v _=>plusCovariance_nonneg hK hβ.le hx hy
        (fun _=>0) (fun _=>le_rfl) 0 v)
  have he := finite_ising_uniform_secant_bound hG (squareBox n) hβ.le hx hy
    (fun _=>0) (fun _=>le_rfl) 0 hu
  simp only [zero_add] at he
  change boxMean β Jx Jy (fun _=>u) 0 n - boxMean β Jx Jy (fun _=>0) 0 n ≤ _ at he
  apply he.trans
  calc
    _ ≤ (u*β)*(∑' v,plusCovariance β Jx Jy (fun _=>0) 0 v) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hu.le hβ.le)
    _ = _ := by ring

end
end LinIsing.UISDC.EnergyField

/- UISDCPlusMarginal -/

/-! Every finite marginal of the actual zero-field plus boxes has a full
limit. Monotone cylinder observables first decrease along containing boxes.
The signed observable is a difference of two increasing observables. -/
namespace LinIsing.UISDC.EnergyField
noncomputable section
open Set Filter BoundaryJets.Physical IsingBulk.Anisotropic.PhysicalField
open scoped Topology BigOperators

def law (x y : ℝ) (V : Finset LatticeSite) (f : (V→Bool)→ℝ) : ℝ :=
  limUnder atTop (fun n=>Gibbs.finiteLaw x y V true n f)

def atom {V : Finset LatticeSite} (a : V→Bool) (b : V→Bool) : ℝ :=
  if b=a then 1 else 0

theorem finite_positive (x y : ℝ) (V : Finset LatticeSite) (n : ℕ)
    {f : (V→Bool)→ℝ} (hf : ∀ b,0≤f b) : 0≤Gibbs.finiteLaw x y V true n f := by
  change 0 ≤ Gibbs.boundaryMean _ _ _ _ _
  rw [Gibbs.plus_boundaryMean]
  exact Finset.sum_nonneg fun a _=>mul_nonneg (isingWeight_pos _ _ _ _ _ a).le (hf _)

theorem finite_const (x y : ℝ) (V : Finset LatticeSite) (n : ℕ) (c : ℝ) :
    Gibbs.finiteLaw x y V true n (fun _=>c)=c := by
  change Gibbs.boundaryMean _ _ _ _ _=_
  rw [Gibbs.plus_boundaryMean]
  simp [isingExpectation,mean,←Finset.sum_mul,isingWeight_normalized]

theorem finite_as_inner (x y : ℝ) {V : Finset LatticeSite} {n : ℕ}
    (hn : V⊆squareBox n) (f : (V→Bool)→ℝ) :
    Gibbs.finiteLaw x y V true n f=
      Gibbs.boundaryMean x y (squareBox n) (fun _=>true) (fun b=>f (Gibbs.innerSpins hn b)) := by
  apply congrArg (Gibbs.boundaryMean x y (squareBox n) (fun _=>true))
  funext b
  apply congrArg f
  funext i
  simp [Gibbs.localSpins,Gibbs.fillBox,External.splice,Gibbs.innerSpins,hn i.property]

theorem monotone_law_limit {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    (V : Finset LatticeSite) (f : (V→Bool)→ℝ) (hf : Monotone f) :
    ∃ l,Tendsto (fun n=>Gibbs.finiteLaw x y V true n f) atTop (𝓝 l) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Gibbs.finite_in_box V)
  let F := fun n : ℕ=>Gibbs.finiteLaw x y V true (n+N) f
  have hanti : Antitone F := by
    intro n m hnm
    have hn : V⊆squareBox (n+N) := hN _ (by omega)
    have hnm' := Gibbs.box_mono (show n+N≤m+N by omega)
    dsimp [F]
    rw [finite_as_inner _ _ (hn.trans hnm'),finite_as_inner _ _ hn]
    exact Gibbs.upper_bound_in_larger_volume hx hy hnm' (fun _=>true)
      (fun a=>f (Gibbs.innerSpins hn a)) (fun a b hab => hf (fun v=>hab ⟨v,hn v.property⟩))
  have hbound : BddBelow (range F) := by
    let a : V→Bool := fun _=>false
    refine ⟨f a,?_⟩
    rintro _ ⟨n,rfl⟩
    have he:= finite_positive x y V (n+N) (f:=f-(fun _=>f a))
      (fun b=>sub_nonneg.mpr (hf (fun i=>Bool.false_le _)))
    simp only [map_sub,finite_const] at he
    exact sub_nonneg.mp he
  exact ⟨_,(tendsto_add_atTop_iff_nat N).1 (tendsto_atTop_ciInf hanti hbound)⟩

theorem finite_law_limit {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    (V : Finset LatticeSite) (f : (V→Bool)→ℝ) :
    Tendsto (fun n=>Gibbs.finiteLaw x y V true n f) atTop (𝓝 (law x y V f)) := by
  obtain ⟨L,_,hp,hm⟩:=Gibbs.cylinder_monotone_comparisons V f
  obtain ⟨A,hA⟩:=monotone_law_limit hx hy V _ hp
  obtain ⟨B,hB⟩:=monotone_law_limit hx hy V _ hm
  have he : Tendsto (fun n=>Gibbs.finiteLaw x y V true n f) atTop (𝓝 ((A-B)/2)) := by
    convert (hA.sub hB).div_const 2 using 1
    funext n
    simp only [map_add,map_sub]
    ring
  unfold law
  rw [he.limUnder_eq]
  exact he

theorem atom_expansion {V : Finset LatticeSite} (f : (V→Bool)→ℝ) :
    (∑ a : V→Bool, f a • atom a)=f := by
  funext b
  simp [Finset.sum_apply,Pi.smul_apply,atom,smul_eq_mul]

def weights (x y : ℝ) (V : Finset LatticeSite) (a : V→Bool) :=
  law x y V (atom a)

theorem mean_weights {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (V : Finset LatticeSite)
    (f : (V→Bool)→ℝ) : mean (weights x y V) f=law x y V f := by
  have h := tendsto_finsetSum Finset.univ (fun (a : V→Bool) _=>
    (finite_law_limit hx hy V (atom a)).const_mul (f a))
  have prop (n : ℕ) :
      (∑ a : V→Bool,f a*Gibbs.finiteLaw x y V true n (atom a)) = Gibbs.finiteLaw x y V true n f := by
    calc
      _=Gibbs.finiteLaw x y V true n (∑ a,f a • atom a) := by
        simp only [map_sum,map_smul,smul_eq_mul]
      _=_ := congrArg _ (atom_expansion f)
  simp only [prop] at h
  have he:=tendsto_nhds_unique h (finite_law_limit hx hy V f)
  simpa only [mean,weights,mul_comm] using he

theorem weights_probability {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (V : Finset LatticeSite) :
    (∀ a,0≤weights x y V a) ∧ (∑ a,weights x y V a)=1 := by
  refine ⟨fun a=>ge_of_tendsto (finite_law_limit hx hy V (atom a))
    (.of_forall (fun n=>finite_positive x y V n (fun b=>by unfold atom;split_ifs <;> norm_num))),?_⟩
  have ht:=finite_law_limit hx hy V (fun _=>1)
  simp only [finite_const] at ht
  have he:=tendsto_nhds_unique ht (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1))
  simpa only [mean,mul_one] using (mean_weights hx hy V (fun _=>1)).trans he

end
end LinIsing.UISDC.EnergyField

/- UISDCFieldLocalTilt -/

/-! A field acting on a finite E is a bounded change of measure in the
actual plus state. The finite law obtained by restricting the zero-field
square-box limit is used in its numerator and its denominator. -/
namespace LinIsing.UISDC.EnergyField
noncomputable section
open Set Filter BoundaryJets.Physical IsingBulk.Anisotropic.PhysicalField
open scoped Topology BigOperators

def observedSites (E : Finset LatticeSite) := insert (0:LatticeSite) E

def originSpin (E : Finset LatticeSite) := Gibbs.localSpin (⟨0,Finset.mem_insert_self _ _⟩ : observedSites E)

def setSpin (E : Finset LatticeSite) (i : E) :=
  Gibbs.localSpin (⟨i,Finset.mem_insert_of_mem i.property⟩ : observedSites E)

def localField (E : Finset LatticeSite) (z : LatticeSite) : ℝ := if z∈E then 1 else 0

def changedMean (β x y : ℝ) (E : Finset LatticeSite) : ℝ→ℝ :=
  tiltedMean β (weights x y (observedSites E)) (originSpin E)
    (fun a=>∑ i:E,setSpin E i a)

theorem finite_zerofield_test (x y : ℝ) (V : Finset LatticeSite) (n : ℕ) (f : (V→Bool)→ℝ) :
    Gibbs.finiteLaw x y V true n f=
      isingExpectation (squareBox n) 1 x y (fun _=>0)
        (fun a=>f (Gibbs.localSpins V (Gibbs.fillBox true n a))) := by
  change Gibbs.boundaryMean _ _ _ _ _=_
  rw [Gibbs.plus_boundaryMean]

theorem local_observables (E : Finset LatticeSite) (n : ℕ) (a : IsingConfiguration (squareBox n)) :
    let b:=Gibbs.localSpins (observedSites E) (Gibbs.fillBox true n a)
    originSpin E b=plusSpin a 0 ∧ ∀ i:E,setSpin E i b=plusSpin a i := by
  exact ⟨Gibbs.plus_splice _ _,fun i=>Gibbs.plus_splice _ _⟩

theorem finite_local_observable {E V : Finset LatticeSite} (h : E⊆V) (a : IsingConfiguration V) :
    fieldObservable V (localField E) a=∑ i:E,plusSpin a i := by
  classical
  unfold fieldObservable
  rw [Finset.sum_coe_sort V (fun i=>localField E i*plusSpin a i),
    Finset.sum_coe_sort E (fun i=>plusSpin a i)]
  simp only [localField,ite_mul,one_mul,zero_mul]
  have hset : V.filter (fun i=>i∈E)=E := by
    ext i
    exact Finset.mem_filter.trans ⟨And.right,fun hi=>⟨h hi,hi⟩⟩
  rw [←Finset.sum_filter,hset]

theorem finite_local_tilt {β Jx Jy : ℝ} {E : Finset LatticeSite} {n : ℕ} (hE : E⊆squareBox n)
    (u : ℝ) :
    boxMean β Jx Jy (fun i=>u*localField E i) 0 n=
      Gibbs.finiteLaw (β*Jx) (β*Jy) (observedSites E) true n
        (fun b=>originSpin E b*Real.exp ((β*(∑ i:E,setSpin E i b))*u)) /
      Gibbs.finiteLaw (β*Jx) (β*Jy) (observedSites E) true n
        (fun b=>Real.exp ((β*(∑ i:E,setSpin E i b))*u)) := by
  rw [finite_zerofield_test,finite_zerofield_test]
  unfold boxMean
  have he:=isingExpectation_add_field (squareBox n) β Jx Jy u (fun _=>0)
    (localField E) (fun a=>plusSpin a 0)
  simp only [zero_add] at he
  rw [he]
  have hw:=isingWeight_beta_scaling (squareBox n) β Jx Jy (fun _=>0)
  simp only [mul_zero] at hw
  simp only [tiltedMean,isingExpectation,mean,hw,finite_local_observable hE,
    (local_observables E n _).1,(local_observables E n _).2,mul_assoc]

theorem local_tilt_limit {β Jx Jy : ℝ} (hβ : 0<β) (hx : 0≤Jx) (hy : 0≤Jy)
    (E : Finset LatticeSite) (u : ℝ) :
    Tendsto (fun n=>boxMean β Jx Jy (fun i=>u*localField E i) 0 n) atTop
      (𝓝 (changedMean β (β*Jx) (β*Jy) E u)) := by
  let x:=β*Jx
  let y:=β*Jy
  have hx' : 0≤x := mul_nonneg hβ.le hx
  have hy' : 0≤y := mul_nonneg hβ.le hy
  let V:=observedSites E
  let W := fun b : V→Bool => Real.exp ((β*(∑ i:E,setSpin E i b))*u)
  obtain ⟨hpos,hnorm⟩:=weights_probability hx' hy' V
  have hden : law x y V W ≠ 0 := by
    rw [←mean_weights hx' hy']
    apply ne_of_gt
    apply Finset.sum_pos'
    · exact fun b _=>mul_nonneg (hpos b) (Real.exp_pos _).le
    · have hex : ∃ b,0<weights x y V b := by
        by_contra! hneg
        have hzero : ∀ b,weights x y V b=0 := fun b=>le_antisymm (hneg b) (hpos b)
        simp [hzero] at hnorm
      obtain ⟨b,hb⟩:=hex
      exact ⟨b,Finset.mem_univ _,mul_pos hb (Real.exp_pos _)⟩
  have ht:=(finite_law_limit hx' hy' V (fun b=>originSpin E b*W b)).div
    (finite_law_limit hx' hy' V W) hden
  have he : law x y V (fun b=>originSpin E b*W b)/law x y V W =
      changedMean β (β*Jx) (β*Jy) E u := by
    rw [←mean_weights hx' hy',←mean_weights hx' hy']
    simp only [changedMean,tiltedMean,mean,mul_assoc,x,y,W,V]
  rw [he] at ht
  apply ht.congr'
  filter_upwards [Gibbs.finite_in_box E] with n hn
  exact (finite_local_tilt hn u).symm

theorem genuine_local_field {β Jx Jy : ℝ} (ghs : Graph.publishedFiniteGraphGHS)
    (hβ : 0<β) (hx : 0≤Jx) (hy : 0≤Jy) (E : Finset LatticeSite) {u : ℝ} (hu : 0≤u) :
    changedMean β (β*Jx) (β*Jy) E u =
      plusMean β Jx Jy (fun i=>u*localField E i) 0 ∧
    changedMean β (β*Jx) (β*Jy) E u ≤ plusMean β Jx Jy (fun _=>u) 0 := by
  have hloc (i) : 0≤u*localField E i := mul_nonneg hu (by unfold localField;split_ifs <;> norm_num)
  have hupper (i) : u*localField E i≤u := by unfold localField;split_ifs <;> simp [hu]
  have hK:=spin_covariance_from_ghs ghs
  have ht:=local_tilt_limit hβ hx hy E u
  refine ⟨tendsto_nhds_unique ht (boxMean_tendsto_plusMean hK hβ hx hy _ hloc _),?_⟩
  exact le_of_tendsto_of_tendsto' ht (boxMean_tendsto_plusMean hK hβ hx hy _ (fun _=>hu) _)
    (fun n=>finite_ising_field_monotonicity hK (squareBox n) hβ.le hx hy _ _ hloc hupper 0)

end
end LinIsing.UISDC.EnergyField

/- UISDCFieldDerivative -/

/-! The lower bound in the energy-field argument. At zero, the finite local
tilt has the derivative β times the sum of the spin covariances over exactly E.
The exhausting local fields are compared with the same uniform field. -/
namespace LinIsing.UISDC.EnergyField
noncomputable section
open Set Filter BoundaryJets.Physical IsingBulk.Anisotropic.PhysicalField
open scoped Topology BigOperators

theorem local_covariance {β Jx Jy : ℝ} (ghs : Graph.publishedFiniteGraphGHS)
    (hβ : 0<β) (hx : 0≤Jx) (hy : 0≤Jy) (E : Finset LatticeSite) (i : E) :
    covariance (weights (β*Jx) (β*Jy) (observedSites E)) (originSpin E) (setSpin E i)=
      plusCovariance β Jx Jy (fun _=>0) 0 i := by
  let V:=observedSites E
  let p:=fun f : (V→Bool)→ℝ => law (β*Jx) (β*Jy) V f
  have ht := finite_law_limit (mul_nonneg hβ.le hx) (mul_nonneg hβ.le hy) V
  have hmk (f : (V→Bool)→ℝ) : mean (weights (β*Jx) (β*Jy) V) f=p f :=
    mean_weights (mul_nonneg hβ.le hx) (mul_nonneg hβ.le hy) V f
  unfold covariance
  rw [hmk,hmk,hmk]
  have hc := (ht (fun b=>originSpin E b*setSpin E i b)).sub
    ((ht (originSpin E)).mul (ht (setSpin E i)))
  have eqn (n : ℕ) :
      Gibbs.finiteLaw (β*Jx) (β*Jy) V true n (fun b=>originSpin E b*setSpin E i b)-
        Gibbs.finiteLaw (β*Jx) (β*Jy) V true n (originSpin E)*
        Gibbs.finiteLaw (β*Jx) (β*Jy) V true n (setSpin E i)=
      boxCovariance β Jx Jy (fun _=>0) 0 i n := by
    unfold boxCovariance
    rw [isingCovariance_beta_scaling]
    simp only [finite_zerofield_test,mul_zero,
      V,(local_observables E n _).1,(local_observables E n _).2]
    rfl
  exact tendsto_nhds_unique (hc.congr' (.of_forall eqn))
    (boxCovariance_tendsto_plusCovariance (Graph.squareBox_GHS ghs) hβ hx hy _ (fun _=>le_rfl) _ _)

theorem genuine_local_slope {β Jx Jy : ℝ} (ghs : Graph.publishedFiniteGraphGHS)
    (hβ : 0<β) (hx : 0≤Jx) (hy : 0≤Jy) (E : Finset LatticeSite) :
    HasDerivAt (changedMean β (β*Jx) (β*Jy) E)
      (β*∑ i:E,plusCovariance β Jx Jy (fun _=>0) 0 i) 0 := by
  have ht:=tiltedMean_sum_hasDerivAt_zero β (weights (β*Jx) (β*Jy) (observedSites E))
    (originSpin E) (setSpin E) (weights_probability (mul_nonneg hβ.le hx) (mul_nonneg hβ.le hy) _).2
  simp only [local_covariance ghs hβ hx hy] at ht
  exact ht

theorem physical_plus_right_derivative (ongp : External.publishedONGP)
    (ghs : Graph.publishedFiniteGraphGHS) (phase : Phase) {β Jx Jy : ℝ}
    (hβ : 0<β) (hx : 0<Jx) (hy : 0<Jy) (hph : realPhase phase (β*Jx) (β*Jy)) :
    HasDerivWithinAt (fun u=>plusMean β Jx Jy (fun _=>u) 0)
      (β*∑' v,realConnected phase (β*Jx) (β*Jy) v) (Ioi 0) 0 := by
  obtain ⟨he,hs,_⟩:=physical_covariance_sum ongp ghs phase hβ hx hy hph
  rw [←he]
  apply IsingBulk.Anisotropic.FormFactors.uniform_field_right_derivative _
    (fun n=>changedMean β (β*Jx) (β*Jy) (squareBox n))
    (fun n=>β*∑ i:squareBox n,plusCovariance β Jx Jy (fun _=>0) 0 i) _
  · intro n
    simpa only [zero_mul] using (genuine_local_field ghs hβ hx.le hy.le (squareBox n) (u:=0) le_rfl).1
  · intro n u hu
    exact (genuine_local_field ghs hβ hx.le hy.le (squareBox n) hu.le).2
  · exact fun n=>genuine_local_slope ghs hβ hx.le hy.le _
  · apply Filter.Tendsto.const_mul
    have hbox : Tendsto squareBox atTop atTop := by
      rw [tendsto_atTop]
      exact Gibbs.finite_in_box
    simp only [Finset.sum_coe_sort]
    exact hs.hasSum.comp hbox
  · exact fun u hu=>plus_uniform_secant ghs hβ hx.le hy.le hu hs

end
end LinIsing.UISDC.EnergyField

/- UISDCSignedFieldOrder -/

/-! Stochastic order for arbitrary common signed fields. Ferromagnetic
bonds remain nonnegative. This lets positive and negative local variations
of the high-temperature state be tested in the same plus-box exhaustion. -/
namespace LinIsing.UISDC.EnergyField
noncomputable section
open Set Filter BoundaryJets.Physical IsingBulk.Anisotropic.PhysicalField Gibbs
open scoped Topology BigOperators

def signedExponent (x y : ℝ) (h : LatticeSite→ℝ) (V : Finset LatticeSite)
    (ξ : External.Configuration) (a : V→Bool) :=
  physicalLogWeight x y V ξ a + ∑ i:V,h i*localSpin i a

theorem local_raise_field (V : Finset LatticeSite) (h : LatticeSite→ℝ) (a : V→Bool)
    (p : V) (ha : a p=false) :
    (∑ i:V,h i*localSpin i (raiseSites {p} a))-(∑ i:V,h i*localSpin i a)=2*h p := by
  classical
  rw [←Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single p]
  · simp [localSpin,raiseSites,ha];ring
  · intro i _ hi
    simp [localSpin,raiseSites,hi]
  · simp

theorem signed_order {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    {h k : LatticeSite→ℝ} (hh : h≤k) {V : Finset LatticeSite}
    {ξ ζ : External.Configuration} (ho : ξ≤ζ) (f : (V→Bool)→ℝ) (hf : Monotone f) :
    (∑ a,f a*boltzmann (signedExponent x y h V ξ) a)≤
      ∑ a,f a*boltzmann (signedExponent x y k V ζ) a := by
  apply monotone_expectation_of_updates _ _ _ f hf
  intro a b hab p ha hb
  have he:=physical_single_update hx hy ho hab p ha hb
  rw [single_update_eq,single_update_eq,heatProbability_le] at he ⊢
  dsimp only [signedExponent]
  linarith only [he,local_raise_field V h a p ha,local_raise_field V k b p hb,hh p]

theorem plus_signed_weight (β Jx Jy : ℝ) (h : LatticeSite→ℝ) (V : Finset LatticeSite)
    (a : V→Bool) :
    boltzmann (signedExponent (β*Jx) (β*Jy) (fun i=>β*h i) V (fun _=>true)) a=
      isingWeight V β Jx Jy h a := by
  have he (b : V→Bool) : signedExponent (β*Jx) (β*Jy) (fun i=>β*h i) V (fun _=>true) b =
      -β*isingHamiltonian V Jx Jy h b := by
    have hl (i : V) : localSpin i b=plusSpin b i := by simp [localSpin,plusSpin,i.property]
    simp only [signedExponent,physicalLogWeight,External.finiteLocalEnergy,plus_splice,hl,
      isingHamiltonian,fieldObservable,mul_assoc,←Finset.mul_sum]
    ring
  simp only [boltzmann,isingWeight,isingPartition,he]

theorem general_field_order {β Jx Jy : ℝ} (hβ : 0≤β) (hx : 0≤Jx) (hy : 0≤Jy)
    {h k : LatticeSite→ℝ} (hh : h≤k) (V : Finset LatticeSite) (o : LatticeSite) :
    isingExpectation V β Jx Jy h (fun a=>plusSpin a o) ≤
      isingExpectation V β Jx Jy k (fun a=>plusSpin a o) := by
  have hf : Monotone (fun a : V→Bool=>plusSpin a o) := by
    by_cases ho : o∈V
    · have hspin : (fun a : V→Bool=>plusSpin a o)=localSpin (⟨o,ho⟩:V) := by
        funext a
        simp only [plusSpin,dite_eq_left ho,localSpin]
      rw [hspin]
      exact localSpin_monotone _
    · simp only [plusSpin,dite_eq_right ho]
      exact monotone_const
  have he:=signed_order (mul_nonneg hβ hx) (mul_nonneg hβ hy)
    (h:=fun i=>β*h i) (k:=fun i=>β*k i) (fun i=>mul_le_mul_of_nonneg_left (hh i) hβ)
    (ξ:=fun _=>true) (le_refl _) (fun a : V→Bool=>plusSpin a o) hf
  simpa only [plus_signed_weight,isingExpectation,mean,mul_comm] using he

theorem signed_box_limit {β Jx Jy : ℝ} (hβ : 0<β) (hx : 0≤Jx) (hy : 0≤Jy)
    (h : LatticeSite→ℝ) (o : LatticeSite) :
    Tendsto (boxMean β Jx Jy h o) atTop (𝓝 (plusMean β Jx Jy h o)) := by
  have hanti : Antitone (boxMean β Jx Jy h o) := by
    intro n m hnm
    let V:=squareBox n
    let W:=squareBox m
    have hVW : V⊆W:=squareBox_mono hnm
    have hl:=ising_large_field_pins_plus W hβ Jx Jy h (exteriorPinField V)
      (exteriorPinField_nonneg _) (fun a=>plusSpin a o)
    rw [pinned_exterior_eq_smaller hVW] at hl
    simp_rw [plusSpin_extendPlus] at hl
    apply ge_of_tendsto hl
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    exact general_field_order hβ.le hx hy (fun i=>le_add_of_nonneg_right (mul_nonneg hu (exteriorPinField_nonneg V i))) W o
  exact tendsto_atTop_ciInf hanti (boxMean_bddBelow _ _ _ _ _)

theorem signedExponent_flip (x y : ℝ) (h : LatticeSite→ℝ) (V : Finset LatticeSite)
    (ξ : External.Configuration) (a : V→Bool) :
    signedExponent x y (fun i=>-h i) V (flip ξ) (flip a)=signedExponent x y h V ξ a := by
  have hl (i : V) : localSpin i (flip a)= -localSpin i a := by
    cases ha : a i <;> simp [localSpin,Gibbs.flip,ha]
  simp [signedExponent,physicalLogWeight_flip,hl]

theorem signed_spin_flip (β Jx Jy : ℝ) (h : LatticeSite→ℝ) (V : Finset LatticeSite)
    (a : V→Bool) :
    boltzmann (signedExponent (β*Jx) (β*Jy) (fun i=>-(β*h i)) V (fun _=>false)) (flip a)=
      isingWeight V β Jx Jy h a := by
  rw [←plus_signed_weight]
  change boltzmann (signedExponent _ _ (fun i=> -(β*h i)) V (flip (fun _=>true))) (flip a)=_
  unfold boltzmann
  rw [signedExponent_flip]
  congr 1
  apply Fintype.sum_equiv (flipEquiv V) _ _
  intro b
  change Real.exp (signedExponent _ _ (fun i=>-(β*h i)) V (Gibbs.flip (fun _=>true)) b)=Real.exp (signedExponent _ _ (fun i=>β*h i) V (fun _=>true) (Gibbs.flip b))
  rw [←signedExponent_flip _ _ (fun i=>β*h i) V (fun _=>true) (flip b),flip_twice]

theorem reflected_plus_order {β Jx Jy : ℝ} (hβ : 0≤β) (hx : 0≤Jx) (hy : 0≤Jy)
    (h : ℝ) (n : ℕ) :
    -boxMean β Jx Jy (fun _=>-h) 0 n≤boxMean β Jx Jy (fun _=>h) 0 n := by
  let V:=squareBox n
  let p : V := ⟨0,square_origin n⟩
  let k := fun _ : LatticeSite=>β*h
  have hh:=signed_order (mul_nonneg hβ hx) (mul_nonneg hβ hy) (h:=k) (k:=k) (le_refl _)
    (ξ:=fun _=>false) (ζ:=fun _=>true) (fun _=>Bool.false_le _) (localSpin p) (localSpin_monotone _)
  have he (a : V→Bool) : localSpin p a=plusSpin a 0 := by simp [p,V,localSpin,plusSpin,square_origin]
  have hw (a : V→Bool) : boltzmann (signedExponent (β*Jx) (β*Jy) k V (fun _=>false)) (flip a)=
      isingWeight V β Jx Jy (fun _=>-h) a := by simpa [k] using signed_spin_flip β Jx Jy (fun _=>-h) V a
  have hm : (∑ a,localSpin p a*boltzmann (signedExponent (β*Jx) (β*Jy) k V (fun _=>false)) a)=
      -boxMean β Jx Jy (fun _=>-h) 0 n := by
    rw [←(flipEquiv V).sum_comp (fun a=>localSpin p a*boltzmann (signedExponent _ _ k V (fun _=>false)) a)]
    unfold boxMean isingExpectation mean
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    change localSpin p (flip a)*boltzmann _ (flip a)=_
    rw [hw]
    have hspin : localSpin p (flip a)= -localSpin p a := by cases e : a p <;> simp [localSpin,Gibbs.flip,e]
    rw [hspin,he]
    ring
  rw [hm] at hh
  simpa only [k,plus_signed_weight,he,boxMean,isingExpectation,mean,mul_comm] using hh

end
end LinIsing.UISDC.EnergyField

/- UISDCFieldPhysicalResponse -/

/-! Anisotropic manuscript 1190–1211. The plus-box definition is used on
both sides of zero. At high temperature its zero-field mean vanishes.
Spin reversal gives one bound on the negative side; negative finite local
tilts give the other bound with slopes exhausting the same covariance sum. -/
namespace LinIsing.UISDC.EnergyField
noncomputable section
open BoundaryJets.Physical Set Filter
open scoped Topology BigOperators

def thermalMagnetization (β Jx Jy : ℝ) (u : ℝ) :=
  limUnder atTop (boxMean β Jx Jy (fun _=>u) 0)

theorem true_uniform_magnetization {β Jx Jy : ℝ} (hβ : 0<β) (hx : 0≤Jx) (hy : 0≤Jy) :
    thermalMagnetization β Jx Jy=fun u=>plusMean β Jx Jy (fun _=>u) 0 := by
  funext u
  exact (signed_box_limit hβ hx hy (fun _=>u) 0).limUnder_eq

theorem negative_local_upper {β Jx Jy : ℝ} (hβ : 0<β) (hx : 0≤Jx) (hy : 0≤Jy)
    (E : Finset LatticeSite) {u : ℝ} (hu : u≤0) :
    plusMean β Jx Jy (fun _=>u) 0 ≤ changedMean β (β*Jx) (β*Jy) E u := by
  have hle (i : LatticeSite) : u≤u*localField E i := by unfold localField;split_ifs <;> simp [hu]
  exact le_of_tendsto_of_tendsto' (signed_box_limit hβ hx hy _ _) (local_tilt_limit hβ hx hy E u)
    (fun n=>general_field_order hβ.le hx hy hle _ _)

theorem two_sided_from_flip {m : ℝ→ℝ} {L : ℝ} (h₀ : m 0=0)
    (hr : HasDerivWithinAt m L (Ioi 0) 0)
    (hflip : ∀ u : ℝ, -m (-u)≤m u)
    (g : ℕ→ℝ→ℝ) (d : ℕ→ℝ) (hd : Tendsto d atTop (𝓝 L))
    (hg : ∀ n,g n 0=0 ∧ HasDerivAt (g n) (d n) 0 ∧ ∀ u<0,m u≤g n u) :
    HasDerivAt m L 0 := by
  have ht:=(hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ)∉Ioi 0 by simp)).1 hr
  apply hasDerivAt_iff_tendsto_slope_left_right.mpr
  refine ⟨tendsto_order.mpr ⟨?_,?_⟩,ht⟩
  · intro a ha
    obtain ⟨n,hn⟩:=(hd.eventually (Ioi_mem_nhds ha)).exists
    have hg':=(hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ)∉Iio 0 by simp)).1
      (hg n).2.1.hasDerivWithinAt
    filter_upwards [hg'.eventually (Ioi_mem_nhds hn),self_mem_nhdsWithin] with u hu hu'
    apply hu.trans_le
    simp only [slope_def_field,(hg n).1,h₀,sub_zero,div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right ((hg n).2.2 u hu') (inv_nonpos.mpr (le_of_lt hu'))
  · intro a ha
    have hn : Tendsto (fun x : ℝ=>-x) (𝓝[<] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      swap
      · filter_upwards [self_mem_nhdsWithin (s:=Iio (0:ℝ))] with x hx
        change x < 0 at hx
        change 0 < -x
        exact neg_pos.mpr hx
      simpa only [neg_zero] using (continuous_neg.continuousAt.tendsto
        (x:=(0:ℝ))).mono_left (nhdsWithin_le_nhds (s:=Iio (0:ℝ)))
    have he:=ht.comp hn
    filter_upwards [he.eventually (Iio_mem_nhds ha),self_mem_nhdsWithin] with u hu hu'
    apply lt_of_le_of_lt _ hu
    change slope m 0 u ≤ slope m 0 (-u)
    simp only [slope_def_field,h₀,sub_zero,div_eq_mul_inv,inv_neg]
    rw [mul_neg,←neg_mul]
    exact mul_le_mul_of_nonpos_right (hflip u) (inv_nonpos.mpr (le_of_lt hu'))

set_option maxHeartbeats 1500000 in
theorem energy_field_derivative (ongp : External.publishedONGP) (ghs : Graph.publishedFiniteGraphGHS)
    (phase : Phase) {β Jx Jy : ℝ} (hβ : 0<β) (hx : 0<Jx) (hy : 0<Jy)
    (hph : realPhase phase (β*Jx) (β*Jy)) :
    let m:=thermalMagnetization β Jx Jy
    let χ:=β*(∑' v,realConnected phase (β*Jx) (β*Jy) v)
    (∀ u,Tendsto (boxMean β Jx Jy (fun _=>u) 0) atTop (𝓝 (m u))) ∧
    susceptibility phase (((β*Jx:ℝ):ℂ),((β*Jy:ℝ):ℂ)) =
      ((∑' v,realConnected phase (β*Jx) (β*Jy) v:ℝ):ℂ) ∧
    match phase with
    | .high => HasDerivAt m χ 0
    | .low => HasDerivWithinAt m χ (Ici 0) 0 := by
  dsimp only
  rw [true_uniform_magnetization hβ hx.le hy.le]
  obtain ⟨he,hs,hχ⟩:=physical_covariance_sum ongp ghs phase hβ hx hy hph
  have hr:=physical_plus_right_derivative ongp ghs phase hβ hx hy hph
  refine ⟨fun _=>signed_box_limit hβ hx.le hy.le _ _,by rwa [he] at hχ,?_⟩
  cases phase with
  | low => exact hr.Ici_of_Ioi
  | high =>
    have hzero : plusMean β Jx Jy (fun _=>0) 0=0 := by
      apply tendsto_nhds_unique (signed_box_limit hβ hx.le hy.le _ _)
      have ht:=(ongp .high _ _ hph).1
      have hf (n : ℕ) : boxMean β Jx Jy (fun _=>0) 0 n=External.plusMean (β*Jx) (β*Jy) n := by
        unfold boxMean External.plusMean
        rw [isingExpectation_beta_scaling]
        simp only [mul_zero]
        rfl
      simp only [realSquaredMagnetization,Real.sqrt_zero] at ht
      exact ht.congr' (.of_forall fun n=>(hf n).symm)
    have hsums : Tendsto (fun n=>β*∑ i:squareBox n,plusCovariance β Jx Jy (fun _=>0) 0 i)
        atTop (𝓝 (β*∑' v,realConnected .high (β*Jx) (β*Jy) v)) := by
      rw [←he]
      apply Filter.Tendsto.const_mul
      have hbox : Tendsto squareBox atTop atTop := tendsto_atTop.mpr Gibbs.finite_in_box
      simp only [Finset.sum_coe_sort]
      exact hs.hasSum.comp hbox
    have hflip (u : ℝ) : -plusMean β Jx Jy (fun _=>-u) 0 ≤ plusMean β Jx Jy (fun _=>u) 0 := by
      exact le_of_tendsto_of_tendsto' (signed_box_limit hβ hx.le hy.le (fun _=>-u) 0).neg
        (signed_box_limit hβ hx.le hy.le _ 0) (reflected_plus_order hβ.le hx.le hy.le u)
    apply two_sided_from_flip hzero hr hflip (fun n=>changedMean β (β*Jx) (β*Jy) (squareBox n)) _ hsums
    intro n
    refine ⟨?_,genuine_local_slope ghs hβ hx.le hy.le _,fun u hu=>negative_local_upper hβ hx.le hy.le _ hu.le⟩
    simpa [hzero] using (genuine_local_field ghs hβ hx.le hy.le (squareBox n) (u:=0) le_rfl).1

/-- The real temperature parameter in (4.25) is twice the horizontal bond
in dimensionless units. The field in the Hamiltonian is an energy, so its
derivative carries the factor β on the complete lattice susceptibility. -/
theorem temperature_slice_energy (ongp : External.publishedONGP) (ghs : Graph.publishedFiniteGraphGHS)
    (phase : Phase) {t J r : ℝ} (ht : 0<t) (hJ : 0<J) (hr : 0<r)
    (hph : realPhase phase (t/2) (r*t/2)) :
    let β:=t/(2*J)
    let m:=thermalMagnetization β J (r*J)
    let χ:=β*∑' v,realConnected phase (t/2) (r*t/2) v
    (∀ u,Tendsto (boxMean β J (r*J) (fun _=>u) 0) atTop (𝓝 (m u))) ∧
      energySusceptibility phase r J (t:ℂ)=(χ:ℂ) ∧
      match phase with
      | .high => HasDerivAt m χ 0
      | .low => HasDerivWithinAt m χ (Ici 0) 0 := by
  dsimp only
  let β:=t/(2*J)
  have hβ : 0<β := div_pos ht (by positivity)
  have ex : β*J=t/2 := by dsimp only [β];field_simp [ne_of_gt hJ]
  have ey : β*(r*J)=r*t/2 := by dsimp only [β];field_simp [ne_of_gt hJ]
  obtain ⟨hM,hχ,hd⟩:=energy_field_derivative ongp ghs phase hβ hJ (mul_pos hr hJ)
    (by simpa only [ex,ey] using hph)
  rw [ex,ey] at hχ
  refine ⟨hM,?_,?_⟩
  swap
  · cases phase <;> simpa only [ex,ey] using hd
  change (t:ℂ)/(2*(J:ℂ))*susceptibility phase ((t:ℂ)/2,(r:ℂ)*(t:ℂ)/2)=_
  push_cast at hχ ⊢
  rw [hχ]

end
end LinIsing.UISDC.EnergyField

