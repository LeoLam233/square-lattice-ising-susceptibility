import IsingCommon.UISDCFiniteGHS

/-! CGN theorem 1.5 in its finite ferromagnetic scope, and its use for
fixed-plus square lattice boxes. Nonnegative repeated fields and bonds
may be added; this leaves the finite Gibbs distribution unchanged. -/
noncomputable section
namespace LinIsing.UISDC.Graph
open BoundaryJets.Physical IsingBulk.Anisotropic.PhysicalField
open scoped BigOperators

def sgn {ι : Type*} (σ : ι → Bool) (x : ι) : ℝ := if σ x then 1 else -1

def weights {Ω : Type*} [Fintype Ω] (exponent : Ω → ℝ) (σ : Ω) : ℝ :=
  Real.exp (exponent σ) / (∑ τ,Real.exp (exponent τ))

def exponent {V E H : Type*} [Fintype E] [Fintype H]
    (a b : E → V) (J : E → ℝ) (i : H → V) (h : H → ℝ) (σ : V → Bool) : ℝ :=
  ∑ e, J e * sgn σ (a e) * sgn σ (b e) + ∑ u,h u*sgn σ (i u)

/-- Equivalent finite-graph parametrization of the site fields used by
CGN, Theorem 1.5. Each bond and local field is explicitly nonnegative. -/
def publishedFiniteGraphGHS : Prop :=
  ∀ (V E H : Type) [Fintype V] [DecidableEq V] [Fintype E] [Fintype H],
    ∀ (a b : E → V) (J : E → ℝ) (i : H → V) (h : H → ℝ),
    (∀ e,0 ≤ J e) → (∀ u,0 ≤ h u) → ∀ x y z : V,
    thirdCumulant (weights (exponent a b J i h))
      (fun σ => sgn σ x) (fun σ => sgn σ y) (fun σ => sgn σ z) ≤ 0

theorem repeated_fields {V H : Type*} [Fintype V] [Fintype H] [DecidableEq V]
    (i : H → V) (h : H → ℝ) (σ : V → Bool) :
    ∑ u,h u*sgn σ (i u) = ∑ x, (∑ u, if i u=x then h u else 0)*sgn σ x := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp [ite_mul, Finset.sum_ite_eq]

theorem weights_add_constant {Ω : Type*} [Fintype Ω] (F : Ω → ℝ) (c : ℝ) :
    weights (fun σ => F σ+c) = weights F := by
  funext σ
  unfold weights
  simp only [Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero _)

def site {V : Finset LatticeSite} (x : LatticeSite) : Option V :=
  if h : x ∈ V then some ⟨x,h⟩ else none

def pinned {V : Type*} (σ : V → Bool) : Option V → ℝ
  | none => 1
  | some x => sgn σ x

theorem pinned_site {V : Finset LatticeSite} (σ : IsingConfiguration V) (i : LatticeSite) :
    pinned σ (site (V:=V) i) = plusSpin σ i := by
  unfold site plusSpin
  split <;> rfl

def bondScale {V : Type*} (a b : Option V) (J : ℝ) : ℝ :=
  if a.isSome && b.isSome then J else 0

def fieldScale {V : Type*} (a b : Option V) (J : ℝ) : ℝ :=
  if a.isSome != b.isSome then J else 0

def constantScale {V : Type*} (a b : Option V) (J : ℝ) : ℝ :=
  if a.isNone && b.isNone then J else 0

def fieldSite {V : Type*} (a b : Option V) (base : V) : V := (a <|> b).getD base

/-- An internal bond stays a pair, a boundary-crossing bond adds its
entire nonnegative strength to the remaining site's field, two pins add a
constant that cancels from every Gibbs weight. -/
theorem pin_bond {V : Type*} (a b : Option V) (base : V) (J : ℝ) (σ : V → Bool) :
    J*pinned σ a*pinned σ b =
      bondScale a b J*sgn σ (a.getD base)*sgn σ (b.getD base) +
      fieldScale a b J*sgn σ (fieldSite a b base) + constantScale a b J := by
  cases a <;> cases b <;> simp [bondScale,fieldScale,constantScale,pinned,fieldSite]

abbrev Bonds (V : Finset LatticeSite) := ↥(horizontalBondAnchors V) ⊕ ↥(verticalBondAnchors V)

def start {V : Finset LatticeSite} : Bonds V → LatticeSite
  | Sum.inl x => x.val
  | Sum.inr x => x.val

def nextSite {V : Finset LatticeSite} : Bonds V → LatticeSite
  | Sum.inl x => (x.val.1+1,x.val.2)
  | Sum.inr x => (x.val.1,x.val.2+1)

def strength {V : Finset LatticeSite} (β Jx Jy : ℝ) : Bonds V → ℝ
  | Sum.inl _ => β*Jx
  | Sum.inr _ => β*Jy

def source {V : Finset LatticeSite} (e : Bonds V) := site (V:=V) (start e)
def target {V : Finset LatticeSite} (e : Bonds V) := site (V:=V) (nextSite e)

theorem box_log_density {V : Finset LatticeSite} (β Jx Jy : ℝ) (h : LatticeSite → ℝ)
    (σ : IsingConfiguration V) :
    -β * isingHamiltonian V Jx Jy h σ =
      (∑ e : Bonds V, strength β Jx Jy e*pinned σ (source e)*pinned σ (target e)) +
        ∑ x : V, (β*h x)*sgn σ x := by
  rw [Fintype.sum_sum_type]
  unfold source target
  simp only [pinned_site, start, nextSite, strength, mul_assoc, ← Finset.mul_sum]
  unfold isingHamiltonian fieldObservable
  have hs (x : V) : plusSpin σ x = sgn σ x := by simp [plusSpin,x.2,sgn]
  simp_rw [hs]
  rw [Finset.sum_coe_sort (horizontalBondAnchors V) (fun x => plusSpin σ x * plusSpin σ (x.1+1,x.2)),
    Finset.sum_coe_sort (verticalBondAnchors V) (fun x => plusSpin σ x * plusSpin σ (x.1,x.2+1))]
  ring

private theorem plus_field_model {V : Finset LatticeSite} (base : V) (β Jx Jy : ℝ)
    (h : LatticeSite → ℝ) :
    isingWeight V β Jx Jy h =
      weights (exponent (fun e : Bonds V => (source e).getD base) (fun e => (target e).getD base)
        (fun e => bondScale (source e) (target e) (strength β Jx Jy e))
        (Sum.elim id (fun e : Bonds V => fieldSite (source e) (target e) base))
        (Sum.elim (fun x : V => β*h x) (fun e : Bonds V =>
          fieldScale (source e) (target e) (strength β Jx Jy e)))) := by
  let c := ∑ e : Bonds V, constantScale (source e) (target e) (strength β Jx Jy e)
  change weights (fun σ => -β*isingHamiltonian V Jx Jy h σ) = _
  conv_rhs => rw [← weights_add_constant _ c]
  congr 1
  funext σ
  rw [box_log_density]
  simp_rw [pin_bond (base:=base)]
  simp only [exponent,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib,id_eq]
  simp only [c,Fintype.sum_sum_type,Finset.univ_eq_attach]
  ring

private theorem third_constant {Ω : Type*} [Fintype Ω] (p A B : Ω → ℝ)
    (h : ∑ σ,p σ=1) :
    thirdCumulant p (fun _ => 1) A B=0 ∧ thirdCumulant p A (fun _ => 1) B=0 ∧
    thirdCumulant p A B (fun _ => 1)=0 := by
  simp [thirdCumulant_expanded,mean,h]
  constructor <;> ring

theorem squareBox_GHS (input : publishedFiniteGraphGHS) : FiniteIsingGHS := by
  intro V β Jx Jy h hβ hx hy hh x y z
  let p := isingWeight V β Jx Jy h
  have hp : ∑ σ, p σ=1 := isingWeight_normalized _ _ _ _ _
  by_cases hxi : x∈V
  · by_cases hyi : y∈V
    · by_cases hzi : z∈V
      · let base : V := ⟨x,hxi⟩
        rw [plus_field_model base]
        have hw (e : Bonds V) : 0 ≤ strength β Jx Jy e := by
          cases e with
          | inl _ => exact mul_nonneg hβ hx
          | inr _ => exact mul_nonneg hβ hy
        have hJ (e : Bonds V) : 0 ≤ bondScale (source e) (target e) (strength β Jx Jy e) := by
          unfold bondScale; split
          · exact hw e
          · exact le_rfl
        have hH (v : V ⊕ Bonds V) : 0 ≤
            Sum.elim (fun u : V => β*h u) (fun e : Bonds V =>
              fieldScale (source e) (target e) (strength β Jx Jy e)) v := by
          cases v with
          | inl v => exact mul_nonneg hβ (hh v)
          | inr e =>
            simp only [Sum.elim_inr,fieldScale]
            split
            · exact hw e
            · exact le_rfl
        simpa only [plusSpin, dite_eq_left hxi,dite_eq_left hyi,dite_eq_left hzi,sgn] using
          input V (Bonds V) (V ⊕ Bonds V) _ _ _ _ _ hJ hH ⟨x,hxi⟩ ⟨y,hyi⟩ ⟨z,hzi⟩
      · have hh' := (third_constant p (fun σ => plusSpin σ x) (fun σ => plusSpin σ y) hp).2.2
        simpa only [plusSpin,dite_eq_right hzi] using hh'.le
    · have hh' := (third_constant p (fun σ => plusSpin σ x) (fun σ => plusSpin σ z) hp).2.1
      simpa only [plusSpin,dite_eq_right hyi] using hh'.le
  · have hh' := (third_constant p (fun σ => plusSpin σ y) (fun σ => plusSpin σ z) hp).1
    simpa only [plusSpin,dite_eq_right hxi] using hh'.le

/-- Direct specialization of the finite theorem inside the finite bound
used at manuscript 1198–1204. Its field is an energy field, so the response
contains beta separately. -/
theorem finite_secant_of_graph_ghs (input : publishedFiniteGraphGHS)
    (V : Finset LatticeSite) {β Jx Jy : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ Jx) (hy : 0 ≤ Jy)
    (h : LatticeSite → ℝ) (hh : ∀ i,0 ≤ h i) (o : LatticeSite) {u : ℝ} (hu : 0<u) :
    isingExpectation V β Jx Jy (fun x => h x+u) (fun σ => plusSpin σ o) -
      isingExpectation V β Jx Jy h (fun σ => plusSpin σ o) ≤
      u*β*∑ x : V, isingCovariance V β Jx Jy h
        (fun σ => plusSpin σ o) (fun σ => plusSpin σ x) :=
  finite_ising_uniform_secant_bound (squareBox_GHS input) V hβ hx hy h hh o hu

end LinIsing.UISDC.Graph
