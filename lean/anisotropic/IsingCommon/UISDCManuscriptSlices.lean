import IsingCommon.UISDCLineFrontierChart
import IsingCommon.UISDCLineExceptional

/-! Regular edges and arbitrary prime phases on each original fixed line. -/
noncomputable section
namespace LinIsing.UISDC.Lines
open Set Filter Metric RegularFace Targets
open scoped Topology

def selectedLinePoints (phase : Phase) (r : ℝ) (N : ℕ) : Set ℂ := {u |
  u∈regularLinePoints phase r ∧ ∃ sw : Bool, ∃ e : ℝ, ∃ q k : ℕ, |e|=1 ∧
  N<q ∧ q.Prime ∧ Odd q ∧ 1≤k ∧ k≤(q-1)/2 ∧
  represents (orientedLine r sw u) (Real.cos (2*Real.pi*(k:ℝ)/q)) e}

theorem regular_line_prime_chart {r : ℝ} (hr : 0<r) {phase : Phase} {t : ℂ}
    (ht : t∈regularLinePoints phase r) :
    ∃ sw : Bool,∃ e a : ℝ, |e|=1 ∧ |a|<1 ∧ represents (orientedLine r sw t) a e ∧
      physicalLineEdge r sw e t=(a:ℂ) ∧
      (HasStrictDerivAt (physicalLineEdge r sw e) (deriv (physicalLineEdge r sw e) t) t) ∧
      secondScale r sw*Real.sqrt (1-a^2)≤‖deriv (physicalLineEdge r sw e) t‖ ∧
      deriv (physicalLineEdge r sw e) t≠0 ∧
      ∀ U∈𝓝 t,∀ N : ℕ,∃ u∈U,u∈regularLinePoints phase r ∧
      ∃ q k : ℕ,N<q ∧ q.Prime ∧ Odd q ∧ 1≤k ∧ k≤(q-1)/2 ∧
      represents (orientedLine r sw u) (Real.cos (2*Real.pi*(k:ℝ)/q)) e := by
  let K := slice r t
  have hsl : Continuous (slice r) := continuous_iff_continuousAt.mpr fun x=>(slice_analytic r x).continuousAt
  have hK : K∈frontier (phaseDomain phase) :=
    hsl.frontier_preimage_subset _ ((Profiles.exact_pullbacks hr phase).symm ▸ ht.1)
  obtain ⟨sw,hx,hw,h₁,h₂⟩ : ∃ sw : Bool,
      (z (orient sw K)).re≠0 ∧ (w (orient sw K)).re≠0 ∧ F₁ (orient sw K)=0 ∧ F₂ (orient sw K)≠0 := by
    rcases ht.2 with ⟨hx,hw,h|h⟩
    · exact ⟨false,hx,hw,h⟩
    · exact ⟨true,hw,hx,h⟩
  let J := orientedLine r sw
  have hJ : J t∈frontier (phaseDomain phase) := (orient_frontier sw phase K).mpr hK
  obtain ⟨hS,_,_,hp,e,he,a,ha,hrep,_⟩ := regular_first_face (J t) hx hw h₁ h₂
  have hB := noncollinear_on_first hx hw h₂ (abs_le.mp ha.le) he hrep
  obtain ⟨hval,hder,hbound,hnonzero⟩ := physical_line_strict hr sw hS he ha hrep
  refine ⟨sw,e,a,he,ha,hrep,hval,hder,hbound,hnonzero,?_⟩
  have cJ := oriented_line_continuous r sw
  have cz : Continuous (fun X : Coupling=>(z X).re) := by unfold z;fun_prop
  have cw : Continuous (fun X : Coupling=>(w X).re) := by unfold w;fun_prop
  have cF : Continuous F₂ := by unfold F₂ z w;fun_prop
  have Hx : ∀ᶠ u in 𝓝 t,(z (J u)).re≠0 := (cz.comp cJ).continuousAt.eventually_ne hx
  have Hw : ∀ᶠ u in 𝓝 t,(w (J u)).re≠0 := (cw.comp cJ).continuousAt.eventually_ne hw
  have Hf : ∀ᶠ u in 𝓝 t,F₂ (J u)≠0 := (cF.comp cJ).continuousAt.eventually_ne h₂
  intro U hU N
  obtain ⟨u,hu,hfront,q,k,hN,hq,ho,hk,hk',hval'⟩ :=
    prescribed_prime_boundary hr sw hJ hS hp he ha hB hrep _ (inter_mem hU (Hx.and (Hw.and Hf))) N
  let b := Real.cos (2*Real.pi*(k:ℝ)/q)
  have hs' : S (J u)≠0 := nonzero_amplitude hu.2.1
  have hr' : represents (J u) b e := (chart_represents e b e hs').mpr (by
    simp only [sub_self,Complex.ofReal_zero,mul_zero,add_zero]
    change physicalLineEdge r sw e u=(b:ℂ)
    exact hval')
  have h₁' := (first_factor_incidence (J u)).mpr ⟨e,he,b,abs_le.mp (Real.abs_cos_le_one _),hr'⟩
  have hreg : regularPoint (slice r u) := by
    cases sw
    · exact ⟨hu.2.1,hu.2.2.1,Or.inl ⟨h₁',hu.2.2.2⟩⟩
    · exact ⟨hu.2.2.1,hu.2.1,Or.inr ⟨h₁',hu.2.2.2⟩⟩
  exact ⟨u,hu.1,⟨hfront,hreg⟩,q,k,hN,hq,ho,hk,hk',hr'⟩

/-- Original Lemma 718–755. The physical points selected by the prime
phases are on the specified temperature line, both in every regular
boundary arc and densely in the entire phase boundary. -/
theorem manuscript_prescribed_edges {r : ℝ} (hr : 0<r) (hd : r≠1) (phase : Phase) :
    (∀ t : ℂ, ∃ V∈𝓝 t,(V∩(frontier (sliceRegion phase r) ∩ {u | ¬regularPoint (slice r u)})).Finite) ∧
    (∀ t∈regularLinePoints phase r, ∃ sw : Bool,∃ e a : ℝ, |e|=1 ∧ |a|<1 ∧
      represents (orientedLine r sw t) a e ∧
      (HasStrictDerivAt (physicalLineEdge r sw e) (deriv (physicalLineEdge r sw e) t) t) ∧
      secondScale r sw*Real.sqrt (1-a^2)≤‖deriv (physicalLineEdge r sw e) t‖ ∧
      deriv (physicalLineEdge r sw e) t≠0 ∧
      ∀ U∈𝓝 t,∀ N : ℕ,∃ u∈U,u∈regularLinePoints phase r ∧
        ∃ q k : ℕ,N<q ∧ q.Prime ∧ Odd q ∧ 1≤k ∧ k≤(q-1)/2 ∧
        represents (orientedLine r sw u) (Real.cos (2*Real.pi*(k:ℝ)/q)) e) ∧
    ∀ N : ℕ,frontier (sliceRegion phase r)⊆closure (selectedLinePoints phase r N) := by
  refine ⟨exceptional_locally_finite hr hd phase,?_,?_⟩
  · intro t ht
    obtain ⟨sw,e,a,he,ha,hrep,_,hder,hbound,hne,H⟩ := regular_line_prime_chart hr ht
    exact ⟨sw,e,a,he,ha,hrep,hder,hbound,hne,H⟩
  · intro N
    apply (regular_line_dense hr hd phase).trans
    apply closure_minimal _ isClosed_closure
    intro t ht
    rw [Metric.mem_closure_iff]
    obtain ⟨sw,e,_,he,_,_,_,_,_,_,H⟩ := regular_line_prime_chart hr ht
    intro ε hε
    obtain ⟨u,hu,hr',q,k,hN,hq,ho,hk,hk',hrep⟩ := H _ (ball_mem_nhds t hε) N
    refine ⟨u,⟨hr',sw,e,q,k,he,hN,hq,ho,hk,hk',hrep⟩,?_⟩
    simpa only [mem_ball,dist_comm] using hu

end LinIsing.UISDC.Lines
