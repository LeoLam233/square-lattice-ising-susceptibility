import IsingCommon.UISDCIntrinsicFaceDensity

/-! Original Proposition, lines 506–576, with physical K, either transfer
axis, genuine components and all exceptional boundary strata. -/
noncomputable section
namespace LinIsing.UISDC.RegularFace
open Set Filter Metric Real Complex
open scoped Topology ComplexConjugate

def orient (swap : Bool) (K : Coupling) := if swap then K.swap else K

@[simp] theorem orient_twice (swap : Bool) (K : Coupling) : orient swap (orient swap K)=K := by
  cases swap <;> rfl

theorem orient_continuous (swap : Bool) : Continuous (orient swap) := by
  cases swap
  · exact continuous_id
  · exact continuous_swap

theorem orient_frontier (swap : Bool) (phase : Phase) (K : Coupling) :
    orient swap K∈frontier (phaseDomain phase) ↔ K∈frontier (phaseDomain phase) := by
  cases swap
  · rfl
  · exact swap_phase_frontier phase K

theorem structure_of_regular {K : Coupling} (h : regularPoint K) :
    S K≠0 ∧ T K≠0 ∧ (conj (S K)*T K).im≠0 ∧ p K^2≠1 := by
  rcases h with ⟨hx,hu,h₁|h₂⟩
  · obtain ⟨hs,ht,hr,hp,_⟩ := regular_first_face K hx hu h₁.1 h₁.2
    exact ⟨hs,ht,hr,hp⟩
  · obtain ⟨hs,ht,hr,hp,_⟩ := regular_first_face K.swap hu hx h₂.1 h₂.2
    have hz : (conj (S K)*T K).im = -(conj (T K)*S K).im := by simp only [mul_im,conj_re,conj_im];ring
    have h' : p K.swap=p K := mul_comm _ _
    exact ⟨ht,hs,(by rw [hz];exact neg_ne_zero.mpr hr),fun h => hp (h' ▸ h)⟩

/-- At a chosen orientation the sign and the free coefficient at K are the
same as in the holomorphic chart and in the nearby prime points. -/
theorem manuscript_regular_faces (phase : Phase) :
    (frontier (phaseDomain phase)⊆closure (frontier (phaseDomain phase) ∩ {J | regularPoint J})) ∧
    ∀ K∈frontier (phaseDomain phase),regularPoint K →
      S K≠0 ∧ T K≠0 ∧ (conj (S K)*T K).im≠0 ∧ p K^2≠1 ∧
      ∃ swap : Bool, let J := orient swap K
        ∃ e a : ℝ, |e|=1 ∧ |a|<1 ∧ represents J a e ∧
        (∀ a' b',represents J a' b' → a'=a ∧ b'=e) ∧
        (∃ g : OpenPartialHomeomorph Coupling Coupling,J∈g.source ∧
          (g : Coupling→Coupling)=edgeChart e ∧ AnalyticAt ℂ g J ∧ AnalyticAt ℂ g.symm (g J) ∧
          g J=((a:ℂ),Frontier.ratioB J) ∧ ∃ r>0,ball (g J) r⊆g.target ∧
          ∀ X∈ball (g J) r,
            (g.symm X∈spectrum ↔ e*(Frontier.ratioB J).im*X.1.im≤0) ∧
            (g.symm X∈phaseDomain phase ↔ 0<e*(Frontier.ratioB J).im*X.1.im) ∧
            (g.symm X∈frontier (phaseDomain phase) ↔ X.1.im=0 ∧ X.1.re∈Ioo (-1:ℝ) 1)) ∧
        ∀ U∈𝓝 K,∀ N : ℕ,∃ J'∈U,∃ q k : ℕ,N<q ∧ q.Prime ∧ Odd q ∧ 1≤k ∧ k≤(q-1)/2 ∧
          J'∈frontier (phaseDomain phase) ∧ regularPoint J' ∧
          Frontier.ratioB (orient swap J')=Frontier.ratioB J ∧
          represents (orient swap J') (Real.cos (2*π*(k:ℝ)/q)) e := by
  refine ⟨physical_regular_density phase,?_⟩
  intro K hK hreg
  obtain ⟨hS,hT,harea,hp⟩ := structure_of_regular hreg
  refine ⟨hS,hT,harea,hp,?_⟩
  obtain ⟨sw,hx,hu,h₁,h₂⟩ : ∃ s : Bool,(z (orient s K)).re≠0 ∧ (w (orient s K)).re≠0 ∧
      F₁ (orient s K)=0 ∧ F₂ (orient s K)≠0 := by
    rcases hreg with ⟨hx,hu,h₁|h₂⟩
    · exact ⟨false,hx,hu,h₁⟩
    · exact ⟨true,hu,hx,h₂⟩
  let J := orient sw K
  have hJ : J∈frontier (phaseDomain phase) := (orient_frontier _ _ _).mpr hK
  obtain ⟨e,he,⟨a,ha,hr⟩,hmesh⟩ := prime_points_first_face hJ hx hu h₁ h₂
  obtain ⟨hS',_,_,hp',_⟩ := regular_first_face J hx hu h₁ h₂
  have hB := noncollinear_on_first hx hu h₂ (abs_le.mp ha.le) he hr
  refine ⟨sw,e,a,he,ha,hr,fun _ _ h=>representation_unique hS' hB h hr,
    physical_edge_coordinates hJ hS' hp' he ha hB hr,?_⟩
  intro U hU N
  have hin : orient sw ⁻¹' U∈𝓝 J := (orient_continuous sw).continuousAt (by simpa only [J,orient_twice] using hU)
  obtain ⟨J',hU',q,k,hN,hq,ho,hk,hk',hF,hz,hw,he₁,he₂,hconst,hrep⟩ := hmesh _ hin N
  have hreg' : regularPoint (orient sw J') := by
    cases sw
    · exact ⟨hz,hw,Or.inl ⟨he₁,he₂⟩⟩
    · exact ⟨hw,hz,Or.inr ⟨he₁,he₂⟩⟩
  exact ⟨orient sw J',hU',q,k,hN,hq,ho,hk,hk',(orient_frontier _ _ _).mpr hF,hreg',
    by simpa only [orient_twice] using hconst,by simpa only [orient_twice] using hrep⟩
end LinIsing.UISDC.RegularFace
