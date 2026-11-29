import IsingCommon.UISDCPrimeFace

noncomputable section
namespace LinIsing.UISDC.RegularFace
open Set Filter Real Complex
open scoped Topology

theorem swap_phase (phase : Phase) (K : Coupling) : K.swap∈phaseDomain phase ↔ K∈phaseDomain phase := by
  cases phase <;> change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _) <;> tauto

theorem swap_phase_frontier (phase : Phase) (K : Coupling) :
    K.swap∈frontier (phaseDomain phase) ↔ K∈frontier (phaseDomain phase) := by
  let s := Homeomorph.prodComm ℂ ℂ
  have he : s ⁻¹' phaseDomain phase=phaseDomain phase := Set.ext (swap_phase phase)
  have hs := s.preimage_frontier (phaseDomain phase)
  rw [he] at hs
  exact Set.ext_iff.mp hs K

theorem prime_points_second_face {phase : Phase} {K : Coupling} (hK : K∈frontier (phaseDomain phase))
    (hx : (z K).re≠0) (hu : (w K).re≠0) (h₁ : F₁ K≠0) (h₂ : F₂ K=0) :
    ∃ e : ℝ,|e|=1 ∧ (∃ a : ℝ,|a|<1 ∧ represents K e a) ∧ ∀ U∈𝓝 K,∀ N : ℕ,∃ J∈U, ∃ q k : ℕ,
      N<q ∧ q.Prime ∧ Odd q ∧ 1≤k ∧ k≤(q-1)/2 ∧
      J∈frontier (phaseDomain phase) ∧ (z J).re≠0 ∧ (w J).re≠0 ∧ F₁ J≠0 ∧ F₂ J=0 ∧
      Frontier.ratioB J.swap=Frontier.ratioB K.swap ∧
      represents J e (Real.cos (2*π*(k:ℝ)/q)) := by
  obtain ⟨e,he,⟨a,ha,hbase⟩,h⟩ := prime_points_first_face ((swap_phase_frontier phase K).mpr hK) hu hx h₂ h₁
  refine ⟨e,he,⟨a,ha,(swapped_representation K e a).mpr hbase⟩,?_⟩
  intro U hU N
  have hin : Prod.swap ⁻¹' U∈𝓝 K.swap := continuous_swap.continuousAt (by simpa only [Prod.swap_swap] using hU)
  obtain ⟨J,hJ,q,k,hq,hp,ho,hk,hu',hJf,hJx,hJu,hJ₁,hJ₂,hB,hrep⟩ := h _ hin N
  exact ⟨J.swap,hJ,q,k,hq,hp,ho,hk,hu',(swap_phase_frontier phase J).mpr hJf,hJu,hJx,hJ₂,hJ₁,hB,
    (swapped_representation J _ _).mp hrep⟩
end LinIsing.UISDC.RegularFace
