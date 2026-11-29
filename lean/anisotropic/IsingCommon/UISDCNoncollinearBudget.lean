import IsingCommon.UISDCNoncollinearFullTrace

/-! The same physical closed-strip witnesses supply both the differentiated
tail and its endpoint modulus. The lower-order terms retain their actual
analytic germs on the complement of the finite resonance list. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Filter Metric BoundaryJets.Tails IsingManuscript.UISDC
open scoped Topology

theorem physical_modulus_restrict {α : Type*} {f : ℂ→α→ℂ} {K : Set α}
    {X Y : Set ℂ} (hs : X⊆Y) {w : ℝ→ℝ} (h : Collar.modulusOn f Y K w) :
    Collar.modulusOn f X K w := by
  obtain ⟨C,hC,δ,hδ,H⟩:=h
  exact ⟨C,hC,δ,hδ,fun η hη z hz z' hz' hn hd=>H η hη z (hs hz) z' (hs hz') hn hd⟩

theorem manuscript_noncollinear_budget : Collar.noncollinearBudgetTarget := by
  intro d F hF K hK hKP m J hm hj
  obtain ⟨v,hv,κ,hκ,terms,tail⟩:=physical_tail_series F hF hK hKP hm hj
  obtain ⟨w,hw,full⟩:=physical_full_head_trace F hF hK hKP hm hj
  obtain ⟨u,hu,moduli⟩:=physical_shorter_moduli F hF hK hKP
  have oddTrace : ∃ s>0,F.negativeEndpoint=true → ∀ r : ℕ,∀ η∈K,∃ T : ℂ→ℂ,
      ContinuousOn T (Collar.strip F.a F.b s) ∧
      EqOn T (iteratedDeriv r (fun z=>Collar.mixedTail F 1 z η)) (Collar.inside F.a F.b s) := by
    by_cases hn : F.negativeEndpoint=true
    · obtain ⟨s,hs,H⟩:=complete_negative_odd_trace F hF hn
      refine ⟨s,hs,fun _ r η hη=>?_⟩
      exact ⟨_,H η (subset_closure (hKP hη)) r⟩
    · exact ⟨1,zero_lt_one,fun h=>False.elim (hn h)⟩
  obtain ⟨s,hs,odd⟩:=oddTrace
  let y:=min (min v w) (min u s)
  have hy : 0<y:=lt_min (lt_min hv hw) (lt_min hu hs)
  have yv : y≤v:=(min_le_left _ _).trans (min_le_left _ _)
  have yw : y≤w:=(min_le_left _ _).trans (min_le_right _ _)
  have yu : y≤u:=(min_le_right _ _).trans (min_le_left _ _)
  have ys : y≤s:=(min_le_right _ _).trans (min_le_right _ _)
  have sv : Collar.strip F.a F.b y×ˢK⊆Collar.strip F.a F.b v×ˢK :=
    fun _ h=>⟨restrict_strip le_rfl le_rfl yv h.1,h.2⟩
  have iv : Collar.inside F.a F.b y×ˢK⊆Collar.inside F.a F.b v×ˢK :=
    fun _ h=>⟨⟨restrict_strip le_rfl le_rfl yv h.1.1,h.1.2⟩,h.2⟩
  refine ⟨y,hy,κ,hκ,1,zero_lt_one,(fun I N j=>particleTrace F N I j),
    (fun I n j=>retainedTrace F n I j),?_,?_,?_,?_,?_,?_⟩
  · intro I
    obtain ⟨C,hC,H⟩:=terms I
    refine ⟨C,hC,?_⟩
    intro N hN _ j hj'
    obtain ⟨hc,he,hb⟩:=H N hN j hj'
    exact ⟨hc.mono sv,he.mono iv,fun p hp=>hb p (sv hp)⟩
  · intro I j hj'
    obtain ⟨hc,he,hh,hu'⟩:=tail I j hj'
    exact ⟨hc.mono sv,he.mono iv,fun p hp=>hh p (sv hp),hu'.mono sv⟩
  · intro N hN _ _ η hη b hb hgood
    exact admissible_head_germ hF hb (hKP hη) hN hgood
  · intro η hη j hj'
    obtain ⟨T,hc,he⟩:=full η hη j hj'
    exact ⟨T,hc.mono (fun _ h=>⟨restrict_strip le_rfl le_rfl yw h.1,h.2⟩),
      fun z h=>he (x:=z) ⟨⟨restrict_strip le_rfl le_rfl yw h.1.1,h.1.2⟩,h.2⟩⟩
  · intro hj' a' b' y' ha _ hb _ hy'
    subst J
    have sub : Collar.strip a' b' y'⊆Collar.strip F.a F.b u :=
      restrict_strip ha.le hb.le (hy'.le.trans yu)
    have M:=moduli (m+1) (by omega)
    exact ⟨physical_modulus_restrict sub M.1,fun j hlt=>physical_modulus_restrict sub (M.2 j hlt)⟩
  · intro hn r η hη
    obtain ⟨T,hc,he⟩:=odd hn r η hη
    exact ⟨T,hc.mono (restrict_strip le_rfl le_rfl ys),
      fun z h=>he (x:=z) ⟨restrict_strip le_rfl le_rfl ys h.1,h.2⟩⟩

end LinIsing.UISDC.Noncollinear
