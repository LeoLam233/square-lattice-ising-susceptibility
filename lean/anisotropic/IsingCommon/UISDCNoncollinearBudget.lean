import IsingCommon.UISDCNoncollinearFullTrace

/-! The same physical closed-strip witnesses supply both the differentiated
tail and its endpoint modulus. The lower-order terms retain their actual
analytic germs on the complement of the finite resonance list. -/
namespace LinIsing.UISDC.Collar
noncomputable section
open Set Complex IsingManuscript.UISDC
open scoped Topology BigOperators

/-- Uniform derivatives and moduli on a one-sided strip. The first particle number
is m + 2, including the even tail starting at two and the odd tail starting at three. -/
def allCutoffBudget
    (admissible : {d : Nat} → Family d → Prop)
    (band halfBand : ℝ → ℝ → ℝ → Set ℂ)
    (extendsAt : (ℂ → ℂ) → ℝ → Prop) : Prop :=
  ∀ (d : Nat) (F : Family d), admissible F →
  ∀ K : Set (Fin d → ℂ), IsCompact K → K ⊆ parameterSet F →
  ∀ (m J : Nat), 2*J < (m+2)^2-3 →
  ∃ y > (0:ℝ), ∃ κ > (0:ℝ), ∃ B > (0:ℝ),
  ∃ D S : List (Fin d) → Nat → Nat → ℂ × (Fin d → ℂ) → ℂ,
    (∀ I, ∃ C > (0:ℝ), ∀ N ≥ m+2, N%2=m%2 → ∀ j ≤ J,
      ContinuousOn (D I N j) (band F.a F.b y ×ˢ K) ∧
      EqOn (D I N j) (fun z => mixedDerivative I j (coeff F N) z.1 z.2)
        (halfBand F.a F.b y ×ˢ K) ∧
      ∀ z ∈ band F.a F.b y ×ˢ K, ‖D I N j z‖ ≤
        C*(N:ℝ)^J/(N.factorial : ℝ)*Real.exp (-κ*(N:ℝ)^2+B*N*Real.log (N+1))) ∧
    (∀ I j, j ≤ J →
      ContinuousOn (S I (m+2) j) (band F.a F.b y ×ˢ K) ∧
      EqOn (S I (m+2) j) (fun z => mixedDerivative I j (mixedTail F (m+2)) z.1 z.2)
        (halfBand F.a F.b y ×ˢ K) ∧
      uniformSeries (fun N z => if keep (physicalParity m) (m+2) N then D I N j z else 0)
        (S I (m+2) j) (band F.a F.b y ×ˢ K)) ∧
    (∀ N, 0 < N → N ≤ m → N%2=m%2 → ∀ η ∈ K, ∀ b ∈ Icc F.a F.b,
      (F.negativeEndpoint = true ∧ Odd N ∨ ¬exceptional b N) →
        extendsAt (fun z => coeff F N z η) b) ∧
    (∀ η ∈ K, ∀ j ≤ J, ∃ T : ℂ → ℂ,
      ContinuousOn T (band F.a F.b y ∩ {z | headAllowed m z.re}) ∧
      EqOn T (iteratedDeriv j (fun z => mixedTail F (if m%2=1 then 1 else 2) z η))
        (halfBand F.a F.b y ∩ {z | headAllowed m z.re})) ∧
    (J = highestTailDerivative (m+2) → ∀ a' b' y' : ℝ, F.a < a' → a' ≤ b' →
      b' < F.b → 0 < y' → y' < y →
      modulusOn (fun z η => S [] (m+2) J (z,η)) (band a' b' y') K (edgeModulus (m+2)) ∧
      ∀ j < J, modulusOn (fun z η => S [] (m+2) j (z,η)) (band a' b' y') K id) ∧
    (F.negativeEndpoint = true → ∀ r : Nat, ∀ η ∈ K, ∃ T : ℂ → ℂ,
      ContinuousOn T (band F.a F.b y) ∧
      EqOn T (iteratedDeriv r (fun z => mixedTail F 1 z η)) (halfBand F.a F.b y))


end
end LinIsing.UISDC.Collar

noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Filter Metric BoundaryJets.Tails IsingManuscript.UISDC
open scoped Topology

theorem physical_modulus_restrict {α : Type*} {f : ℂ→α→ℂ} {K : Set α}
    {X Y : Set ℂ} (hs : X⊆Y) {w : ℝ→ℝ} (h : Collar.modulusOn f Y K w) :
    Collar.modulusOn f X K w := by
  obtain ⟨C,hC,δ,hδ,H⟩:=h
  exact ⟨C,hC,δ,hδ,fun η hη z hz z' hz' hn hd=>H η hη z (hs hz) z' (hs hz') hn hd⟩

theorem noncollinear_budget_all_cutoffs :
    Collar.allCutoffBudget Collar.Admissible Collar.strip Collar.inside Collar.upperLocalHolomorphic := by
  intro d F hF K hK hKP m J hj
  obtain ⟨v,hv,κ,hκ,terms,tail⟩:=physical_tail_series F hF hK hKP hj
  obtain ⟨w,hw,full⟩:=physical_full_head_trace F hF hK hKP hj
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

theorem manuscript_noncollinear_budget : Collar.noncollinearBudgetTarget := by
  intro d F hF K hK hKP m J _ hj
  exact noncollinear_budget_all_cutoffs d F hF K hK hKP m J hj

end LinIsing.UISDC.Noncollinear
