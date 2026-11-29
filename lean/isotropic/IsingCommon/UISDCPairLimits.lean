import IsingCommon.UISDCManuscriptPair

/-! Recover manuscript limits directly from convergence of the actual
transfer roots and complete pairs, with bounds imposed at the limiting
configuration itself. The constants remain independent of the rank. -/
noncomputable section
namespace LinIsing.UISDC.Cluster
open Set Filter
open scoped BigOperators Topology

/-- Ordinary or limiting arrays, using the actual quadratic-curve pair
formula on the approximating configurations and the paper's bounds at
the point of interest. -/
def isPairLimit {n : ℕ} (M δ : ℝ) (P : Pairs n) : Prop :=
  ∃ u : Fin n → ℂ, (∀ i, ‖u i‖≤M) ∧ (∀ i j,δ≤‖1-u i*u j‖) ∧ (∀ i j,i≠j→‖P i j‖≤M) ∧
    (u,P)∈closure {q : (Fin n→ℂ) × Pairs n | ∃ z : Fin n→ℂ, (∀ i j,1-z i*z j≠0) ∧
      (∀ i j,i≠j→q.2 i j=rootKernel (z i) (z j)*rootKernel (q.1 i) (q.1 j))}

/-- The defining closure represents limits of ordinary root/angle arrays;
no uniform bound on an approximating sequence is an assumption. -/
theorem pair_limit_allowed {n : ℕ} {M δ : ℝ} (hδ : 0<δ) {P : Pairs n} (hP : isPairLimit M δ P) :
    P∈allowedArray n (M+1) (δ/2) := by
  obtain ⟨u,hu,hd,hb,hc⟩ := hP
  let X := (Fin n→ℂ) × Pairs n
  let O : Set X := {q | ∃ z : Fin n→ℂ, (∀ i j,1-z i*z j≠0) ∧
    ∀ i j,i≠j→q.2 i j=rootKernel (z i) (z j)*rootKernel (q.1 i) (q.1 j)}
  let L := 𝓝[O] (u,P)
  have : L.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hc
  have hmem : ∀ᶠ x in L,x∈O := self_mem_nhdsWithin
  have hu' : ∀ᶠ x in L,∀ i,‖x.1 i‖<M+1 := by
    apply eventually_all.mpr
    intro i
    have ht : Continuous (fun x : X => ‖x.1 i‖) := by dsimp [X];fun_prop
    exact (ht.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by
      change ‖u i‖<M+1;linarith [hu i])
  have hd' : ∀ᶠ x in L,∀ i j,δ/2<‖1-x.1 i*x.1 j‖ := by
    apply eventually_all.mpr;intro i
    apply eventually_all.mpr;intro j
    have ht : Continuous (fun x : X => ‖1-x.1 i*x.1 j‖) := by dsimp [X];fun_prop
    exact (ht.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt (by
      change δ/2<‖1-u i*u j‖;linarith [hd i j])
  have hp' : ∀ᶠ x in L,∀ i j,i≠j→‖x.2 i j‖<M+1 := by
    apply eventually_all.mpr;intro i
    apply eventually_all.mpr;intro j
    by_cases h : i=j
    · exact Eventually.of_forall (fun _ h' => False.elim (h' h))
    have ht : Continuous (fun x : X => ‖x.2 i j‖) := by dsimp [X];fun_prop
    have hlt := (ht.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=O) (a:=(u,P)))).eventually_lt_const
      (show ‖P i j‖<M+1 by linarith [hb i j h])
    exact hlt.mono (fun _ hx _ => hx)
  have hbound : ∀ᶠ x : X in L,x.2∈ordinaryArray n (M+1) (δ/2) := by
    filter_upwards [hmem,hu',hd',hp'] with x hx hU hD hB
    obtain ⟨z,hz,hval⟩ := hx
    exact ⟨z,x.1,fun i => (hU i).le,fun i j => (hD i j).le,hz,fun i j hij => (hB i j hij).le,hval⟩
  have ht : Tendsto (fun x : X => x.2) L (𝓝 P) :=
    (continuous_snd.continuousAt (x:=(u,P))).tendsto.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht hbound

/-- The original two estimates for bounds on the physical limiting
values and for each fixed positive or empty divided block. -/
theorem physical_pair_estimate {M δ : ℝ} (hM : 0≤M) (hδ : 0<δ) :
    ∃ A>0,∃ κ>0,
      (∀ n : ℕ,∀ P : Pairs n,isPairLimit M δ P→‖ManuscriptCauchy.unordered P‖≤A^n*Real.exp (-κ*(n:ℝ)^2)) ∧
      (∀ l : ℕ,∀ U : ℝ,∃ C>0,∀ k : ℕ,∀ P : Pairs (l+k),isPairLimit M δ P→∀ Q : Pairs l,
        (∀ i j,i<j→‖Q i j‖≤U) →
        ‖fixedDividedBlock l k P Q‖≤C^(l+k)*Real.exp (-κ*((l+k:ℕ):ℝ)^2)) := by
  obtain ⟨A,hA,κ,hκ,h,h'⟩ := manuscript_pair_estimate (show 0≤M+1 by linarith) (half_pos hδ)
  refine ⟨A,hA,κ,hκ,fun n P hP => h n P (pair_limit_allowed hδ hP),?_⟩
  intro l U
  obtain ⟨C,hC,hb⟩ := h' l U
  exact ⟨C,hC,fun k P hP => hb k P (pair_limit_allowed hδ hP)⟩

/-- The ordinary points embed in the allowed limiting interpretation by
the constant net, including all ranks. -/
theorem ordinary_is_pair_limit {n : ℕ} {M δ : ℝ} {P : Pairs n} (h : P∈ordinaryArray n M δ) :
    isPairLimit M δ P := by
  obtain ⟨z,u,hu,hd,hz,hb,he⟩ := h
  exact ⟨u,hu,hd,hb,subset_closure ⟨z,hz,he⟩⟩

end LinIsing.UISDC.Cluster
