import IsingCommon.UISDCGraphGHS

/-! CGN theorem 1.5, used at UISDC 1194–1204. Match an ordinary
finite undirected graph with one nonnegative interaction for each
distinct unordered pair and a single field at each vertex. Zero
strength means the edge is absent. Loops only add a constant to the
Hamiltonian and all parallel edge weights add. -/
namespace LinIsing.UISDC.Graph
noncomputable section
open Set BoundaryJets.Physical
open scoped BigOperators
set_option maxHeartbeats 850000

abbrev UnorderedEdge (V : Type) [Fintype V] := {p : Finset V // p.card=2}

def simpleExponent {V : Type} [Fintype V] (J : UnorderedEdge V→ℝ) (h : V→ℝ) (σ : V→Bool) :=
  (∑ p,J p*∏ x∈p.val,sgn σ x)+∑ x,h x*sgn σ x

def publishedSimpleGraphGHS : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V],∀ (J : UnorderedEdge V→ℝ) (h : V→ℝ),
    (∀ p,0≤J p) → (∀ x,0≤h x) → ∀ x y z : V,
      thirdCumulant (weights (simpleExponent J h)) (fun σ => sgn σ x) (fun σ => sgn σ y) (fun σ => sgn σ z)≤0

theorem collect_graph_interactions {V E H : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype H]
    (a b : E→V) (J : E→ℝ) (i : H→V) (h : H→ℝ) :
    let K:=fun p : UnorderedEdge V => ∑ e,if ({a e,b e}:Finset V)=p.val then J e else 0
    let g:=fun v : V => ∑ u,if i u=v then h u else 0
    let c:=∑ e,if a e=b e then J e else 0
    ∀ σ : V→Bool,exponent a b J i h σ=simpleExponent K g σ+c := by
  classical
  intro K g c σ
  have hp (e : E) : (∑ p : UnorderedEdge V,(if ({a e,b e}:Finset V)=p.val then J e else 0)*(∏ x∈p.val,sgn σ x))+
      (if a e=b e then J e else 0)=J e*sgn σ (a e)*sgn σ (b e):=by
    by_cases he : a e=b e
    · have hnone (p : UnorderedEdge V) : ({a e,b e}:Finset V)≠p.val:=by
        intro heq
        have h2:=p.prop
        rw [←heq,he] at h2
        simp at h2
      rw [Finset.sum_eq_zero (fun p _ => by rw [ite_eq_right (hnone p),zero_mul])]
      rw [ite_eq_left he,zero_add,he]
      cases hv:σ (b e) <;> simp [sgn,hv]
    · let p₀ : UnorderedEdge V:=⟨{a e,b e},Finset.card_pair he⟩
      have hpair (p : UnorderedEdge V) : ({a e,b e}:Finset V)=p.val ↔ p₀=p:=by change p₀.val=p.val ↔ p₀=p;exact Subtype.ext_iff.symm
      simp only [ite_eq_right he,add_zero,hpair,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,p₀,
        Finset.prod_insert (by simpa using he : a e∉({b e}:Finset V)),Finset.prod_singleton]
      ring
  unfold simpleExponent exponent
  rw [repeated_fields i h σ]
  change (∑ e,J e*sgn σ (a e)*sgn σ (b e))+(∑ x,g x*sgn σ x)=
    (∑ p : UnorderedEdge V,(∑ e,if ({a e,b e}:Finset V)=p.val then J e else 0)*(∏ x∈p.val,sgn σ x))+
    (∑ x,g x*sgn σ x)+(∑ e,if a e=b e then J e else 0)
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ (α:=UnorderedEdge V)) (t:=Finset.univ (α:=E))]
  have hh:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun e _ => hp e)
  rw [Finset.sum_add_distrib] at hh
  linarith only [hh]

theorem simpleGraph_iff_labelled : publishedSimpleGraphGHS ↔ publishedFiniteGraphGHS := by
  constructor
  · intro H V E F _ _ _ _ a b J i h hJ hh x y z
    classical
    let K:=fun p : UnorderedEdge V => ∑ e,if ({a e,b e}:Finset V)=p.val then J e else 0
    let g:=fun v : V => ∑ u,if i u=v then h u else 0
    let c:=∑ e,if a e=b e then J e else 0
    have he : exponent a b J i h=(fun σ => simpleExponent K g σ+c):=funext (collect_graph_interactions a b J i h)
    rw [he,weights_add_constant]
    exact H V K g (fun _ => Finset.sum_nonneg (fun u _ => by split <;> first | exact hJ u | exact le_rfl))
      (fun _ => Finset.sum_nonneg (fun u _ => by split <;> first | exact hh u | exact le_rfl)) x y z
  · intro H V _ _ K h hK hh x y z
    classical
    choose a b hn he using fun p : UnorderedEdge V => Finset.card_eq_two.mp p.prop
    have hw : simpleExponent K h=exponent a b K id h:=by
      funext σ
      unfold simpleExponent exponent
      apply congrArg (·+∑ u,h u*sgn σ u)
      apply Finset.sum_congr rfl
      intro p _
      rw [he p,Finset.prod_insert (by simpa using hn p : a p∉({b p}:Finset V)),Finset.prod_singleton,mul_assoc]
    rw [hw]
    exact H V (UnorderedEdge V) V a b K id h hK hh x y z

end
end LinIsing.UISDC.Graph
