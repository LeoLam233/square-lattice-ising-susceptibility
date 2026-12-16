import IsingCommon.StateEdges

/-! The single-bond comparison propagates equality to every product of nearest-neighbour bonds. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Plus
variable {q : Phase} {x y : ℝ}

theorem squeeze_cut {J a b e : ℝ} {u v w U V W : ℕ→ℝ}
    (hj : 0<J) (he : e≤1)
    (hu : Tendsto u atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 e))
    (hU : Tendsto U atTop (𝓝 a)) (hV : Tendsto V atTop (𝓝 b)) (hW : Tendsto W atTop (𝓝 e))
    (hv : ∀ n,v n≤V n)
    (hc : ∀ᶠ n in atTop,cutIneq J (u n) (v n) (w n) (U n) (V n) (W n)) :
    Tendsto v atTop (𝓝 b) := by
  have hd : 0<alpha J - beta J*e :=
    sub_pos.mpr ((mul_le_of_le_one_right (beta_pos hj).le he).trans_lt (alpha_gt J))
  have t := (hW.const_mul (beta J)).const_sub (alpha J)
  have k := (((hU.const_mul (alpha J)).sub (hV.const_mul (beta J))).mul
    ((hw.const_mul (beta J)).const_sub (alpha J))).div t hd.ne'
  have g := ((hu.const_mul (alpha J)).sub k).div_const (beta J)
  rw [mul_div_cancel_right₀ _ hd.ne',sub_sub_cancel,mul_div_cancel_left₀ _ (beta_pos hj).ne'] at g
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' g hV _ (Eventually.of_forall hv)
  filter_upwards [t.eventually (lt_mem_nhds hd),hc] with n hn hc'
  change (_-_/_) / beta J ≤ _
  rw [div_le_iff₀ (beta_pos hj),sub_le_comm,le_div_iff₀ hn,mul_comm (v n)]
  exact hc'

def restrictF (D : Finset Λ) (F : FunctionOnSpins) : Obs D :=
  fun σ=>F (splice D (fun _=>true) σ)

def exposed (x y : ℝ) (F : FunctionOnSpins) (n : ℕ) :=
  avg (energy (squareBox n) top x y) (restrictF (squareBox n) F)

def Scheme.read (s : Scheme x y) (F : FunctionOnSpins) (n : ℕ) :=
  s.law (squareBox n) (restrictF (squareBox n) F)

theorem exposed_eq (x y : ℝ) (F : FunctionOnSpins) (n : ℕ) :
    exposed x y F n = extMean x y (squareBox n) F := by
  rw [exposed,top,avg_some]
  rfl

inductive Generated : FunctionOnSpins → Prop
  | unit : Generated (fun _=>1)
  | edge {F : FunctionOnSpins} (g : Generated F) (i : Λ) {d : Λ} (hd : direction d) :
      Generated (fun σ=>F σ*(spin σ i*spin σ (i+d)))

theorem Generated.cyl {F : FunctionOnSpins} (g : Generated F) : Cylinder F := by
  induction g with
  | unit => exact ⟨∅,fun _=>1,fun _=>rfl⟩
  | @edge F _ i d _ ih =>
    obtain ⟨S,u,hu⟩:=ih
    apply cylinder_of_support (S∪{i,i+d})
    intro σ ξ he
    have h : localSpins S σ=localSpins S ξ := funext (fun z=>he z.val (Finset.mem_union_left _ z.property))
    rw [hu σ,hu ξ,h]
    simp only [spin,he i (by simp),he (i+d) (by simp)]

theorem restrict_edge (F : FunctionOnSpins) (i d : Λ) (D : Finset Λ) :
    restrictF D (fun σ=>F σ*(spin σ i*spin σ (i+d)))=restrictF D F * bondAt D i d := by
  funext σ
  simp only [restrictF,Pi.mul_apply,bondAt,link,site_top,plus_splice]

theorem Generated.pos {F : FunctionOnSpins} (g : Generated F) (D : Finset Λ) :
    Positive (restrictF D F) := by
  induction g with
  | unit => exact Positive.const zero_le_one
  | edge _ i hd ih =>
    rw [restrict_edge]
    exact ih.mul (bond_pos _ _ _)

theorem Generated.limit {F : FunctionOnSpins} (g : Generated F) (s : Scheme x y)
    (h : realPhase q x y) {μ : Measure Configuration} (hp : homogeneousGibbs x y μ)
    (hμ : Realizes x y μ) :
    Tendsto (s.read F) atTop (𝓝 (∫ σ,F σ ∂μ)) := by
  have positive : ∀ A,Generated A → ∀ n, s.read A n ≤ exposed x y A n :=
    fun _ ha _=>s.le_plus h.1.le h.2.1.le (ha.pos _)
  have rhs (A) (hA : Generated A) : Tendsto (exposed x y A) atTop (𝓝 (∫ σ,A σ ∂μ)) := by
    simp_rw [show exposed x y A = fun n=>extMean x y (squareBox n) A from funext (exposed_eq x y A)]
    exact hμ A hA.cyl
  let _:=hp.1
  induction g with
  | unit =>
    rw [integral_const,probReal_univ,one_smul]
    exact tendsto_const_nhds.congr' (Eventually.of_forall (fun n=>(s.law_const _ 1).symm))
  | @edge F g i d hd ih =>
    have ht : Tendsto (fun n=>avg (energy (squareBox n) top x y) (bondAt (squareBox n) i d))
        atTop (𝓝 (Plus.pair x y d)) := by
      simp_rw [bond_top]
      simpa only [add_sub_cancel_left] using atPlus_tendsto h.1.le h.2.1.le i (i+d)
    have hJ : 0<Edges.strength x y d := by
      unfold Edges.strength;split <;> first | exact h.1 | exact h.2.1
    refine squeeze_cut hJ (pair_le_one h d) ih (s.edge_limit h i hd) (rhs F g)
      (rhs _ (g.edge i hd)) ht (positive _ (g.edge i hd)) ?_
    filter_upwards [finite_in_box {i,i+d}] with n hn
    unfold Scheme.read exposed
    rw [restrict_edge]
    exact s.law_hole h.1.le h.2.1.le hd (hn (by simp)) (hn (by simp)) (g.pos _)

end
end LinIsing.UISDC.RealSpin.Equality

