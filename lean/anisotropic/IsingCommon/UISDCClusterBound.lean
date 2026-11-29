import IsingCommon.UISDCClusterSupport
import IsingCommon.ManuscriptCauchyKernel
import IsingCommon.ManuscriptHadamard

/-! Original Gaussian decay of the root determinant, for every N. Both the
Cauchy numerator and the rowwise bound have their manuscript proof roots;
there is no even-rank extension or Pfaffian identity. -/
noncomputable section
namespace LinIsing.UISDC.Cluster
open Set Metric
open scoped BigOperators Topology

private def lowerProduct {n : ℕ} (f : Fin n → Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, ∏ i : Fin j.val, f ⟨i.val,i.isLt.trans j.isLt⟩ j

private theorem lower_step {n : ℕ} (f : Fin (n+1) → Fin (n+1) → ℝ) :
    lowerProduct f=lowerProduct (fun i j : Fin n => f i.castSucc j.castSucc)*
      ∏ i : Fin n, f i.castSucc (Fin.last n) := by
  unfold lowerProduct
  rw [Fin.prod_univ_castSucc]
  rfl

private theorem ordered_twice {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hs : ∀ i j,f i j=f j i) (hd : ∀ i, f i i=1) :
    (∏ i, ∏ j, f i j)=(lowerProduct f)^2 := by
  induction n with
  | zero => simp [lowerProduct]
  | succ n ih =>
    let g := fun i j : Fin n => f i.castSucc j.castSucc
    let t := Fin.last n
    have h₁ : (∏ i,∏ j, f i j)= ((∏ i,∏ j, g i j)*(∏ i : Fin n, f i.castSucc t))*
      (∏ j : Fin n,f t j.castSucc) := by
      rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc (fun j => f (Fin.last n) j),hd,mul_one]
      congr 1
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => Fin.prod_univ_castSucc _
    rw [h₁,ih g (fun i j => hs _ _) (fun i => hd _)]
    rw [lower_step]
    rw [show (∏ j : Fin n,f t j.castSucc)=∏ j : Fin n, f j.castSucc t from Finset.prod_congr rfl fun j _ => hs _ _]
    dsimp only [g,t]
    ring

theorem norm_complete_det {n : ℕ} (u : Fin n → ℂ) (hgap : ∀ i j, 1-u i*u j≠0) :
    ‖completeRootProduct u‖=‖(Matrix.of (fun i j => 1+rootKernel (u i) (u j))).det‖ := by
  let F := fun i j : Fin n => if i≠j then ‖rootKernel (u i) (u j)‖ else 1
  have hf : ∀ i j,F i j=F j i := by
    intro i j
    by_cases hh : i=j
    · subst j; rfl
    simp only [F,ite_eq_left hh,ite_eq_left (Ne.symm hh)]
    rw [rootKernel_swap,norm_neg]
  have hp : ‖completeRootProduct u‖=∏ i,∏ j, F i j := by
    have he : rootPairs n=(Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2) := by ext p; simp [rootPairs]
    simp only [completeRootProduct,deletedRootProduct,Finset.sdiff_empty,he,norm_prod,
      Finset.prod_filter,Finset.prod_product,F]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    split <;> simp
  rw [hp,ordered_twice F hf (by simp [F])]
  have hdet := ManuscriptCauchy.kernel_cauchy u hgap
  change (Matrix.of (fun i j => 1+rootKernel (u i) (u j))).det=_ at hdet
  rw [hdet]
  unfold lowerProduct ManuscriptCauchy.unordered
  simp only [norm_prod,norm_pow]
  simp only [←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro i _
  have hi : (⟨i.val,i.isLt.trans j.isLt⟩ : Fin n)≠j := fun e => (Nat.ne_of_lt i.isLt) (congrArg Fin.val e)
  simp only [F,ite_eq_left hi,rootKernel]

theorem complete_all_hadamard {n : ℕ} (u : Fin n → ℂ) {M δ : ℝ} (hM : 0≤M) (hδ : 0<δ)
    (hu : ∀ i, ‖u i‖≤M) (hd : ∀ i j,δ≤‖1-u i*u j‖) :
    ‖completeRootProduct u‖≤(Real.sqrt n*(1+2*M/δ))^n := by
  rw [norm_complete_det u (fun i j => norm_pos_iff.mp (hδ.trans_le (hd i j)))]
  have hC : 0≤1+2*M/δ := by positivity
  let M' := Matrix.of (fun i j => 1+rootKernel (u i) (u j))
  have he (i j : Fin n) : ‖M' i j‖≤1+2*M/δ :=
    (norm_add_le _ _).trans (by rw [norm_one]; gcongr; exact rootKernel_norm_bound hM hδ (hu i) (hu j) (hd i j))
  simpa only [M',Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
    using ManuscriptHadamard.row_bound_by_entry M' (fun _ => 1+2*M/δ) (fun _=>hC) he

theorem cluster_decay {N : ℕ} (u : Fin N → ℂ) (T : Finset (Fin N)) (a : ℂ)
    {M δ : ℝ} (hM : 0≤M) (hδ : 0<δ)
    (hu : ∀ lam : ℂ, ‖lam‖≤2 → ∀ i, ‖clusterDilate u T a lam i‖≤M)
    (hd : ∀ lam : ℂ, ‖lam‖≤2 → ∀ i j, δ≤‖1-clusterDilate u T a lam i*clusterDilate u T a lam j‖) :
    ‖completeRootProduct u‖≤(Real.sqrt N*(1+2*M/δ))^N/(2:ℝ)^(T.card*T.card-T.card) := by
  have hb (lam : ℂ) (hl : lam∈closedBall 0 2) : ‖lam‖≤2 := by simpa [mem_closedBall] using hl
  have ha (lam : ℂ) (hl : lam∈closedBall 0 2) := cluster_deflated_analyticAt u T a lam
    (fun i j => norm_pos_iff.mp (hδ.trans_le (hd lam (hb lam hl) i j)))
  have h := norm_one_of_power_factor (f:=fun lam => completeRootProduct (clusterDilate u T a lam))
    (g:=clusterDeflatedProduct u T a) (T.card*T.card-T.card) (fun lam hl => (ha lam hl).differentiableAt.differentiableWithinAt)
    (fun lam _ => cluster_product_factorization u T a lam)
    (fun lam hl => complete_all_hadamard _ hM hδ (hu lam (hb lam hl)) (hd lam (hb lam hl)))
  simpa only [clusterDilate_one] using h

/-- The constants only depend on the root bound and the reciprocal gap,
and the bound holds for odd and even particle counts uniformly. -/
theorem root_gaussian {M δ : ℝ} (hM : 0≤M) (hδ : 0<δ) :
    ∃ A>0, ∃ κ>0, ∀ N : ℕ, ∀ u : Fin N → ℂ,
      (∀ i, ‖u i‖≤M) → (∀ i j, δ≤‖1-u i*u j‖) →
      ‖completeRootProduct u‖≤A^N*Real.exp (-κ*(N:ℝ)^2) := by
  obtain ⟨r,hr,_,hprotect⟩ := reciprocal_gap_neighborhood hM hδ
  obtain ⟨S,hS,_,hcover⟩ := bounded_roots_finite_cover hM hr
  have hs : (0:ℝ)<S.card := by exact_mod_cast Finset.card_pos.mpr hS
  let C := 1+2*(M+1)/(δ/2)
  have hC : 0<C := by dsimp [C]; positivity
  obtain ⟨A,hA,κ,hκ,habsorb⟩ := hadamard_cluster_gaussian hs hC
  refine ⟨A,hA,κ,hκ,?_⟩
  intro N u hu hd
  by_cases hn : N=0
  · subst N
    simp [completeRootProduct,deletedRootProduct,rootPairs]
  obtain ⟨a,_,T,hcard,hcluster⟩ := cluster_from_finite_cover hS u (fun i => hcover (u i) (hu i))
  have hdisp (lam : ℂ) (hlam : ‖lam‖≤2) (i : Fin N) :
      ‖clusterDilate u T a lam i-u i‖ ≤ 3*r :=
    clusterDilate_displacement u T a lam hr.le (fun i hi => (hcluster i hi).le) hlam i
  have hbound (lam : ℂ) (hlam : ‖lam‖≤2) (i j : Fin N) :=
    hprotect (u i) (u j) (clusterDilate u T a lam i) (clusterDilate u T a lam j)
      (hu i) (hu j) (hd i j) (hdisp lam hlam i) (hdisp lam hlam j)
  have hg := cluster_decay u T a (show 0≤M+1 by linarith) (half_pos hδ)
    (fun lam hl i => (hbound lam hl i i).1) (fun lam hl i j => (hbound lam hl i j).2.2)
  exact hg.trans (habsorb N T.card (Nat.pos_of_ne_zero hn) (by simpa only [mul_comm] using (div_le_iff₀ hs).mp hcard))

end LinIsing.UISDC.Cluster
