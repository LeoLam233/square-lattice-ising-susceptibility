import IsingCommon.UISDCClusterBound
import IsingCommon.UISDCDeletionCircle

/-! Iterated submeans of the undeleted root product on the product of
circles, with an arbitrary finite set of oriented deletions. -/
noncomputable section
namespace LinIsing.UISDC.Cluster
open Set Metric
open scoped Topology BigOperators

private def insertNumerators {n : ℕ} (E : Finset (Fin n × Fin n)) (U : Finset (Fin n))
    (r : ℝ) (w : Fin n → ℂ) : ℂ :=
  deletedRootProduct w E * ∏ p∈ E.filter (fun p => p.1∉U), (w p.1-w p.2)/(r:ℂ)

private theorem split_numerators {n : ℕ} (E : Finset (Fin n × Fin n)) (U : Finset (Fin n))
    {i : Fin n} (hi : i∉U) (r : ℝ) (w : Fin n → ℂ) :
    insertNumerators E U r w=insertNumerators E (insert i U) r w*
      ∏ p∈E.filter (fun p => p.1=i), (w p.1-w p.2)/(r:ℂ) := by
  classical
  let A := E.filter (fun p => p.1∉insert i U)
  let T := E.filter (fun p => p.1=i)
  have dis : Disjoint A T := by
    apply Finset.disjoint_left.mpr
    intro p hp ht
    have h₁ := (Finset.mem_filter.mp hp).2
    have h₂ := (Finset.mem_filter.mp ht).2
    exact h₁ (Finset.mem_insert.mpr (Or.inl h₂))
  have cover : E.filter (fun p => p.1∉U)=A∪T := by
    ext p
    simp only [A,T,Finset.mem_filter,Finset.mem_union,Finset.mem_insert,not_or]
    by_cases h : p.1=i
    · simp [h,hi]
    · simp [h]
  rw [insertNumerators,cover,Finset.prod_union dis,←mul_assoc]
  rfl

private theorem insert_analytic {n : ℕ} (E : Finset (Fin n × Fin n))
    (U : Finset (Fin n)) (r : ℝ) (w : Fin n → ℂ) (i : Fin n) {z : ℂ}
    (hg : ∀ a b : Fin n, 1-(Function.update w i z a)*(Function.update w i z b)≠0) :
    AnalyticAt ℂ (fun y => insertNumerators E U r (Function.update w i y)) z := by
  classical
  have ha (a : Fin n) : AnalyticAt ℂ (fun y => Function.update w i y a) z := by
    by_cases h : a=i
    · subst a
      simp only [Function.update_self]
      exact analyticAt_id
    · simpa only [Function.update_of_ne h] using (analyticAt_const (v:=w a) (x:=z))
  unfold insertNumerators deletedRootProduct rootKernel
  apply AnalyticAt.mul
  · apply Finset.analyticAt_fun_prod
    intro p _
    exact ((ha _).sub (ha _)).div (analyticAt_const.sub ((ha _).mul (ha _))) (hg _ _)
  · apply Finset.analyticAt_fun_prod
    intro p _
    simpa only [div_eq_mul_inv] using! ((ha p.1).sub (ha p.2)).mul (analyticAt_const (v:=((r:ℂ)⁻¹)))

/-- Arbitrary oriented deletions (two orientations available per geometric
pair) on the true product of circles. Only the full product on this
polydisk enters the hypothesis. -/
theorem deletion_on_polydisk {n : ℕ} (u : Fin n → ℂ) {r K B : ℝ}
    (hr : 0<r) (hK : 0<K) (hB : 0<B) (E : Finset (Fin n × Fin n)) (hE : E⊆rootPairs n)
    (gap : ∀ w : Fin n → ℂ, (∀ i,‖w i-u i‖≤r) → ∀ i j, 1-w i*w j≠0)
    (den : ∀ w : Fin n → ℂ, (∀ i,‖w i-u i‖≤r) → ∀ i j, ‖1-w i*w j‖≤K)
    (full : ∀ w : Fin n → ℂ, (∀ i,‖w i-u i‖≤r) → ‖completeRootProduct w‖≤B) :
    ‖deletedRootProduct u E‖≤B*(K/r)^E.card := by
  classical
  let L := B*(K/r)^E.card
  have hL : 0<L := mul_pos hB (pow_pos (div_pos hK hr) _)
  have hstep (U : Finset (Fin n)) :
      ∀ w : Fin n → ℂ, (∀ i,‖w i-u i‖≤r) → (∀ i∈U, w i=u i) →
        ‖insertNumerators E U r w‖≤L := by
    induction U using Finset.induction_on with
    | empty =>
      intro w hw _
      have hrew : insertNumerators E ∅ r w=
          completeRootProduct w * ∏ p∈E, (1-w p.1*w p.2)/(r:ℂ) := by
        unfold insertNumerators completeRootProduct deletedRootProduct
        simp only [Finset.notMem_empty,not_false_eq_true,Finset.filter_true,Finset.sdiff_empty]
        rw [←Finset.prod_sdiff (f:=fun p : Fin n × Fin n => rootKernel (w p.1) (w p.2)) hE,mul_assoc,
          ←Finset.prod_mul_distrib]
        congr 1
        apply Finset.prod_congr rfl
        intro p _
        unfold rootKernel
        field_simp [gap w hw _ _]
      have hfac (p : Fin n × Fin n) : ‖(1-w p.1*w p.2)/(r:ℂ)‖≤K/r := by
        rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
        exact div_le_div_of_nonneg_right (den w hw _ _) hr.le
      rw [hrew,norm_mul,norm_prod]
      apply mul_le_mul (full w hw) _ (Finset.prod_nonneg (by intro; intros; positivity)) hB.le
      simpa only [Finset.prod_const] using Finset.prod_le_prod₀ (s:=E) (fun _ _ => norm_nonneg _) (fun p _ => hfac p)
    | @insert i U hi ih =>
      intro w hw hfix
      have hwi : w i=u i := hfix i (Finset.mem_insert_self _ _)
      let T := E.filter (fun p => p.1=i)
      let f := fun z : ℂ => insertNumerators E (insert i U) r (Function.update w i z)
      have hw' (z : ℂ) (hz : z∈closedBall (u i) r) (a : Fin n) :
          ‖(Function.update w i z a)-u a‖≤r := by
        by_cases h : a=i
        · subst a
          simpa only [Function.update_self,mem_closedBall,dist_eq_norm] using hz
        · simpa only [Function.update_of_ne h] using hw a
      have hf : AnalyticOnNhd ℂ f (closedBall (u i) r) :=
        fun z hz => insert_analytic E _ r w i (gap _ (hw' z hz))
      have hcircle (z : ℂ) (hz : z∈sphere (u i) r) :
          ‖f z‖* (∏ p∈T,‖z-w p.2‖) ≤ L*r^T.card := by
        let w' := Function.update w i z
        have hh := ih w' (hw' z (sphere_subset_closedBall hz)) (by
          intro j hj
          have hji : j≠i := fun h => hi (h ▸ hj)
          simpa only [w',Function.update_of_ne hji] using hfix j (Finset.mem_insert_of_mem hj))
        rw [split_numerators E U hi r w',norm_mul,norm_prod] at hh
        have he (p : Fin n × Fin n) (hp : p∈T) : ‖(w' p.1-w' p.2)/(r:ℂ)‖=‖z-w p.2‖/r := by
          obtain ⟨hpe,hpi⟩ := Finset.mem_filter.mp hp
          have hne : p.1≠p.2 := (Finset.mem_offDiag.mp (hE hpe)).2.2
          have hsi : p.2≠i := by rwa [←hpi,ne_comm]
          simp only [w',hpi,Function.update_self,Function.update_of_ne hsi,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
        change ‖f z‖ * (∏ p∈T,‖(w' p.1-w' p.2)/(r:ℂ)‖)≤L at hh
        rw [Finset.prod_congr rfl he,Finset.prod_div_distrib,Finset.prod_const,←mul_div_assoc] at hh
        exact (div_le_iff₀ (pow_pos hr _)).mp hh
      have hc := CircleLogs.restore_numerators T (fun p => w p.2) hr (mul_pos hL (pow_pos hr _)) hf hcircle
      have he : Function.update w i (u i)=w := by rw [←hwi,Function.update_eq_self]
      change ‖insertNumerators E (insert i U) r (Function.update w i (u i))‖*r^T.card≤_ at hc
      rw [he] at hc
      exact le_of_mul_le_mul_right hc (pow_pos hr _)
  simpa only [insertNumerators,Finset.mem_univ,not_true_eq_false,Finset.filter_false,Finset.prod_empty,mul_one,L] using
    hstep Finset.univ u (fun i => by simp [hr.le]) (fun _ _ => rfl)

end LinIsing.UISDC.Cluster
