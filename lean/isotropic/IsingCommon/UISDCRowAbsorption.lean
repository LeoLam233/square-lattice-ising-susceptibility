import IsingCommon.UISDCDeletionProduct

/-! Largest angular entry of each row consumes at most one oriented
root factor. The deletion bound is furnished from the true local
Gaussian bound and the product-circle Jensen calculation. -/
noncomputable section
namespace LinIsing.UISDC.Cluster
open Set Metric
open scoped BigOperators

theorem deleted_root_gaussian {M δ : ℝ} (hM : 0≤M) (hδ : 0<δ) :
    ∃ A>0, ∃ κ>0, ∀ n : ℕ, ∀ u : Fin n → ℂ, ∀ E : Finset (Fin n × Fin n),
      E⊆rootPairs n → E.card≤n → (∀ i, ‖u i‖≤M) → (∀ i j,δ≤‖1-u i*u j‖) →
      ‖deletedRootProduct u E‖≤A^n*Real.exp (-κ*(n:ℝ)^2) := by
  obtain ⟨r,hr,_,hprotect⟩ := reciprocal_gap_neighborhood hM hδ
  obtain ⟨A,hA,κ,hκ,hall⟩ := root_gaussian (show 0≤M+1 by linarith) (half_pos hδ)
  let K := 1+(M+1)^2
  let C := max 1 (K/r)
  have hK : 0<K := by dsimp [K]; positivity
  have hC : 1≤C := le_max_left _ _
  refine ⟨A*C,mul_pos hA (one_pos.trans_le hC),κ,hκ,?_⟩
  intro n u E hE hc hu hd
  have tube (w : Fin n → ℂ) (hw : ∀ i,‖w i-u i‖≤r) (i j : Fin n) :=
    hprotect (u i) (u j) (w i) (w j) (hu i) (hu j) (hd i j)
      (by linarith [hw i]) (by linarith [hw j])
  have hden (w : Fin n → ℂ) (hw : ∀ i,‖w i-u i‖≤r) (i j : Fin n) : ‖1-w i*w j‖≤K := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_mul]
    dsimp only [K]
    apply add_le_add_right
    rw [pow_two]
    exact mul_le_mul (tube w hw i j).1 (tube w hw i j).2.1 (norm_nonneg _) (by linarith)
  have hdg := deletion_on_polydisk u hr hK (mul_pos (pow_pos hA n) (Real.exp_pos _)) E hE
    (fun w hw i j => norm_pos_iff.mp ((half_pos hδ).trans_le (tube w hw i j).2.2))
    hden (fun w hw => hall n w (fun i => (tube w hw i i).1) (fun i j => (tube w hw i j).2.2))
  have hpow : (K/r)^E.card≤ C^n := (pow_le_pow_left₀ (div_nonneg hK.le hr.le) (le_max_right _ _) _).trans
    (pow_le_pow_right₀ hC hc)
  calc
    _ ≤ (A^n*Real.exp (-κ*(n:ℝ)^2))*C^n := hdg.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    _ = _ := by rw [mul_pow]; ring

private def selected {n : ℕ} (g : Fin n→Fin n) : Finset (Fin n × Fin n) :=
  (Finset.univ.filter (fun i => i≠g i)).image (fun i => (i,g i))

private theorem selection {n : ℕ} (g : Fin n→Fin n) :
    selected g⊆rootPairs n ∧ (selected g).card≤n := by
  constructor
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · exact Finset.card_image_le.trans (by simpa only [Finset.card_univ,Fintype.card_fin] using
      (Finset.card_le_card (Finset.filter_subset (fun i => i≠g i) Finset.univ)))

private def selectedFactor {n : ℕ} (g : Fin n→Fin n) (u : Fin n→ℂ) (i : Fin n) : ℂ :=
  if i≠g i then rootKernel (u i) (u (g i)) else 1

private theorem restore_selected {n : ℕ} (g : Fin n→Fin n) (u : Fin n→ℂ) :
    completeRootProduct u=deletedRootProduct u (selected g)*(∏ i,selectedFactor g u i) := by
  unfold completeRootProduct deletedRootProduct selectedFactor
  rw [Finset.sdiff_empty,←Finset.prod_sdiff (f:=fun p : Fin n × Fin n => rootKernel (u p.1) (u p.2)) (selection g).1]
  congr 1
  unfold selected
  rw [Finset.prod_image (by intro a _ b _ h; exact congrArg Prod.fst h),Finset.prod_filter]

/-- Before the Gaussian is rescaled, the exact Hadamard loss is one
factor sqrt(N) per row. No angular denominator bound at different
labels enters. The removable case is obtained from ordinary points. -/
theorem angular_row_absorption {n : ℕ} (z u : Fin n → ℂ) {M δ B : ℝ}
    (hM : 0≤M) (hδ : 0<δ) (hu : ∀ i, ‖u i‖≤M) (hd : ∀ i j,δ≤‖1-u i*u j‖)
    (hz : ∀ i j,1-z i*z j≠0)
    (hp : ∀ i j,i≠j→‖rootKernel (z i) (z j)*rootKernel (u i) (u j)‖≤M)
    (hB : ∀ E⊆rootPairs n,E.card≤n → ‖deletedRootProduct u E‖≤B) :
    ‖completeRootProduct z‖*‖completeRootProduct u‖≤
      ((Real.sqrt (n:ℝ))^n)*((1+2*M/δ+M)^n)*B := by
  classical
  let Z := Matrix.of (fun i j : Fin n => 1+rootKernel (z i) (z j))
  have hchoose (i : Fin n) : ∃ k : Fin n, ∀ j : Fin n, ‖Z i j‖≤‖Z i k‖ := by
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun j => ‖Z i j‖) ⟨i,Finset.mem_univ _⟩
    exact ⟨k,fun j => hk j (Finset.mem_univ _)⟩
  choose g hg using hchoose
  have hdet := ManuscriptHadamard.row_bound_by_entry Z (fun i => ‖Z i (g i)‖) (fun _ => norm_nonneg _) hg
  have he (i : Fin n) : ‖Z i (g i)‖*‖selectedFactor g u i‖≤1+2*M/δ+M := by
    by_cases h : i=g i
    · have hh : ‖Z i (g i)‖=1 := by simp [Z,←h,rootKernel_self]
      simp only [hh,selectedFactor,not_not.mpr h,ite_false,norm_one,one_mul]
      have : 0≤2*M/δ := by positivity
      linarith
    · rw [selectedFactor,ite_eq_left h,←norm_mul]
      change ‖(1+rootKernel (z i) (z (g i)))*rootKernel (u i) (u (g i))‖≤_
      rw [add_mul,one_mul]
      exact (norm_add_le _ _).trans (by linarith [rootKernel_norm_bound hM hδ (hu i) (hu (g i)) (hd i (g i)),hp i (g i) h])
  have hprod := Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun i _ => he i)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hprod
  have hdg := hB (selected g) (selection g).1 (selection g).2
  rw [norm_complete_det z hz,restore_selected g u,norm_mul,norm_prod]
  change ‖Z.det‖*(_*_)≤_
  calc
    _ ≤ ((Real.sqrt (n:ℝ))^n * ∏ i, ‖Z i (g i)‖)*(‖deletedRootProduct u (selected g)‖*∏ i,‖selectedFactor g u i‖) :=
      mul_le_mul_of_nonneg_right hdet (by positivity)
    _ = (Real.sqrt (n:ℝ))^n*((∏ i,‖Z i (g i)‖)*(∏ i,‖selectedFactor g u i‖))*‖deletedRootProduct u (selected g)‖ := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hprod (by positivity)) hdg (norm_nonneg _) (by positivity)

end LinIsing.UISDC.Cluster
