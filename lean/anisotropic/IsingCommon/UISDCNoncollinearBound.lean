import IsingCommon.UISDCNoncollinearWeight

/-! Uniform Gaussian suppression of each filled block in §5, on a
single complex tube in all scalar and angular coordinates, before Cauchy. -/
noncomputable section
namespace LinIsing.UISDC.Noncollinear
open Set Metric Complex Cluster Negative
open scoped BigOperators

theorem norm_divided_pair (neg : Bool) (h B q w : ℂ) {D C δ : ℝ}
    (hB : ‖B‖≤D) (hu : ‖rho neg h B q‖≤C) (hv : ‖rho neg h B w‖≤C)
    (hd : 0<δ) (hg : δ≤‖1-rho neg h B q*rho neg h B w‖) :
    ‖dividedPair neg h B q w‖≤4*D*C*C/δ^2 := by
  rw [dividedPair,norm_div,norm_pow,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
  have hD := (norm_nonneg B).trans hB
  have hC := (norm_nonneg _).trans hu
  exact div_le_div₀ (by positivity)
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num)) hu (norm_nonneg _) (by positivity))
      hv (norm_nonneg _) (by positivity)) (sq_pos_of_pos hd) (pow_le_pow_left₀ hd.le hg 2)

theorem uniform_filled_block (neg : Bool) {a b β M : ℝ}
    (ha : -1<a) (hb : b<1) (hβ : 0<β) :
    ∃ r>0,∃ κ>0,∀ l : ℕ,∃ C>0,∀ k : ℕ,∀ h B logB : ℂ, exp logB=B →
    ‖B‖≤M → ∀ q : Fin (l+k)→ℂ,(∀ i,(h,B,q i)∈cthickening r (base neg a b β M)) →
      numerator neg h B logB q=retainedZeros l k q*filledNumerator l k neg h B logB q ∧
      ‖filledNumerator l k neg h B logB q‖≤C^(l+k)*Real.exp (-κ*((l+k:ℕ):ℝ)^2) := by
  obtain ⟨r₀,hr₀,d,hd,E,hE,hbranch⟩ := compact_root_neighborhood (M:=M) neg ha hb hβ
  obtain ⟨r₁,hr₁,hcompact⟩ := (compact_base neg a b β M).exists_isCompact_cthickening
  let r := min r₀ r₁
  let K := cthickening r (base neg a b β M)
  have hsmall : K⊆cthickening r₀ (base neg a b β M) := cthickening_mono (min_le_left _ _) _
  have hK : IsCompact K := hcompact.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right _ _) _)
  let Z := fun x : Coordinates×Coordinates=>‖sin ((x.1.2.2-x.2.2.2)/2)^2‖
  have hZ : Continuous Z := by unfold Z;fun_prop
  obtain ⟨S,hS⟩ := (hK.prod hK).bddAbove_image hZ.continuousOn
  let D := max 1 M
  let δ := d^2
  let Q := 4*D*E*E/δ^2
  let P := max E ((max 1 S)*Q)
  let O := 2*E/δ
  have hD : 0<D := zero_lt_one.trans_le (le_max_left _ _)
  have hδ : 0<δ := sq_pos_of_pos hd
  have hQ : 0<Q := by dsimp only [Q];positivity
  have hP : 0<P := hE.trans_le (le_max_left _ _)
  have hO : 0<O := by dsimp only [O];positivity
  obtain ⟨_,_,κ,hκ,_,hdiv⟩ := physical_pair_estimate hP.le hδ
  refine ⟨r,lt_min hr₀ hr₁,κ,hκ,?_⟩
  intro l
  obtain ⟨T,hT,hblock⟩ := hdiv l Q
  refine ⟨D*O*T,mul_pos (mul_pos hD hO) hT,?_⟩
  intro k h B logB hl hB q hq
  let x (i : Fin (l+k)) : Coordinates := (h,B,q i)
  let u := fun i => rho neg h B (q i)
  let A := fun i j=>pair neg h B (q i) (q j)
  let F := fun i j : Fin l=>dividedPair neg h B (q (i.castAdd k)) (q (j.castAdd k))
  have hbr (i) := hbranch (x i) (hsmall (hq i))
  have hgap (i j) : δ≤‖1-u i*u j‖ := reciprocal_lower_gap hd (hbr i).2.1 (hbr j).2.1
  have hne (i j) : 1-u i*u j≠0 := norm_pos_iff.mp (hδ.trans_le (hgap i j))
  have hf (i j) : ‖dividedPair neg h B (q i) (q j)‖≤Q :=
    norm_divided_pair neg h B _ _ (hB.trans (le_max_right _ _)) (hbr i).2.2 (hbr j).2.2 hδ (hgap i j)
  have hp (i j) : ‖A i j‖≤P := by
    rw [show A i j=sin ((q i-q j)/2)^2*dividedPair neg h B (q i) (q j) from sine_pair ..,norm_mul]
    have hz : ‖sin ((q i-q j)/2)^2‖≤max 1 S :=
      (hS ⟨(x i,x j),⟨hq i,hq j⟩,rfl⟩).trans (le_max_right _ _)
    exact (mul_le_mul hz (hf i j) (norm_nonneg _) (zero_le_one.trans (le_max_left _ _))).trans (le_max_right _ _)
  have hlim : isPairLimit P δ A := physical_pair_limit neg h B q hδ
    (fun i=>(hbr i).2.2.trans (le_max_left _ _)) hgap (fun i j _=>hp i j) (fun i=>(hbr i).1)
  have hb' := hblock k A hlim F (fun i j _=>hf (i.castAdd k) (j.castAdd k))
  have hbo : ‖∏ i,ISO.oneBody (u i)‖≤O^(l+k) := by
    rw [norm_prod]
    have hh (i) : ‖ISO.oneBody (u i)‖≤O := gaussian_one_bound hδ (hbr i).2.2 (hgap i i)
    exact (Finset.prod_le_prod₀ (fun i _=>norm_nonneg _) (fun i _=>hh i)).trans_eq (by simp)
  refine ⟨numerator_factorization l k neg h B logB hl q hne,?_⟩
  change ‖exp (((l+k:ℕ):ℂ)*logB/2)*(∏ i,ISO.oneBody (u i))*fixedDividedBlock l k A F‖≤_
  rw [norm_mul,norm_mul]
  calc _≤(D^(l+k)*O^(l+k))*(T^(l+k)*Real.exp (-κ*((l+k:ℕ):ℝ)^2)) :=
          mul_le_mul (mul_le_mul (remaining_power hB hl _) hbo (norm_nonneg _) (pow_nonneg hD.le _)) hb'
            (norm_nonneg _) (mul_nonneg (pow_nonneg hD.le _) (pow_nonneg hO.le _))
       _=_ := by rw [mul_pow,mul_pow];ring

end LinIsing.UISDC.Noncollinear
