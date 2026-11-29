import IsingCommon.UISDCSpectrumGridMesh

/-! A member of the safe cosine grid admits ordinary finite index
representatives satisfying the exact deletions in the manuscript. -/
noncomputable section
namespace LinIsing.UISDC.SliceSpectrum
open Set Real

def gridCos (N j : ℕ) : ℝ := cos (2*π*(j:ℝ)/(N:ℝ))

theorem cos_residue (j : ℤ) {N : ℕ} (hN : 0<N) :
    ∃ k : Fin N, cos (2*π*(j:ℝ)/(N:ℝ))=gridCos N k.val := by
  let n := (N:ℤ)
  let i := j % n
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hN
  have hi : 0 ≤ i := Int.emod_nonneg _ hn.ne'
  have hi' : i < n := Int.emod_lt_of_pos _ hn
  let k : Fin N := ⟨i.toNat,by omega⟩
  have hki : (k.val:ℤ)=i := Int.toNat_of_nonneg hi
  have hj : j=i+n*(j/n) := (Int.emod_add_mul_ediv j n).symm
  have hkR : (k.val:ℝ)=(i:ℝ) := by exact_mod_cast hki
  have hjR : (j:ℝ)=(i:ℝ)+(N:ℝ)*((j/n:ℤ):ℝ) := by exact_mod_cast hj
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have ha : 2*π*(j:ℝ)/(N:ℝ) = 2*π*(k.val:ℝ)/(N:ℝ) + ((j/n:ℤ):ℝ)*(2*π) := by
    rw [hkR, hjR]
    field_simp [hN']
  exact ⟨k,by rw [ha,cos_add_int_mul_two_pi];rfl⟩

/-- Positive indices strictly less than N are represented by Fin N. The
deleted corner uses index values, and in even order j+k=p is omitted. -/
def gridParameters (d : ℕ) : Set (ℝ×ℝ) :=
  {ab | ∃ p : ℕ, p.Prime ∧ Odd p ∧ ∃ j k : Fin (d*p),
    (j.val≠0 ∨ k.val≠0) ∧ (d=2 → j.val+k.val≠p) ∧
      ab=(gridCos (d*p) j.val,gridCos (d*p) k.val)}

theorem gridParameters_subset_square (d : ℕ) : gridParameters d⊆cosineSquare := by
  rintro _ ⟨p,_,_,j,k,_,_,rfl⟩
  exact ⟨⟨neg_one_le_cos _,cos_le_one _⟩,⟨neg_one_le_cos _,cos_le_one _⟩⟩

theorem safe_to_finite {d : ℕ} (hd : 0<d) :
    deletedPrimeCosineGrid (d:ℝ)⊆gridParameters d := by
  rintro _ ⟨⟨_,⟨p,hp,ho,a,b,rfl⟩,rfl⟩,hcorner,hanti⟩
  have hN := Nat.mul_pos hd hp.pos
  let N := d*p
  have conv (u : ℤ) :
      2*π*((u:ℝ)/(p:ℝ))/(d:ℝ)=2*π*(u:ℝ)/(N:ℝ) := by
    simp only [N,Nat.cast_mul]
    ring
  obtain ⟨j,hj⟩ := cos_residue a hN
  obtain ⟨k,hk⟩ := cos_residue b hN
  have hpairs : cosineGridMap (d:ℝ) ((a:ℝ)/(p:ℝ),(b:ℝ)/(p:ℝ)) =
      (gridCos N j.val, gridCos N k.val) := by
    unfold cosineGridMap
    simp only [conv,hj,hk,N]
  refine ⟨p,hp,ho,j,k,?_,?_,hpairs⟩
  · by_contra! h
    apply hcorner
    rw [hpairs,h.1,h.2]
    simp [gridCos]
  · rintro rfl hsum
    apply hanti
    rw [hpairs]
    change cos (2*π*(j.val:ℝ)/((2*p:ℕ):ℝ))+cos (2*π*(k.val:ℝ)/((2*p:ℕ):ℝ))=0
    have hp' : (p:ℝ)≠0 := by exact_mod_cast hp.ne_zero
    have hsumR : (j.val:ℝ)+(k.val:ℝ)=(p:ℝ) := by exact_mod_cast hsum
    have he : 2*π*(k.val:ℝ)/((2*p:ℕ):ℝ)=π-2*π*(j.val:ℝ)/((2*p:ℕ):ℝ) := by
      push_cast
      field_simp
      linarith only [hsumR]
    rw [he,cos_pi_sub]
    ring

theorem literal_grid_dense {d : ℕ} (hd : 0<d) : cosineSquare⊆closure (gridParameters d) :=
  (square_subset_closure_deletedPrimeCosineGrid (by exact_mod_cast hd.ne' : (d:ℝ)≠0)).trans
    (closure_mono (safe_to_finite hd))

end LinIsing.UISDC.SliceSpectrum
