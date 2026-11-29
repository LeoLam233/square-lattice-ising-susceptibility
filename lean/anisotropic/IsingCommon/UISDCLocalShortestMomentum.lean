import IsingCommon.UISDCLocalPhysicalDensity
import IsingCommon.UISDCLocalLiftedTorus

/-! Shortest displacements are filled for the actual constrained cube,
including the dependent last angle. Their sum is an odd multiple of π
in every odd sector, and each winding has energy Q+π²w²/n. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter MeasureTheory Real
open scoped BigOperators
open BoundaryJets.Tails

def physicalShortDisplacements {d : ℕ} (x : Fin d→ℝ) (i : Fin (d+1)) :=
  transferShortAngle (Angular.constrainedAngles 0 x i-π)

def physicalWindingNumber {d : ℕ} (x : Fin d→ℝ) : ℤ :=
  -((d+1:ℕ):ℤ)-2*∑ i,toIocDiv Real.two_pi_pos (-π) (Angular.constrainedAngles 0 x i-π)

theorem actual_shortest_winding {d : ℕ} (x : Fin d→ℝ) :
    (∀ i,physicalShortDisplacements x i∈Ioc (-π) π) ∧
    (∑ i,physicalShortDisplacements x i)=(physicalWindingNumber x:ℝ)*π ∧
    (Odd (d+1) → Odd (physicalWindingNumber x)) := by
  refine ⟨fun i => transferShortAngle_mem _,?_,?_⟩
  · unfold physicalShortDisplacements physicalWindingNumber
    simp only [transferShortAngle_formula,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,←Finset.sum_mul,Angular.constrainedAngles_total,zero_sub,Int.cast_sub,Int.cast_neg,Int.cast_mul,
      Int.cast_natCast,Int.cast_ofNat,Int.cast_sum]
    ring
  · rintro ⟨k,hk⟩
    have h : ((d+1:ℕ):ℤ)=2*(k:ℤ)+1 := by exact_mod_cast hk
    let l := ∑ i,toIocDiv Real.two_pi_pos (-π) (Angular.constrainedAngles 0 x i-π)
    refine ⟨-(k:ℤ)-l-1,?_⟩
    change -((d+1:ℕ):ℤ)-2*l=_
    rw [h];ring

def windingOffset {n : ℕ} (w : ℤ) := (w:ℝ)*π/(n:ℝ)
def windingShape {n : ℕ} (w : ℤ) (q : Fin n→ℝ) (i : Fin n) := q i-windingOffset (n:=n) w

theorem winding_center_energy {n : ℕ} (hn : 0<n) {w : ℤ} (q : Fin n→ℝ) (hsum : (∑ i,q i)=(w:ℝ)*π) :
    (∑ i,windingShape w q i)=0 ∧
      (∑ i,q i^2)=(∑ i,windingShape w q i^2)+π^2*(w:ℝ)^2/(n:ℝ) := by
  let c := windingOffset (n:=n) w
  have hN : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hc : (n:ℝ)*c=(w:ℝ)*π := by unfold c windingOffset;field_simp
  change (∑ i,(q i-c))=0 ∧ (∑ i,q i^2)=(∑ i,(q i-c)^2)+_
  have he (i : Fin n) : (q i-c)^2=q i^2-2*c*q i+c^2 := by ring
  constructor
  · simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hsum,hc,sub_self]
  · simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,hsum]
    dsimp only [c,windingOffset]
    field_simp
    ring

theorem physical_winding_shape {d : ℕ} (ho : Odd (d+1)) (x : Fin d→ℝ) :
    let n := d+1
    let δ := physicalShortDisplacements x
    let w := physicalWindingNumber x
    let v := windingShape w δ
    Odd w ∧ (∑ i,v i)=0 ∧
      (∑ i,δ i^2)=(∑ i,v i^2)+π^2*(w:ℝ)^2/(n:ℝ) ∧
      π^2/(n:ℝ)≤∑ i,δ i^2 ∧
      ∀ σ : ℝ,(∑ i,δ i^2)<σ → (w:ℝ)^2<(n:ℝ)*σ/π^2 := by
  let n := d+1
  let δ := physicalShortDisplacements x
  let w := physicalWindingNumber x
  obtain ⟨_,hs,hw⟩ := actual_shortest_winding x
  have hodd := hw ho
  obtain ⟨hz,hQ⟩ := winding_center_energy (Nat.succ_pos d) δ hs
  have hQ₀ : 0≤∑ i,windingShape w δ i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hn : 0<(n:ℝ) := by dsimp [n];positivity
  have hne : w≠0 := by
    rintro hh
    obtain ⟨k,hk⟩ := hodd
    change w=2*k+1 at hk
    omega
  have hpos : (0:ℤ) < |w| := abs_pos.mpr hne
  have habs : (1:ℝ) ≤ |(w:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |w| by omega)
  have hw₂ : (1:ℝ)≤(w:ℝ)^2 := by simpa only [one_pow,sq_abs] using pow_le_pow_left₀ zero_le_one habs 2
  have hmass : π^2*(w:ℝ)^2/(n:ℝ)≤∑ i,δ i^2 := by rw [hQ];linarith only [hQ₀]
  refine ⟨hodd,hz,hQ,?_,?_⟩
  · exact (div_le_div_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hw₂ (sq_nonneg π)) hn.le).trans hmass
  · intro σ hσ
    have ht := (div_lt_iff₀ hn).mp (hmass.trans_lt hσ)
    exact (lt_div_iff₀ (sq_pos_of_pos pi_pos)).mpr (by linarith only [ht])

end
end LinIsing.UISDC.Negative
