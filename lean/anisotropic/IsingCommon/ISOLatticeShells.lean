import IsingCommon.ISOEnergyAnalytic
import Mathlib.Analysis.PSeries

/-! The original integer square shells have exactly 8A sites for A>0.
The strict cutoff N>2j+4 makes every m≤j summable in both shell radius
and particle number, uniformly in the point of the energy collar. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter
open scoped BigOperators Topology

def siteRadius (q : Site) : ℕ := max q.1.natAbs q.2.natAbs
def siteSmallCoordinate (q : Site) : ℕ := min q.1.natAbs q.2.natAbs
def siteShell : ℕ → Finset Site
  | 0 => box 0
  | k+1 => box (k+1) \ box k

theorem mem_site_box (q : Site) (A : ℕ) : q∈box A ↔ siteRadius q≤A := by
  have hi (a : ℤ) : (-(A:ℤ)≤a ∧ a≤(A:ℤ)) ↔ a.natAbs≤A := by
    rw [←abs_le,Int.abs_eq_natAbs]; exact_mod_cast Iff.rfl
  simp only [box,Finset.mem_product,Finset.mem_Icc,siteRadius,max_le_iff,hi]

theorem site_box_card (A : ℕ) : (box A).card=(2*A+1)^2 := by
  rw [box,Finset.card_product,Int.card_Icc]
  have h : ((A:ℤ)+1-(-(A:ℤ))).toNat=2*A+1 := by omega
  rw [h,pow_two]

theorem mem_site_shell (q : Site) (A : ℕ) : q∈siteShell A ↔ siteRadius q=A := by
  cases A with
  | zero => simp [siteShell,mem_site_box]
  | succ A => simp only [siteShell,Finset.mem_sdiff,mem_site_box]; omega

theorem site_shell_card_succ (A : ℕ) : (siteShell (A+1)).card=8*(A+1) := by
  have hs : box A⊆box (A+1) := fun q h => (mem_site_box q _).mpr (((mem_site_box q _).mp h).trans (Nat.le_succ _))
  have h := Finset.card_sdiff_add_card_eq_card hs
  rw [site_box_card,site_box_card] at h
  change (box (A+1) \ box A).card=_
  nlinarith

theorem site_shell_radius_factor {j m n : ℕ} (hm : m≤j) (hn : 2*j+4<n) (A : ℕ) :
    (1+(A:ℝ))^((m:ℝ)-(n:ℝ)/2) ≤ (1+(A:ℝ))^(-(5/2:ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hnm : 2*m+5≤n := by omega
  exact_mod_cast (show (m:ℝ)-(n:ℝ)/2≤ -(5/2:ℝ) by
    have hh : (2:ℝ)*m+5≤n := by exact_mod_cast hnm
    linarith)

theorem shell_weight_summable : Summable (fun q : Site => (1+(siteRadius q:ℝ))^(-(5/2:ℝ))) := by
  let s := fun A : ℕ => (↑(siteShell A):Set Site)
  have hup (q : Site) : ∃! A, q∈s A := ⟨siteRadius q,(mem_site_shell q _).mpr rfl,fun A h => ((mem_site_shell q A).mp h).symm⟩
  apply (summable_partition (s:=s) (f:=fun q : Site => (1+(siteRadius q:ℝ))^(-(5/2:ℝ))) (fun _ => by positivity) hup).mpr
  let _ (A : ℕ) : Fintype (s A) := (siteShell A).fintypeCoeSort
  refine ⟨fun A => (hasSum_fintype _).summable,?_⟩
  have hsum (A : ℕ) : (∑' q : s A, (1+(siteRadius q.val:ℝ))^(-(5/2:ℝ))) =
      ((siteShell A).card:ℝ)*(1+(A:ℝ))^(-(5/2:ℝ)) := by
    have he (q : s A) : siteRadius (q:Site)=A := (mem_site_shell _ _).mp q.property
    simp only [tsum_fintype,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    congr 2; exact Fintype.card_coe (siteShell A)
  have hh : Summable (fun A : ℕ => ((A+1:ℕ):ℝ)^(-(3/2:ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ)< -1)).comp_injective Nat.succ_injective
  have hh' : Summable (fun A : ℕ => 8*(1+(A:ℝ))^(-(3/2:ℝ))) := (hh.mul_left 8).congr
    (fun A => by simp only [Nat.cast_add,Nat.cast_one,add_comm])
  apply hh'.of_nonneg_of_le
  · intro A; rw [hsum]; positivity
  intro A; rw [hsum]
  have hc : ((siteShell A).card:ℝ)≤8*(1+(A:ℝ)) := by
    cases A with
    | zero => norm_num [siteShell,site_box_card]
    | succ A => rw [site_shell_card_succ]; push_cast; linarith
  apply (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by positivity) _)).trans
  apply le_of_eq
  rw [mul_assoc,←Real.rpow_one_add' (by positivity : 0≤1+(A:ℝ)) (by norm_num : 1+ -(5/2:ℝ)≠0)]
  norm_num

def siteParticleMajorant (C : ℝ) (n : ℕ) : ℝ := C^n*(n:ℝ)^(3*(n:ℝ)/4)/(n.factorial:ℝ)
def tailLatticeMajorant (p : Phase) (C : ℝ) (i : ℕ × Site) : ℝ :=
  siteParticleMajorant C (particleNumber p i.1)*(1+(siteRadius i.2:ℝ))^(-(5/2:ℝ))

theorem site_particle_majorant_summable (p : Phase) (C : ℝ) : Summable (fun i => siteParticleMajorant C (particleNumber p i)) := by
  apply ((particle_majorant_summable C).comp_injective (physical_phase_order_injective p)).congr
  intro i
  let n := particleNumber p i
  change (C*(n:ℝ)^(3/4:ℝ))^n/(n.factorial:ℝ)=siteParticleMajorant C n
  rw [siteParticleMajorant,mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  congr 3; ring

theorem tail_lattice_majorant_summable (p : Phase) {C : ℝ} (hC : 0≤C) : Summable (tailLatticeMajorant p C) := by
  exact (site_particle_majorant_summable p C).mul_of_nonneg shell_weight_summable
    (fun i => by dsimp [siteParticleMajorant]; positivity) (fun i => by positivity)

end
end LinIsing.ISO
