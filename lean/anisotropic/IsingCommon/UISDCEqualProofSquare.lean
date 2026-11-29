import IsingCommon.ISOLatticeShells
import IsingCommon.UISDCEqualProofSigned
import Mathlib.Algebra.BigOperators.Fin

/-! UISDC 1450–1456. Four disjoint half-open sides implement the four or eight symmetry-orbit multiplicities on the actual integer lattice. Pin-specific declaration provenance is recorded in workers/A2/reuse-declarations.tsv. -/


/- BoundaryJets.PositiveEdge.SquareShellSum -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 800000


abbrev radiusShell := ISO.siteShell

theorem mem_radiusShell (R : ℕ) (p : ℤ × ℤ) :
    p ∈ radiusShell R ↔ ISO.siteRadius p = R := ISO.mem_site_shell p R

theorem latticeRadius_cast (p : ℤ × ℤ) :
    (ISO.siteRadius p : ℤ) = max |p.1| |p.2| := by
  simp only [ISO.siteRadius, Nat.cast_max, Int.natCast_natAbs]


def squareSidePoint (A : ℕ) (i : Fin 4) (t : ℤ) : ℤ × ℤ :=
  match i.val with
  | 0 => ((A : ℤ),t)
  | 1 => (-t,(A : ℤ))
  | 2 => (-(A : ℤ),-t)
  | _ => (t,-(A : ℤ))

theorem squareSidePoint_mem {A : ℕ} (_hA : 0<A) (i : Fin 4) {t : ℤ}
    (ht : t∈Finset.Ico (-(A : ℤ)) A) : squareSidePoint A i t∈radiusShell A := by
  rw [mem_radiusShell]
  have ht' := Finset.mem_Ico.mp ht
  apply Int.ofNat_inj.mp
  rw [latticeRadius_cast]
  have hb : |t|≤(A : ℤ) := abs_le.mpr ⟨ht'.1,ht'.2.le⟩
  fin_cases i <;> simp [squareSidePoint,abs_neg,abs_of_nonneg (Int.natCast_nonneg A),
    max_eq_left hb,max_eq_right hb]

theorem squareSidePoint_inj {A : ℕ} (hA : 0<A) {i j : Fin 4} {s t : ℤ}
    (hs : s∈Finset.Ico (-(A : ℤ)) A) (ht : t∈Finset.Ico (-(A : ℤ)) A)
    (he : squareSidePoint A i s=squareSidePoint A j t) : i=j ∧ s=t := by
  have hs' := Finset.mem_Ico.mp hs
  have ht' := Finset.mem_Ico.mp ht
  fin_cases i <;> fin_cases j <;>
    simp [squareSidePoint,Prod.mk.injEq] at he ⊢ <;> omega

theorem squareSidePoint_surj {A : ℕ} (hA : 0<A) {p : ℤ × ℤ}
    (hp : p∈radiusShell A) :
    ∃i : Fin 4,∃t∈Finset.Ico (-(A : ℤ)) A,squareSidePoint A i t=p := by
  rcases p with ⟨x,y⟩
  have hm : max |x| |y|=(A : ℤ) := by
    rw [mem_radiusShell] at hp
    exact (latticeRadius_cast (x,y)).symm.trans (congrArg (fun n : ℕ => (n : ℤ)) hp)
  have hxb := abs_le.mp ((le_max_left |x| |y|).trans_eq hm)
  have hyb := abs_le.mp ((le_max_right |x| |y|).trans_eq hm)
  have hcases : (x=(A : ℤ) ∧ y<(A : ℤ)) ∨
      (y=(A : ℤ) ∧ -(A : ℤ)<x) ∨
      (x=-(A : ℤ) ∧ -(A : ℤ)<y) ∨
      (y=-(A : ℤ) ∧ x<(A : ℤ)) := by
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hx,abs_of_nonneg hy] at hm
      omega
    · rw [abs_of_nonneg hx,abs_of_neg hy] at hm
      omega
    · rw [abs_of_neg hx,abs_of_nonneg hy] at hm
      omega
    · rw [abs_of_neg hx,abs_of_neg hy] at hm
      omega
  rcases hcases with ⟨hx,hy⟩ | ⟨hy,hx⟩ | ⟨hx,hy⟩ | ⟨hy,hx⟩
  · refine ⟨0,y,Finset.mem_Ico.mpr ⟨by omega,hy⟩,?_⟩
    simp [squareSidePoint,hx]
  · refine ⟨1,-x,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    simp [squareSidePoint,hy]
  · refine ⟨2,-y,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    simp [squareSidePoint,hx]
  · refine ⟨3,x,Finset.mem_Ico.mpr ⟨by omega,hx⟩,?_⟩
    simp [squareSidePoint,hy]

theorem squareSidePoint_sector {A : ℕ} (i : Fin 4) {t : ℤ}
    (ht : t∈Finset.Ico (-(A : ℤ)) A) :
    min (squareSidePoint A i t).1.natAbs (squareSidePoint A i t).2.natAbs=t.natAbs := by
  have ht' := Finset.mem_Ico.mp ht
  have hn : t.natAbs≤A := by
    have hb : |t|≤(A : ℤ) := abs_le.mpr ⟨ht'.1,ht'.2.le⟩
    rw [← Int.natCast_natAbs] at hb
    exact_mod_cast hb
  fin_cases i <;> simp [squareSidePoint,Nat.min_eq_left hn,Nat.min_eq_right hn]

theorem literal_shell_four_sides {A : ℕ} (hA : 0<A) (f : ℕ→ℂ) :
    (∑p∈radiusShell A,f (min p.1.natAbs p.2.natAbs))=
      4*∑t∈Finset.Ico (-(A : ℤ)) A,f t.natAbs := by
  have hb : (∑q∈(Finset.univ : Finset (Fin 4)) ×ˢ Finset.Ico (-(A : ℤ)) A,
      f (min (squareSidePoint A q.1 q.2).1.natAbs (squareSidePoint A q.1 q.2).2.natAbs))=
      ∑p∈radiusShell A,f (min p.1.natAbs p.2.natAbs) := by
    apply Finset.sum_bij (fun q _ => squareSidePoint A q.1 q.2)
    · intro q hq
      exact squareSidePoint_mem hA q.1 (Finset.mem_product.mp hq).2
    · intro q hq q' hq' he
      obtain ⟨hi,ht⟩ := squareSidePoint_inj hA (Finset.mem_product.mp hq).2
        (Finset.mem_product.mp hq').2 he
      exact Prod.ext hi ht
    · intro p hp
      obtain ⟨i,t,ht,he⟩ := squareSidePoint_surj hA hp
      exact ⟨(i,t),Finset.mem_product.mpr ⟨Finset.mem_univ _,ht⟩,he⟩
    · intro _ _
      rfl
  rw [← hb,Finset.sum_product]
  have he (i : Fin 4) : (∑t∈Finset.Ico (-(A : ℤ)) A,
      f (min (squareSidePoint A i t).1.natAbs (squareSidePoint A i t).2.natAbs))=
      ∑t∈Finset.Ico (-(A : ℤ)) A,f t.natAbs := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [squareSidePoint_sector i ht]
  simp_rw [he]
  simp

def halfIntervalPoint (i : Fin 2) (n : ℕ) : ℤ :=
  if i.val=0 then (n : ℤ) else -((n : ℤ)+1)

theorem symmetric_integer_natAbs_sum (A : ℕ) (f : ℕ→ℂ) :
    (∑t∈Finset.Ico (-(A : ℤ)) A,f t.natAbs)=
      2*(∑n∈Finset.range A,f n)+f A-f 0 := by
  have hb : (∑q∈(Finset.univ : Finset (Fin 2)) ×ˢ Finset.range A,
      f (halfIntervalPoint q.1 q.2).natAbs)=
      ∑t∈Finset.Ico (-(A : ℤ)) A,f t.natAbs := by
    apply Finset.sum_bij (fun q _ => halfIntervalPoint q.1 q.2)
    · rintro ⟨i,n⟩ hq
      have hn := Finset.mem_range.mp (Finset.mem_product.mp hq).2
      fin_cases i <;> simp [halfIntervalPoint] <;> omega
    · rintro ⟨i,n⟩ hq ⟨j,m⟩ hq' he
      have hn := Finset.mem_range.mp (Finset.mem_product.mp hq).2
      have hm := Finset.mem_range.mp (Finset.mem_product.mp hq').2
      fin_cases i <;> fin_cases j <;>
        simp [halfIntervalPoint,Prod.mk.injEq] at he ⊢ <;> omega
    · intro t ht
      have ht' := Finset.mem_Ico.mp ht
      by_cases hpos : 0≤t
      · refine ⟨(0,t.toNat),Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr (by omega)⟩,?_⟩
        change (t.toNat : ℤ)=t
        exact Int.toNat_of_nonneg hpos
      · refine ⟨(1,(-t-1).toNat),Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr (by omega)⟩,?_⟩
        simp only [halfIntervalPoint,Fin.val_one,one_ne_zero,↓reduceIte]
        omega
    · intro _ _
      rfl
  rw [← hb,Finset.sum_product,Fin.sum_univ_two]
  have hn (n : ℕ) : (halfIntervalPoint 1 n).natAbs=n+1 := by
    change (-((n : ℤ)+1)).natAbs=n+1
    rw [Int.natAbs_neg,show (n : ℤ)+1=((n+1 : ℕ) : ℤ) by simp,Int.natAbs_natCast]
  have hz (n : ℕ) : (halfIntervalPoint 0 n).natAbs=n := by
    change (n : ℤ).natAbs=n
    exact Int.natAbs_natCast n
  simp_rw [hn,hz]
  have hh := Finset.sum_range_succ' f A
  rw [Finset.sum_range_succ] at hh
  linear_combination -hh

/-- Both endpoints have weight one half; every intermediate point has
weight one. The radius is literal and strictly positive in the identity. -/
def primedSegmentSum (A : ℕ) (f : ℕ→ℂ) : ℂ :=
  ∑B∈Finset.range (A+1),(if B=0 ∨ B=A then (1/2 : ℂ) else 1)*f B

theorem primedSegmentSum_eq {A : ℕ} (hA : 0<A) (f : ℕ→ℂ) :
    primedSegmentSum A f=(∑B∈Finset.range A,f B)-f 0/2+f A/2 := by
  unfold primedSegmentSum
  rw [Finset.sum_range_succ]
  have he : (∑B∈Finset.range A,(if B=0 ∨ B=A then (1/2 : ℂ) else 1)*f B)=
      (∑B∈Finset.range A,f B)-(∑B∈Finset.range A,if B=0 then f 0/2 else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro B hB
    have hBA : B≠A := ne_of_lt (Finset.mem_range.mp hB)
    by_cases hB0 : B=0
    · simp [hB0]
      ring
    · simp [hB0,hBA]
  rw [he]
  simp [hA.ne',hA]
  ring

theorem literal_shell_sector_sum {A : ℕ} (hA : 0<A) (f : ℕ→ℂ) :
    (∑p∈radiusShell A,f (min p.1.natAbs p.2.natAbs))=8*primedSegmentSum A f := by
  rw [literal_shell_four_sides hA f,symmetric_integer_natAbs_sum,primedSegmentSum_eq hA f]
  ring

end
end LinIsing.UISDC.EqualRatio

namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Set Filter
open scoped BigOperators

def signedSector (negative : Bool) (n A : ℕ) (E : ℂ) : ℂ :=
  primedSegmentSum A fun B => Angular.kernelSign negative ^ B * ISO.siteCoefficient n A B E

theorem site_eq_sector {E : ℂ} (hE : E ∈ ISO.slitEnergySet) (n : ℕ) (p : ISO.Site) :
    ISO.siteCoefficient n p.1.natAbs p.2 E =
      ISO.siteCoefficient n (ISO.siteRadius p) (ISO.siteSmallCoordinate p) E := by
  rw [ISO.site_abs_second n p.1.natAbs p.2]
  rcases le_total p.2.natAbs p.1.natAbs with h | h
  · simp [ISO.siteRadius, ISO.siteSmallCoordinate, max_eq_left h, min_eq_right h]
  · simpa only [ISO.siteRadius, ISO.siteSmallCoordinate, max_eq_right h, min_eq_left h] using
      ISO.physical_site_interchange n p.1.natAbs p.2.natAbs hE

theorem character_radius_sector (negative : Bool) (p : ISO.Site) :
    Angular.kernelSign negative ^ (p.1 + p.2) =
      Angular.kernelSign negative ^ ISO.siteRadius p *
      Angular.kernelSign negative ^ ISO.siteSmallCoordinate p := by
  let σ := momentumCharacter negative
  have hs : ISO.signValue σ ≠ 0 := by cases σ <;> norm_num [ISO.signValue]
  rw [← momentumCharacter_value, zpow_add₀ hs, ISO.sign_zpow_abs, ISO.sign_zpow_abs, ← pow_add, ← pow_add]
  have hadd : p.1.natAbs + p.2.natAbs = ISO.siteRadius p + ISO.siteSmallCoordinate p := by
    dsimp [ISO.siteRadius, ISO.siteSmallCoordinate]
    omega
  rw [hadd]

theorem literal_signed_site_shell {E : ℂ} (hE : E ∈ ISO.slitEnergySet)
    (negative : Bool) (n : ℕ) {A : ℕ} (hA : 0 < A) :
    (∑ p ∈ ISO.siteShell A, Angular.kernelSign negative ^ (p.1+p.2) *
      ISO.siteCoefficient n p.1.natAbs p.2 E) =
      8 * Angular.kernelSign negative ^ A * signedSector negative n A E := by
  let f := fun B : ℕ => Angular.kernelSign negative ^ B * ISO.siteCoefficient n A B E
  calc
    _ = Angular.kernelSign negative ^ A *
        (∑ p ∈ ISO.siteShell A, f (min p.1.natAbs p.2.natAbs)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [character_radius_sector, site_eq_sector hE, (ISO.mem_site_shell p _).mp hp]
      exact mul_assoc _ _ _
    _ = _ := by rw [literal_shell_sector_sum hA f]; unfold signedSector; ring

theorem all_signed_square_shells {E : ℂ} (hE : E ∈ ISO.slitEnergySet)
    (negative : Bool) {n : ℕ} (hn : 0 < n) :
    HasSum (fun a : ℕ => 8 * Angular.kernelSign negative ^ (a+1) *
      signedSector negative n (a+1) E)
      (Angular.signedIsotropicCoefficient n negative E - ISO.siteCoefficient n 0 0 E) := by
  let f := fun p : ISO.Site =>
    Angular.kernelSign negative ^ (p.1+p.2) * ISO.siteCoefficient n p.1.natAbs p.2 E
  have hsum : HasSum f (Angular.signedIsotropicCoefficient n negative E) :=
    signed_fourier_lattice hE hn negative
  have hfiber (A : ℕ) :
      (∑' p : ISO.siteRadius ⁻¹' {A}, f p) = ∑ p ∈ ISO.siteShell A, f p := by
    have heq : ISO.siteRadius ⁻¹' {A} = (ISO.siteShell A : Set ISO.Site) := by
      ext p
      exact (ISO.mem_site_shell p _).symm
    rw [heq]
    exact Finset.tsum_subtype' (ISO.siteShell A) f
  have h := hsum.tsum_fiberwise ISO.siteRadius
  simp_rw [hfiber] at h
  have hz : ISO.siteShell 0 = {(0,0)} := by
    ext p
    rw [ISO.mem_site_shell, Finset.mem_singleton]
    rcases p with ⟨x,y⟩
    simp [ISO.siteRadius, Prod.ext_iff]
  have hzsum : (∑ p ∈ ISO.siteShell 0, f p) = ISO.siteCoefficient n 0 0 E := by
    rw [hz]
    simp [f]
  have htail := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one, hzsum] at htail
  apply htail.congr_fun
  intro a
  exact (literal_signed_site_shell hE negative n (Nat.zero_lt_succ a)).symm

end
end LinIsing.UISDC.EqualRatio
