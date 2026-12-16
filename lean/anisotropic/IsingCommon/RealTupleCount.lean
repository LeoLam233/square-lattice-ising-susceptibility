import IsingCommon.RealAllWidths
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Sort

/-! Sorted subsets versus unrestricted tuples. The factorial follows
from the exact fiber size, even for zero particles or too many particles. -/
namespace LinIsing.UISDC.RealSpin.Particles
noncomputable section
open Spin
open scoped BigOperators
variable {n d : ℕ}

def sector (n d : ℕ) := (lists n).filter (fun t => t.length=d)

theorem sector_mem {t : List (Fin n)} :
    t ∈ sector n d ↔ t.Sublist (List.finRange n) ∧ t.length=d := by
  rw [sector,Finset.mem_filter,lists,List.mem_toFinset,List.mem_sublists']

theorem sector_nd {t : List (Fin n)} (ht : t ∈ sector n d) : t.Nodup :=
  (List.nodup_finRange _).sublist (sector_mem.mp ht).1

theorem sector_unique {u t : List (Fin n)} (hu : u ∈ sector n d) (ht : t ∈ sector n d)
    (hp : u.Perm t) : u=t := by
  have a : (List.finRange n).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.mpr fun _ _ h => le_of_lt h
  exact hp.eq_of_pairwise' (a.sublist (sector_mem.mp hu).1) (a.sublist (sector_mem.mp ht).1)

theorem sector_exists {u : List (Fin n)} (hu : u.Nodup) (e : u.length=d) :
    ∃ t ∈ sector n d,u.Perm t := by
  let t := (List.finRange n).filter (fun i => decide (i ∈ u))
  have ht : t.Sublist (List.finRange n) := List.filter_sublist
  have hp : u.Perm t := by
    rw [List.perm_ext_iff_of_nodup hu ((List.nodup_finRange _).sublist ht)]
    simp [t,List.mem_finRange]
  exact ⟨t,sector_mem.mpr ⟨ht,hp.length_eq.symm.trans e⟩,hp⟩

theorem fiber_card {t : List (Fin n)} (ht : t ∈ sector n d) :
    (Finset.univ.filter (fun i : Fin d → Fin n => (List.ofFn i).Perm t)).card =
      d.factorial := by
  have a : t.permutations.toFinset.card = d.factorial := by
    rw [List.toFinset_card_of_nodup (List.nodup_permutations t (sector_nd ht)),
      List.length_permutations,(sector_mem.mp ht).2]
  rw [←a]
  refine Finset.card_bij (fun i _ => List.ofFn i) ?_ ?_ ?_
  · exact fun i hi => List.mem_toFinset.mpr (List.mem_permutations.mpr (Finset.mem_filter.mp hi).2)
  · exact fun _ _ _ _ e => List.ofFn_injective e
  · intro u hu
    have h := List.mem_permutations.mp (List.mem_toFinset.mp hu)
    have e := h.length_eq.trans (sector_mem.mp ht).2
    subst d
    exact ⟨u.get, Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [List.ofFn_get]⟩,
      List.ofFn_get u⟩

theorem tuple_sector (Y : List (Fin n) → ℝ) (d : ℕ)
    (perm : ∀ u t,u.Perm t → Y u = Y t)
    (diag : ∀ u,¬u.Nodup → Y u = 0) :
    ∑ t ∈ sector n d,Y t = (∑ i : Fin d → Fin n,Y (List.ofFn i)) / d.factorial := by
  have k (u : List (Fin n)) (e : u.length = d) :
      Y u = ∑ t ∈ sector n d,if u.Perm t then Y t else 0 := by
    by_cases hu : u.Nodup
    · obtain ⟨t,ht,hp⟩ := sector_exists hu e
      rw [Finset.sum_eq_single_of_mem t ht,ite_eq_left hp,perm _ _ hp]
      exact fun v hv ne => ite_eq_right (fun h => ne (sector_unique hv ht (h.symm.trans hp)))
    · rw [diag _ hu]
      exact (Finset.sum_eq_zero fun t ht => ite_eq_right (fun h => hu (h.symm.nodup (sector_nd ht)))).symm
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'),Finset.sum_mul]
  conv_rhs =>
    enter [2,i]
    rw [k _ List.length_ofFn]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.sum_filter,Finset.sum_const,fiber_card ht,nsmul_eq_mul,mul_comm]

end
end LinIsing.UISDC.RealSpin.Particles
