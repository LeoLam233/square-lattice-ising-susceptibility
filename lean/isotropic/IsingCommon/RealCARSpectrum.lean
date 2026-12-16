import IsingCommon.RealCARSectors
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Spectrum read off by a finite trace identity

T may be a transfer, a translation, or the global parity. The spectrum
on every occupation sector is obtained from its conjugation action.
-/
namespace LinIsing.UISDC.RealSpin.CAR
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {ι Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable {X : ι → Op Ω} {T : Op Ω} {r : ι → ℂ} {l s : List ι}

theorem System.sub_vac (h : System X) (hs : ∀ i ∈ s, i ∈ l) :
    vacuum X s * vacuum X l = vacuum X l := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [vacuum_cons, mul_assoc, ih (fun j hj => hs j (by simp [hj]))]
    have e := congrArg (fun z => z * vacuum X l) (h.localCAR i)
    simpa only [block, add_mul, mul_assoc, h.kill (hs i (by simp)), mul_zero, add_zero,
      one_mul] using e

theorem System.tr_sector (h : System X) (hs : List.Sublist s l) (hl : l.Nodup)
    (hd : Fintype.card Ω = 2 ^ l.length) :
    (sector X (vacuum X l) s).trace = 1 := by
  rw [sector, Matrix.trace_mul_comm, ← mul_assoc, h.first_full (hl.sublist hs),
    h.sub_vac (fun _ hi => hs.subset hi), h.unit_tr hl hd]

structure Action (T : Op Ω) (X : ι → Op Ω) (r : ι → ℂ) : Prop where
  commuting : ∀ i, T * block X i = block X i * T
  raise : ∀ i, T * (X i)ᴴ = r i • ((X i)ᴴ * T)

theorem action_mk (h : ∀ i, T * (X i)ᴴ = r i • ((X i)ᴴ * T))
    (h' : ∀ i, r i • (T * X i) = X i * T) (hr : ∀ i, r i ≠ 0) : Action T X r := by
  refine ⟨?_,h⟩
  intro i
  apply smul_right_injective _ (hr i)
  dsimp only
  rw [block, ← mul_assoc, ← smul_mul_assoc, h', mul_assoc, h, mul_smul_comm, mul_assoc]

namespace Action
variable (ht : Action T X r)
include ht

theorem vacuum_eq (h : System X) (hl : l.Nodup) (hd : Fintype.card Ω = 2 ^ l.length) :
    T * vacuum X l = (vacuum X l * T).trace • vacuum X l := by
  have e : T * vacuum X l = vacuum X l * T := word_commute _ (fun i _ => ht.commuting i)
  have f := rank_one_sandwich (h.vac_idem hl) (h.unit_tr hl hd) T
  rw [mul_assoc, e, ← mul_assoc, h.vac_idem hl] at f
  exact e.trans f

theorem raise_word (s : List ι) :
    T * (word X s)ᴴ = (s.map r).prod • ((word X s)ᴴ * T) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [word_cons, Matrix.conjTranspose_mul, ← mul_assoc, ih, smul_mul_assoc, mul_assoc,
      ht.raise, mul_smul_comm, smul_smul, List.map_cons, List.prod_cons, mul_assoc,
      mul_comm (s.map r).prod]

theorem eigen (h : System X) (hl : l.Nodup) (hd : Fintype.card Ω = 2 ^ l.length)
    (s : List ι) :
    T * sector X (vacuum X l) s =
      ((vacuum X l * T).trace * (s.map r).prod) • sector X (vacuum X l) s := by
  unfold sector
  rw [← mul_assoc, ← mul_assoc, ht.raise_word, smul_mul_assoc, mul_assoc,
    ht.vacuum_eq h hl hd, mul_smul_comm, smul_smul, smul_mul_assoc,
    mul_comm (s.map r).prod]

theorem spectral_sum (h : System X) (hl : l.Nodup) (hd : Fintype.card Ω = 2 ^ l.length) :
    T = (l.sublists'.map fun s =>
      ((vacuum X l * T).trace * (s.map r).prod) • sector X (vacuum X l) s).sum := by
  conv => lhs; rw [← mul_one T, ← h.resolution hl, ← List.sum_map_mul_left]
  simp only [ht.eigen h hl hd]

end Action

theorem expansion (r : ι → ℂ) (l : List ι) :
    (l.sublists'.map fun s => (s.map r).prod).sum = (l.map fun i => 1 + r i).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.sublists'_cons, List.map_append, List.sum_append, List.map_map]
    simp only [Function.comp_def, List.map_cons, List.prod_cons, List.sum_map_mul_left, ih, add_mul,
      one_mul]

theorem Action.trace (ht : Action T X r) (h : System X) (hl : l.Nodup)
    (hd : Fintype.card Ω = 2 ^ l.length) :
    T.trace = (vacuum X l * T).trace * (l.map fun i => 1 + r i).prod := by
  conv => lhs; rw [ht.spectral_sum h hl hd, Matrix.trace_list_sum]
  rw [List.map_map, ← expansion, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  simp only [Function.comp_apply, Matrix.trace_smul,
    h.tr_sector (List.mem_sublists'.mp hs) hl hd, smul_eq_mul, mul_one]

theorem Action.product (ht : Action T X r) (h : System X) (hl : l.Nodup)
    (hd : Fintype.card Ω = 2 ^ l.length) (Z : Op Ω) :
    (vacuum X l * (Z * T)).trace =
      (vacuum X l * Z).trace * (vacuum X l * T).trace := by
  rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ht.vacuum_eq h hl hd, smul_mul_assoc,
    Matrix.trace_smul, smul_eq_mul, mul_comm]

theorem Action.scale {U : Op Ω} (ht : Action T X r) (hu : Action U X (fun i => (r i)⁻¹))
    (h : System X) (hl : l.Nodup) (hd : Fintype.card Ω = 2 ^ l.length)
    (he : U * T = 1) (he' : T.trace = U.trace)
    (hr : ∀ i, r i ≠ 0) (hr' : ∀ i, 1 + r i ≠ 0) :
    (vacuum X l * T).trace ^ 2 * (l.map r).prod = 1 := by
  have p : (vacuum X l * U).trace * (vacuum X l * T).trace = 1 := by
    rw [← ht.product h hl hd, he, mul_one, h.unit_tr hl hd]
  have n : (l.map fun i => 1 + r i).prod ≠ 0 := by
    clear hd hl p
    induction l with
    | nil => simp
    | cons i l ih => exact mul_ne_zero (hr' i) ih
  have q : (l.map fun i => 1 + (r i)⁻¹).prod * (l.map r).prod =
      (l.map fun i => 1 + r i).prod := by
    rw [← List.prod_map_mul]
    simp only [add_mul, one_mul, inv_mul_cancel₀ (hr _), add_comm]
  rw [ht.trace h hl hd, hu.trace h hl hd] at he'
  have k := congrArg (fun z => z * (l.map r).prod) he'
  rw [mul_assoc (vacuum X l * U).trace, q, mul_right_comm] at k
  have t := mul_right_cancel₀ n k
  rw [sq, mul_assoc, t, mul_comm, p]

end
end LinIsing.UISDC.RealSpin.CAR
