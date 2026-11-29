import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Prime.Infinite

/-! In each open edge the literal odd-prime angle grid has shrinking mesh. -/
noncomputable section
namespace LinIsing.UISDC.RegularFace
open Set Real Filter
open scoped Topology

theorem prime_phase_mesh {a ε : ℝ} (ha : a∈Ioo (-1:ℝ) 1) (hε : 0<ε) (N : ℕ) :
    ∃ q k : ℕ,N<q ∧ q.Prime ∧ Odd q ∧ 1≤k ∧ k≤(q-1)/2 ∧
      |Real.cos (2*π*(k:ℝ)/q)-a|<ε := by
  let t := arccos a/(2*π)
  have hc : 0<2*π := by positivity
  have ht : 0<t := div_pos (arccos_pos.mpr ha.2) hc
  have hhalf : t < 1/2 := (div_lt_iff₀ hc).mpr (by linarith [arccos_lt_pi.mpr ha.1])
  obtain ⟨M,hM⟩ := exists_nat_gt (max (1/t) (2*π/ε))
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (max (N+3) M)
  have hq₃ : 2<q := by omega
  have hMq : (M:ℝ)≤q := by exact_mod_cast (show M≤q by omega)
  have hp : 0<(q:ℝ) := by positivity
  have ht' : 1<(q:ℝ)*t := (div_lt_iff₀ ht).mp ((le_max_left _ _).trans_lt (hM.trans_le hMq))
  have hgap : 2*π/(q:ℝ)<ε := (div_lt_iff₀ hp).mpr (by
    have h := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt (hM.trans_le hMq))
    linarith)
  let k := ⌊(q:ℝ)*t⌋₊
  have hk₀ : 1≤k := Nat.le_floor (by simpa using ht'.le)
  have hlow : (k:ℝ)≤(q:ℝ)*t := Nat.floor_le (by positivity)
  have hhigh : (q:ℝ)*t < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hkq : 2*k<q := by
    exact_mod_cast (show 2*(k:ℝ)<(q:ℝ) by nlinarith [mul_lt_mul_of_pos_left hhalf hp])
  refine ⟨q,k,by omega,hprime,hprime.odd_of_ne_two (by omega),hk₀,by omega,?_⟩
  rw [←cos_arccos ha.1.le ha.2.le]
  apply lt_of_le_of_lt (abs_cos_sub_cos_le _ _)
  have H : arccos a-2*π*(k:ℝ)/q=((q:ℝ)*t-k)*(2*π/(q:ℝ)) := by
    dsimp [t]
    field_simp
  rw [abs_sub_comm,H,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hlow) (div_pos hc hp).le)]
  exact (by nlinarith [mul_lt_mul_of_pos_right (show (q:ℝ)*t-k<1 by linarith) (div_pos hc hp)] : ((q:ℝ)*t-k)*(2*π/(q:ℝ))<2*π/(q:ℝ)).trans hgap
end LinIsing.UISDC.RegularFace
