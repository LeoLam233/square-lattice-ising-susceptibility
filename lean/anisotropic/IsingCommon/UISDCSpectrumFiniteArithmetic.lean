import IsingCommon.UISDCSpectrumAdjacentFinite

open Set Filter

namespace LinIsing.UISDC.SpectralDisplacement

theorem odd_multiples_frequent {q : ℕ} (hprime : q.Prime) (hodd : Odd q) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ q ∣ n := by
  rw [Filter.frequently_atTop]
  intro n
  let m := 2 * n + 1
  have hm : Odd m := ⟨n, rfl⟩
  refine ⟨q * m, ?_, hodd.mul hm, dvd_mul_right _ _⟩
  calc n ≤ m := by dsimp [m]; omega
       _ ≤ q * m := Nat.le_mul_of_pos_left m hprime.pos

end LinIsing.UISDC.SpectralDisplacement
