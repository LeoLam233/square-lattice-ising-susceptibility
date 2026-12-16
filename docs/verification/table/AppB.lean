import AppB.Block2043
import AppB.Quick23
import AppB.Quick25
import AppB.Quick27
namespace AppendixB
/-- The tabulated OEIS inputs, the exact transformed sequence and all twelve rounded entries. -/
theorem exact_table : a0 = 1 ∧ ∃ t : List Nat, transform 2043 a2043 a2042 t ∧
    line 23 1060054454 605595195 1060054557 605595132 t ∧
    line 25 1060054423 605595188 1060054565 605595135 t ∧
    line 27 1060054394 605595165 1060054577 605595141 t :=
  ⟨rfl,b2043,cert2043,quick23,quick25,quick27⟩
end AppendixB
