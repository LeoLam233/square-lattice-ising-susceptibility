import TableLine
import TableCoefficients
import AppB

/-!
Direct complex interpretation of the finite table, for the supplied 2044
integer data. No identification between those data and Taylor coefficients
of a thermodynamic limit is made by this numerical lemma.
-/
namespace AppendixB.Semantics

theorem exact_complex_table : a0=1 ∧ ∃ t : List ℕ, transformed 2043 a2043 a2042 t ∧
    comparison t 23 1060054454 605595195 1060054557 605595132 ∧
    comparison t 25 1060054423 605595188 1060054565 605595135 ∧
    comparison t 27 1060054394 605595165 1060054577 605595141 := by
  obtain ⟨h0,t,ht,h1,h2,h3⟩ := AppendixB.exact_table
  have h:=transformed_of_check ht
  exact ⟨h0,t,h,comparison_of_line h.1 (by decide) h1,
    comparison_of_line h.1 (by decide) h2,comparison_of_line h.1 (by decide) h3⟩

end AppendixB.Semantics
