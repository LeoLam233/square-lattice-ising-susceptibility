import AppB.Window
namespace AppendixB
theorem sampleBase : samples 0 [] = ((1,0),[]) := rfl

/-- Memoization lemma: the preceding prefix is used, never assumed. -/
theorem sampleStep (m t : Nat) (ts : List Nat) (u : Pair) (ys : List Pair)
    (h : samples m ts = (u,ys)) (z r : Pair) (hz : twist u = z)
    (hr : scale (Int.ofNat (t*falling (m+1)*8^(2043-(m+1)))) z = r) :
    samples (m+1) (t::ts) = (z,r::ys) := by
  rw [samples, Nat.add_sub_cancel, h]
  change (twist u,scale (Int.ofNat (t*falling (m+1)*8^(2043-(m+1)))) (twist u)::ys) = _
  rw [hz,hr]

end AppendixB

