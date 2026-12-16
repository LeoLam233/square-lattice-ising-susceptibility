/-! Short manuscript Appendix B, exact finite comparison.
The public data file supplies nonnegative a[j] = [v^j] X(v).
At order m, l = [a[m],a[m−2],...] ending at 1 or 2; the constant term is not used.
The accumulator holds the even- and odd-index contributions p,q separately.
b = binomial m i, c = binomial m (i+1), so the final comparison is
  m*t = Σ (-1)^i binomial(m,i) (m−2i) a[m−2i].
Thus t = 2^m b_m. The full predicate checks *all* m down to m=1,
with the same input and output lists used in the table. -/
namespace AppendixB
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def checkSum (m t : Nat) : List Nat → Nat → Nat → Nat → Nat → Bool
| [], _, _, p, q => p == q + m*t
| [x], i, b, p, q => p+b*(m-2*i)*x == q+m*t
| x::y::l, i, b, p, q =>
    let c := b*(m-i)/(i+1)
    checkSum m t l (i+2) (c*(m-i-1)/(i+2)) (p+b*(m-2*i)*x) (q+c*(m-2*i-2)*y)
def transform : Nat → List Nat → List Nat → List Nat → Prop
| n, u, v, [] => n=0 ∧ u=[] ∧ v=[]
| n, u, v, t::ts => 0<n ∧ 0<u.length ∧ checkSum n t u 0 1 0 0 = true ∧
    transform (n-1) v u.tail ts
theorem base : transform 0 [] [] [] := ⟨rfl,rfl,rfl⟩
theorem more (m t : Nat) (x : Nat) (xs y ts : List Nat)
    (h : checkSum (m+1) t (x::xs) 0 1 0 0 = true) (r : transform m y xs ts) :
    transform (m+1) (x::xs) y (t::ts) :=
  ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _,h,r⟩
end AppendixB

