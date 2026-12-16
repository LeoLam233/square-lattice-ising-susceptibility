import AppB.Window

/-! At nodes m_j = 1450 - 100(d-j), evaluate interpolation in 1/m at zero.
The j-th Lagrange weight is (-1)^(d-j) * choose(d,j) * m_j^d /
(100^d d!). Combining the integer numerators first leaves no divisions.
For a monomial of degree q in 1/m replace d in the exponent by d-q;
the following finite identities check this rule on the full monomial basis. -/
namespace AppendixB
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def five (k : Nat) (f : Nat → Pair) : Pair :=
  add (scale (-(950:Int)^k) (f 950))
  (add (scale (5*(1050:Int)^k) (f 1050))
  (add (scale (-10*(1150:Int)^k) (f 1150))
  (add (scale (10*(1250:Int)^k) (f 1250))
  (add (scale (-5*(1350:Int)^k) (f 1350))
       (scale ((1450:Int)^k) (f 1450))))))

def six (k : Nat) (f : Nat → Pair) : Pair :=
  add (scale ((850:Int)^k) (f 850))
  (add (scale (-6*(950:Int)^k) (f 950))
  (add (scale (15*(1050:Int)^k) (f 1050))
  (add (scale (-20*(1150:Int)^k) (f 1150))
  (add (scale (15*(1250:Int)^k) (f 1250))
  (add (scale (-6*(1350:Int)^k) (f 1350))
       (scale ((1450:Int)^k) (f 1450)))))))

def moment5 (j : Nat) := five (5-j) (fun _ => (1,0))
def moment6 (j : Nat) := six (6-j) (fun _ => (1,0))

theorem moments5 : moment5 0 = (100^5*120,0) ∧ moment5 1 = (0,0) ∧
    moment5 2 = (0,0) ∧ moment5 3 = (0,0) ∧ moment5 4 = (0,0) ∧
    moment5 5 = (0,0) := by decide +kernel
theorem moments6 : moment6 0 = (100^6*720,0) ∧ moment6 1 = (0,0) ∧
    moment6 2 = (0,0) ∧ moment6 3 = (0,0) ∧ moment6 4 = (0,0) ∧
    moment6 5 = (0,0) ∧ moment6 6 = (0,0) := by decide +kernel

/-- The positive number c * sqrt(rad) / D lies strictly between
(p−1/2) * 10^(-8) and (p+1/2) * 10^(-8). All quantities are positive,
so the squared inequalities are equivalent and ties are excluded. -/
def near (D rad p : Nat) (c : Int) : Prop :=
  0<D ∧ 0<rad ∧ 0<p ∧ 0<c ∧
  ((2*p-1)*D)^2 < 4*10^16*rad*c.toNat^2 ∧
  4*10^16*rad*c.toNat^2 < ((2*p+1)*D)^2

def rounded (D a b : Nat) (z : Pair) : Prop :=
  near D 1 a z.1 ∧ near D 15 b z.2

def line (w a b c d : Nat) (t : List Nat) : Prop :=
  rounded (8^2043*w^42*100^5*120) a b (five 5 (smoothed t w)) ∧
  rounded (8^2043*w^42*100^6*720) c d (six 6 (smoothed t w))

end AppendixB

