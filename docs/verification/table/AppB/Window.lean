import AppB.Core

/-! Exact signed arithmetic in Z[sqrt(-15)]. A pair (r,s) represents
r + i*sqrt(15)*s. Since s*/2 = (-1 - i*sqrt(15))/8, every U_m can be
scaled by the same 8^2043. No complex numbers or floating point literals
are used for this finite-data test. -/
namespace AppendixB
set_option maxHeartbeats 0
set_option maxRecDepth 20000
abbrev Pair := Int × Int
def add (a b : Pair) : Pair := (a.1+b.1,a.2+b.2)
def scale (k : Int) (a : Pair) : Pair := (k*a.1,k*a.2)
def twist (a : Pair) : Pair := (-a.1+15*a.2,-a.1-a.2)
def falling (m : Nat) : Nat :=
  m*(m-1)*(m-2)*(m-3)*(m-4)*(m-5)*(m-6)*(m-7)*(m-8)*(m-9)*(m-10)*(m-11)/39916800
def samples : Nat → List Nat → Pair × List Pair
| _, [] => ((1,0),[])
| m, t::l =>
    let p := samples (m-1) l
    let z := twist p.1
    (z,scale (Int.ofNat (t*falling m*8^(2043-m))) z :: p.2)

/- The rolling sum subtracts the leaving term after adding the entering one.
Zero padding gives full convolution with the width-w box polynomial.
Each of 42 applications multiplies the sampling denominator by w. -/
def slide : Nat → List Nat → List Nat → List Nat
| s, a::xs, b::ys =>
    let v := s+b-a
    v :: slide v xs ys
| _, _, _ => []
def pass (w : Nat) (x : List Nat) : List Nat :=
  let padding := List.replicate (w-1) 0
  let l := padding ++ x ++ padding
  let s := (l.take w).sum
  s :: slide s l (l.drop w)
def weights (w : Nat) : Nat → List Nat
| 0 => [1]
| k+1 => pass w (weights w k)
def dot : List Nat → List Pair → Pair
| x::xs, y::ys => add (scale (Int.ofNat x) y) (dot xs ys)
| _,_ => (0,0)
def smoothed (ts : List Nat) (w m : Nat) : Pair :=
  dot (weights w 42) ((samples 2043 ts).2.drop (2043 - m - 21*(w-1)))
end AppendixB

