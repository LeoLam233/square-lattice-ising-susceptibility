import TableAverages
import TableRounding
import TableIntercepts

/-! A complete reading of one width of the finite comparison. -/
namespace AppendixB.Semantics
noncomputable section
open Complex
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem scaled5 (g : ℕ→Pair) (f : ℕ→ℂ) (D : ℂ) (hD : D≠0)
    (he : ∀ m : ℕ, 850≤m → m≤1450 → read (g m)=D*f m) :
    read (five 5 g)/(D*100^5*120)=intercept nodes5 f := by
  rw [intercept5,five]
  simp only [read_add,read_scale]
  rw [he 950 (by decide) (by decide),
    he 1050 (by decide) (by decide),
    he 1150 (by decide) (by decide),
    he 1250 (by decide) (by decide),
    he 1350 (by decide) (by decide),
    he 1450 (by decide) (by decide)]
  push_cast
  field_simp
  ring

theorem scaled6 (g : ℕ→Pair) (f : ℕ→ℂ) (D : ℂ) (hD : D≠0)
    (he : ∀ m : ℕ, 850≤m → m≤1450 → read (g m)=D*f m) :
    read (six 6 g)/(D*100^6*720)=intercept nodes6 f := by
  rw [intercept6,six]
  simp only [read_add,read_scale]
  rw [he 850 (by decide) (by decide),
    he 950 (by decide) (by decide),
    he 1050 (by decide) (by decide),
    he 1150 (by decide) (by decide),
    he 1250 (by decide) (by decide),
    he 1350 (by decide) (by decide),
    he 1450 (by decide) (by decide)]
  push_cast
  field_simp
  ring

def agrees (z : ℂ) (a b : ℕ) : Prop :=
  |z.re-(a:ℝ)/10^8| < (1:ℝ)/(2*10^8) ∧ |z.im-(b:ℝ)/10^8| < (1:ℝ)/(2*10^8)

theorem agrees_of_rounded {D a b : ℕ} {v : Pair} (h : rounded D a b v) :
    agrees (read v / (D:ℂ)) a b := by
  have H:=real_and_imaginary h
  rw [agrees,←ofReal_natCast,div_ofReal_re,div_ofReal_im]
  simpa [read] using H

def comparison (ts : List ℕ) (w a b c d : ℕ) : Prop :=
  agrees (intercept nodes5 (iterated (U ts) w 42)) a b ∧
  agrees (intercept nodes6 (iterated (U ts) w 42)) c d

theorem comparison_of_line {ts : List ℕ} (ht : ts.length=2043) {w a b c d : ℕ}
    (hw : w∈[23,25,27]) (h : line w a b c d ts) :
    comparison ts w a b c d := by
  have hw' : w=23 ∨ w=25 ∨ w=27 := by simpa using hw
  have hw0 : (w:ℂ)≠0 := by exact_mod_cast (show w≠0 by omega)
  have hD : (8:ℂ)^2043 * (w:ℂ)^42≠0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hw0)
  have e : ∀ m : ℕ, 850≤m → m≤1450 →
      read (smoothed ts w m)=(8:ℂ)^2043 * (w:ℂ)^42 * iterated (U ts) w 42 m :=
    fun m hm hm' => by
      rw [←average_eq hw hm ts]
      exact centered_eq ht hw hm hm'
  have h₁:=agrees_of_rounded h.1
  have h₂:=agrees_of_rounded h.2
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h₁ h₂
  rw [scaled5 _ _ _ hD e] at h₁
  rw [scaled6 _ _ _ hD e] at h₂
  exact ⟨h₁,h₂⟩

end
end AppendixB.Semantics
