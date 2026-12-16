import TableCoefficients

namespace AppendixB.Semantics
noncomputable section
set_option maxHeartbeats 1500000

def exactRounding (D rad p : ℕ) (c : ℤ) : Prop :=
  |(c:ℝ)*Real.sqrt rad/D-(p:ℝ)/10^8| < (1:ℝ)/(2*10^8)

theorem strict_rounding {D rad p : ℕ} {c : ℤ} (h : near D rad p c) :
    exactRounding D rad p c := by
  obtain ⟨hD,hr,hp,hc,hL,hU⟩:=h
  have hd : 0<(D:ℝ) := by exact_mod_cast hD
  have hp' : 1≤(p:ℝ) := by exact_mod_cast hp
  have hc' : 0<(c:ℝ) := by exact_mod_cast hc
  have hn : ((c.toNat:ℕ):ℝ)=(c:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hc.le
  have hl : (((2*p-1:ℕ):ℝ)*(D:ℝ))^2 < 4*10^16*(rad:ℝ)*((c.toNat:ℕ):ℝ)^2 :=
    by exact_mod_cast hL
  have hu : 4*10^16*(rad:ℝ)*((c.toNat:ℕ):ℝ)^2 < ((2*(p:ℝ)+1)*(D:ℝ))^2 :=
    by exact_mod_cast hU
  have hsq : 4*10^16*(rad:ℝ)*(c:ℝ)^2 = (2*10^8*((c:ℝ)*Real.sqrt rad))^2 := by
    rw [mul_pow,mul_pow (c:ℝ),Real.sq_sqrt (Nat.cast_nonneg rad)];ring
  rw [Nat.cast_sub (by omega : 1≤2*p),Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,hn,hsq] at hl
  rw [hn,hsq] at hu
  have h1 := (sq_lt_sq₀ (mul_nonneg (show 0≤2*(p:ℝ)-1 by linarith) hd.le)
    (by positivity)).mp hl
  have h2 := (sq_lt_sq₀ (by positivity : 0≤2*10^8*((c:ℝ)*Real.sqrt rad))
    (by positivity)).mp hu
  rw [exactRounding,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hd]
    linarith only [h1]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hd]
    linarith only [h2]

theorem real_and_imaginary {D a b : ℕ} {v : Pair} (h : rounded D a b v) :
    |(v.1:ℝ)/D-(a:ℝ)/10^8| < (1:ℝ)/(2*10^8) ∧
    |(v.2:ℝ)*Real.sqrt 15/D-(b:ℝ)/10^8| < (1:ℝ)/(2*10^8) := by
  have h₁:=strict_rounding h.1
  have h₂:=strict_rounding h.2
  unfold exactRounding at *
  norm_num at h₁ h₂ ⊢
  exact ⟨h₁,h₂⟩

end
end AppendixB.Semantics
