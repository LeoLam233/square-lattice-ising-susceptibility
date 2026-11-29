import IsingCommon.UISDCLocalNegativeTargets
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic

/-! The Gamma contribution to the actual modulus of the adjacent
negative-edge model, from the finite logarithmic product in 2583–2588. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open scoped BigOperators

theorem log_difference_lower_bound {x y m : ℝ} (hm : 0<m) (hx : m≤x) (hy : m≤y) :
    |Real.log x-Real.log y|≤|x-y|/m := by
  have hxp : 0<x := hm.trans_le hx
  have hyp : 0<y := hm.trans_le hy
  have step (u v : ℝ) (hu : m≤u) (hv : m≤v) (huv : u≤v) :
      Real.log v-Real.log u≤(v-u)/m := by
    have hup : 0<u := hm.trans_le hu
    have hvp : 0<v := hm.trans_le hv
    have hh := Real.log_le_sub_one_of_pos (div_pos hvp hup)
    rw [Real.log_div hvp.ne' hup.ne'] at hh
    have he : v/u-1=(v-u)/u := by field_simp
    rw [he] at hh
    exact hh.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hm hu)
  rcases le_total x y with hxy|hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hxp hxy)),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    convert step x y hx hy hxy using 1 <;> ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hyp hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact step y x hy hx hyx

theorem log_gamma_shift {a : ℝ} (ha : 0<a) (b : ℕ) :
    Real.log (Real.Gamma (a+b))=Real.log (Real.Gamma a)+∑ i∈Finset.range b,Real.log (a+i) := by
  induction b with
  | zero => simp
  | succ k ih =>
    have hp : 0<a+k := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _)
    rw [Nat.cast_succ,←add_assoc,Real.Gamma_add_one hp.ne',
      Real.log_mul hp.ne' (Real.Gamma_pos_of_pos hp).ne',ih,Finset.sum_range_succ]
    ring

/-- The finite Gamma sum costs at most b²/(j−a−b), where b is the
exact integer difference between successive Vandermonde shapes. -/
theorem gamma_midpoint_error (a b : ℕ) {j c : ℝ}
    (hj : (a:ℝ)+b<j) (hc₀ : (a:ℝ)≤c) (hc₁ : c≤(a:ℝ)+b) :
    |Real.log (Real.Gamma (j+1-((a:ℝ)+b)))-Real.log (Real.Gamma (j+1-a))+
      b*Real.log (j-c)|≤(b:ℝ)^2/(j-((a:ℝ)+b)) := by
  let t := j+1-((a:ℝ)+b)
  let s := j-((a:ℝ)+b)
  have hs : 0<s := sub_pos.mpr hj
  have ht : 0<t := by dsimp only [t]; linarith
  have he : j+1-a=t+b := by dsimp only [t]; ring
  rw [he,log_gamma_shift ht]
  have e : Real.log (Real.Gamma t)-(Real.log (Real.Gamma t)+∑ i ∈ Finset.range b, Real.log (t+i))+
      b*Real.log (j-c)=∑ i∈Finset.range b,(Real.log (j-c)-Real.log (t+i)) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring
  rw [e]
  calc
    _ ≤ ∑ i∈Finset.range b,|Real.log (j-c)-Real.log (t+i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i∈Finset.range b,(b:ℝ)/s := by
      apply Finset.sum_le_sum
      intro i hi
      have hiL : (i:ℝ)+1≤b := by exact_mod_cast Finset.mem_range.mp hi
      have hi0 : 0≤(i:ℝ) := Nat.cast_nonneg _
      have hc : s≤j-c := by dsimp only [s]; linarith
      have hi' : s≤t+i := by dsimp only [t,s]; linarith
      refine (log_difference_lower_bound hs hc hi').trans (div_le_div_of_nonneg_right ?_ hs.le)
      exact abs_le.mpr (by dsimp only [t]; constructor <;> linarith)
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,s];ring

/-- From n to n+2p the exact order gain is (2p)(n+p),
and the corresponding Gamma logarithm has O_p(n²/j) midpoint error. -/
theorem gamma_particle_model_midpoint {n : ℕ} (ho : Odd n) (p : ℕ) (hp : 0<p) {j : ℝ}
    (hj : alpha (n+2*p)<j) :
    |(Real.log (Real.Gamma (j+1-alpha (n+2*p)))-Real.log (Real.Gamma (j+1-alpha n)))/(2*p)+
      ((n:ℝ)+p)*Real.log (j-(((n:ℝ)+p)^2-1)/2)|≤
      (2*p)*((n:ℝ)+p)^2/(j-alpha (n+2*p)) := by
  obtain ⟨k,hk⟩ := ho
  let a := 2*k*(k+1)
  let b := 2*p*(n+p)
  have ha : alpha n=(a:ℝ) := by simp only [alpha,a,hk];push_cast;ring
  have hb : (b:ℝ)=(2*p)*((n:ℝ)+p) := by dsimp only [b];push_cast;ring
  have hab : alpha (n+2*p)=(a:ℝ)+b := by rw [←ha,hb];unfold alpha;push_cast;ring
  let x := (n:ℝ)+p
  have hpn : 0≤(p:ℝ) := Nat.cast_nonneg _
  have hnn : 0≤(n:ℝ) := Nat.cast_nonneg _
  have hnp : 0≤(n:ℝ)*p := mul_nonneg hnn hpn
  have h₁ : (a:ℝ)≤(x^2-1)/2 := by rw [←ha];dsimp [x,alpha];nlinarith [sq_nonneg (p:ℝ)]
  have h₂ : (x^2-1)/2≤(a:ℝ)+b := by rw [←hab];dsimp [x,alpha];push_cast;nlinarith [sq_nonneg (p:ℝ)]
  have h := gamma_midpoint_error a b (j:=j) ((hab ▸ hj)) h₁ h₂
  rw [←hab,←ha,hb] at h
  have hdp : (0:ℝ)<2*p := by positivity
  have hh := div_le_div_of_nonneg_right h hdp.le
  calc
    _ = |(Real.log (Real.Gamma (j+1-alpha (n+2*p)))-Real.log (Real.Gamma (j+1-alpha n))+
        (2*p)*((n:ℝ)+p)*Real.log (j-(x^2-1)/2))/(2*p)| := by dsimp only [x]; congr 1;field_simp
    _ = |Real.log (Real.Gamma (j+1-alpha (n+2*p)))-Real.log (Real.Gamma (j+1-alpha n))+
        (2*p)*((n:ℝ)+p)*Real.log (j-(x^2-1)/2)|/(2*p) := by rw [abs_div,abs_of_pos hdp]
    _ ≤ ((2*p)*((n:ℝ)+p))^2/(j-alpha (n+2*p))/(2*p) := hh
    _ = _ := by field_simp
end
end LinIsing.UISDC.Negative
