import IsingCommon.UISDCLocalBetaTailMass
import IsingCommon.UISDCLocalBetaSubstitution

/-! The long-tail coefficient is a genuinely Gaussian-in-n error, also
for odd Taylor j. The cutoff is the paper's x>32n²/j and the order-j/2
beta integral is used before the logarithmic estimate. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Real MeasureTheory
open scoped Topology BigOperators

theorem log_sixteen_lower {ε : ℝ} (hε : 0≤ε) (hle : ε≤1/16) : 8*ε≤log (1+16*ε) := by
  have h : 0<1+16*ε := by positivity
  have hh := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at hh
  have h' : (16*ε)/(1+16*ε)≤log (1+16*ε) := by
    have he : (16*ε)/(1+16*ε)=1-(1+16*ε)⁻¹ := by field_simp;ring
    linarith
  apply le_trans _ h'
  apply (le_div_iff₀ h).mpr
  have hm : 1+16*ε≤2 := by linarith
  linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0≤8*ε)]

theorem tail_exponential_decay {N J ε c₀ : ℝ} (hN : 1≤N) (hJ : 0<J) (hε : 0≤ε) (hsmall : ε≤1/16)
    (hscale : J*ε=N^2) (habs : c₀≤N^2) :
    exp c₀*(8:ℝ)^((N^2-1)/2)*(1+16*ε)^(-(J/2))≤exp (-N^2) := by
  have hn : 0≤(N^2-1)/2 := by nlinarith only [hN,sq_nonneg (N-1)]
  have hp : 0<1+16*ε := by positivity
  have h₂ : log 2≤1 := (log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))).trans_eq (by norm_num)
  have h₈ : log 8≤3 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    norm_num
    linarith
  have hu := mul_le_mul_of_nonneg_right h₈ hn
  have hl := mul_le_mul_of_nonneg_right (log_sixteen_lower hε hsmall) (show 0≤J/2 by positivity)
  rw [Real.rpow_def_of_pos (by norm_num : 0<(8:ℝ)),Real.rpow_def_of_pos hp,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [habs,hscale,hu,hl,sq_nonneg N]

theorem actual_beta_tail_small {n j : ℕ} (ho : Odd n) (hn : 3≤n) (hj : 0<j)
    {c₀ : ℝ} (hc₀ : c₀≤(n:ℝ)^2) (hε : (n:ℝ)^2/(j:ℝ)≤1/16) :
    let ε := (n:ℝ)^2/(j:ℝ)
    exp c₀*((∫ x in Ioi (32*ε),x^(alpha n-1)/(1+x/2)^(j+1))/(∫ x in Ioi (0:ℝ),betaRadialDensity n j x))≤exp (-(n:ℝ)^2) := by
  let N : ℝ := n
  let J : ℝ := j
  let ε := N^2/J
  have Npos : 1≤N := by dsimp only [N];exact_mod_cast (by omega : 1≤n)
  have Jpos : 0<J := by dsimp only [J];exact_mod_cast hj
  have hε0 : 0≤ε := by dsimp only [ε];positivity
  have hscale : J*ε=N^2 := by dsimp only [ε];field_simp
  obtain ⟨u,hu⟩ := ho
  let a := 2*u*(u+1)
  have ha : 0<a := by
    dsimp only [a]
    have : 0<u := by omega
    positivity
  have ha' : alpha n=(a:ℝ) := by dsimp only [a,alpha];rw [hu];push_cast;ring
  have haJ : 4*(a:ℝ)≤J := by
    have hh := (div_le_iff₀ Jpos).mp hε
    rw [←ha']
    unfold alpha
    change 4*((N^2-1)/2)≤J
    linarith
  have hα : (a:ℝ)<J+1 := by
    have hp : 0<(a:ℝ) := by exact_mod_cast ha
    linarith
  have he (x : ℝ) : betaRadialDensity n j x=realOrderRadialKernel a J x := by
    dsimp only [betaRadialDensity,realOrderRadialKernel,J]
    rw [ha',←Nat.cast_add_one,Real.rpow_natCast]
  have hh := scaled_beta_tail_mass ha (δ:=16*ε) haJ (by positivity)
  rw [show 2*(16*ε)=32*ε by ring] at hh
  have num (x : ℝ) : x^(alpha n-1)/(1+x/2)^(j+1)=x^((a:ℝ)-1)/(1+x/2)^(J+1) := by
    dsimp only [J];rw [ha',←Nat.cast_add_one,Real.rpow_natCast]
  change exp c₀*((∫ x in Ioi (32*ε),_)/(∫ x in Ioi (0:ℝ),betaRadialDensity n j x))≤_
  simp_rw [he,num]
  rw [real_order_radial_mass (by exact_mod_cast ha) hα]
  have hc := mul_le_mul_of_nonneg_left hh (Real.exp_nonneg c₀)
  apply hc.trans
  rw [←mul_assoc,←Real.rpow_natCast (8:ℝ) a,←ha']
  exact tail_exponential_decay Npos Jpos hε0 hε hscale hc₀

end
end LinIsing.UISDC.Negative
