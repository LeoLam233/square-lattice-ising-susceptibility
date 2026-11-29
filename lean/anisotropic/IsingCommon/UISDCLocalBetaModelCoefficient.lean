import IsingCommon.UISDCLocalPrescribedResidue
import IsingCommon.UISDCLocalPhysicalBeta

/-! All powers in the doubled quadratic model come from the center
residue and the actual fixed-total-momentum beta integral. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex
open scoped Topology

def centerDen (n : ℕ) (s : ℝ) : ℝ :=
  (n:ℝ)*(n.factorial:ℝ)*(2*Real.pi)^(n-1)*(2:ℝ)^(n*(n-1))*s^(n^2-1)

def modelScale (n : ℕ) (s : ℝ) : ℝ :=
  (2:ℝ)^(2-alpha n)*factorialProduct n*(n:ℝ)^(alpha n-3/2)/
    (Real.pi^(((n:ℝ)-1)/2)*s^(2*alpha n))

theorem doubled_gaussian_scale {n : ℕ} (hn : 0<n) {s : ℝ} (hs : 0<s) :
    4*(fullGaussian n*(2*(n:ℝ))^(alpha n))/centerDen n s=modelScale n s := by
  have hpos : 0<(n:ℝ) := by exact_mod_cast hn
  have hsq : 1≤n^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hn.ne')
  have hd : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub hn,Nat.cast_one]
  have he : (((n-1)+n*(n-1):ℕ):ℝ)=2*alpha n := by unfold alpha;push_cast;rw [hd];ring
  have ht : (2:ℝ)^(n-1)*(2:ℝ)^(n*(n-1))=((2:ℝ)^(alpha n))^2 := by
    rw [←pow_add,←Real.rpow_natCast,he,two_mul,Real.rpow_add (by norm_num),sq]
  have hp : Real.pi^(n-1)=(Real.pi^(((n:ℝ)-1)/2))^2 := by
    rw [←Real.rpow_natCast,hd,sq,←Real.rpow_add Real.pi_pos]
    congr 1
    ring
  have hsp : s^(n^2-1)=s^(2*alpha n) := by
    rw [←Real.rpow_natCast,Nat.cast_sub hsq,Nat.cast_pow,Nat.cast_one]
    unfold alpha
    congr 1
    ring
  have hnp : (n:ℝ)^(alpha n-3/2)=(n:ℝ)^(alpha n)/((n:ℝ)*Real.sqrt (n:ℝ)) := by
    rw [Real.rpow_sub hpos,Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hpos,Real.rpow_one]
  have htp : (2:ℝ)^(2-alpha n)=4/(2:ℝ)^(alpha n) := by rw [Real.rpow_sub (by norm_num)];norm_num
  unfold centerDen fullGaussian modelScale
  rw [Real.mul_rpow (by norm_num) hpos.le,mul_pow,hp,hsp,hnp,htp]
  rw [show (n:ℝ)*(n.factorial:ℝ)*((2:ℝ)^(n-1)*(Real.pi^(((n:ℝ)-1)/2))^2)*2^(n*(n-1))*s^(2*alpha n)=
    (n:ℝ)*(n.factorial:ℝ)*(Real.pi^(((n:ℝ)-1)/2))^2*((2:ℝ)^(n-1)*2^(n*(n-1)))*s^(2*alpha n) by ring,ht]
  have hπ := (Real.rpow_pos_of_pos Real.pi_pos (((n:ℝ)-1)/2)).ne'
  have h₂ := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (alpha n)).ne'
  have hS := (Real.rpow_pos_of_pos hs (2*alpha n)).ne'
  have hN := (Real.sqrt_pos.mpr hpos).ne'
  have hF : (n.factorial:ℝ)≠0 := by exact_mod_cast n.factorial_ne_zero
  field_simp [hπ,h₂,hS,hN,hF,hpos.ne']

theorem doubled_physical_beta_model {s d : ℕ} {F : Family s} (hF : Admissible F) (η : Fin s→ℂ)
    (hd : 0<d) (j : ℕ) (hj : alpha (d+1)<(j:ℝ)+1) (hh : 0<(modelH F η (d+1)).re) :
    2*residueConstant F η (d+1)*physicalBetaPeriod d j (modelH F η (d+1))=model F η (d+1) j := by
  let n := d+1
  let v := Real.sin (phase F)
  let Z := exp (((alpha n-1/2:ℝ):ℂ)*chosenLog F.logSheet (F.chart (tau n:ℂ) η))
  let G := (fullGaussian n:ℂ)*(((2*(n:ℝ))^(alpha n):ℝ):ℂ)
  let X := (modelH F η n)^(-(alpha n:ℂ))*(((tau n)^(alpha n-(j:ℝ)-1):ℝ):ℂ)*
    ((Real.Gamma ((j:ℝ)+1-alpha n)/Real.Gamma ((j:ℝ)+1):ℝ):ℂ)
  have hc : ((4:ℂ)*G/(centerDen n v:ℂ))=(modelScale n v:ℂ) := by
    have he := congrArg Complex.ofReal (doubled_gaussian_scale (n:=n) (by dsimp [n];omega) (admissible_sine_pos hF))
    push_cast at he
    exact he
  have hρ : residueConstant F η n=(-2)*Z/(centerDen n v:ℂ) := by
    dsimp only [residueConstant,Z,centerDen,v]
    push_cast
    rfl
  have hJ : physicalBetaPeriod d j (modelH F η n)=G*X := by
    rw [(physical_beta_value hd j hj hh).2]
    dsimp [G,X,n]
    push_cast
    ring
  have hm : model F η n j= -(modelScale n v:ℂ)*Z*X := by
    dsimp [model,modelScale,v,Z,X]
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  change 2*residueConstant F η n*physicalBetaPeriod d j (modelH F η n)=model F η n j
  rw [hρ,hJ,hm,←hc]
  ring

end
end LinIsing.UISDC.Negative
