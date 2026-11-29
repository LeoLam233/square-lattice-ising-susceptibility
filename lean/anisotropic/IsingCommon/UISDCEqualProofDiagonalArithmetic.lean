import IsingCommon.UISDCEqualProofPrimeArithmetic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/- PrimitiveCyclotomic -/
namespace LinIsing.UISDC.Radial.Diagonal
noncomputable section
open LinIsing.UISDC.Radial.Arithmetic
open scoped IntermediateField
set_option maxHeartbeats 1600000

theorem exists_coprime_modEq_lift {d M a : ℕ} (hM : 0<M) (hdM : d∣M)
    (ha : a.Coprime d) : ∃ k : ℕ,k.Coprime M ∧ k≡a [MOD d] := by
  let : NeZero M := ⟨hM.ne'⟩
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective hdM (ZMod.unitOfCoprime a ha)
  refine ⟨(u : ZMod M).val,ZMod.val_coe_unit_coprime u,?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hh := congrArg (fun v : (ZMod d)ˣ => (v : ZMod d)) hu
  simpa only [ZMod.unitsMap_val,ZMod.coe_unitOfCoprime,ZMod.cast_eq_val] using hh

def cyclotomicGenerator (M : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I/(M : ℂ))
abbrev CommonRootField (M : ℕ) := IntermediateField.adjoin ℚ {cyclotomicGenerator M}

theorem cyclotomicGenerator_primitive {M : ℕ} (hM : 0<M) :
    IsPrimitiveRoot (cyclotomicGenerator M) M :=
  Complex.isPrimitiveRoot_exp M hM.ne'

theorem root_mem_commonField {M : ℕ} (hM : 0<M) {z : ℂ} (hz : z^M=1) :
    z∈CommonRootField M := isotropic_root_mem_cyclotomic_adjoin hM (cyclotomicGenerator_primitive hM) hz

theorem exists_primitive_conjugating_automorphism {d M : ℕ} (hd : 0<d) (hM : 0<M)
    (hdM : d∣M) (X T : CommonRootField M)
    (hX : IsPrimitiveRoot X d) (hT : IsPrimitiveRoot T d) :
    ∃ f : CommonRootField M ≃ₐ[ℚ] CommonRootField M,f X=T := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨a,_ha,hat⟩ := hX.eq_pow_of_pow_eq_one hT.pow_eq_one
  have hac : a.Coprime d := (hX.pow_iff_coprime hd a).mp (hat.symm ▸ hT)
  obtain ⟨k,hk,hka⟩ := exists_coprime_modEq_lift hM hdM hac
  obtain ⟨f,hf⟩ := exists_isotropic_cyclotomic_power_automorphism hM
    (cyclotomicGenerator_primitive hM) hk
  have hXM : X^M=1 := (hX.pow_eq_one_iff_dvd M).mpr hdM
  refine ⟨f,?_⟩
  rw [hf X hXM]
  have he : X^k=X^a := by
    apply Subtype.ext
    exact isotropic_root_pow_eq_of_modEq (congrArg (fun t : CommonRootField M => (t : ℂ)) hX.pow_eq_one) hka
  exact he.trans hat

/-- Transport a complete two-grid relation to any primitive conjugate.
The two grid orders, endpoint flags, and equality of each trace with the
prescribed trace are all preserved by the produced automorphism. -/
theorem primitive_pair_trace_transport {d N : ℕ} (hd : 0<d) (hN : 0<N)
    {x t y z : ℂ} (hx : IsPrimitiveRoot x d) (ht : IsPrimitiveRoot t d)
    (hy : y^N=1) (hz : z^N=1) :
    ∃ Y Z : ℂ,Y^N=1 ∧ Z^N=1 ∧
      (2*(x+x⁻¹)=(y+y⁻¹)+(z+z⁻¹) → 2*(t+t⁻¹)=(Y+Y⁻¹)+(Z+Z⁻¹)) ∧
      (Y+Y⁻¹=t+t⁻¹ ↔ y+y⁻¹=x+x⁻¹) ∧
      (Z+Z⁻¹=t+t⁻¹ ↔ z+z⁻¹=x+x⁻¹) ∧
      (Y=1 ↔ y=1) ∧ (Y=-1 ↔ y=-1) ∧ (Z=1 ↔ z=1) ∧ (Z=-1 ↔ z=-1) := by
  let M := Nat.lcm d N
  have hM : 0<M := Nat.lcm_pos hd hN
  have hdM : d∣M := Nat.dvd_lcm_left d N
  have hNM : N∣M := Nat.dvd_lcm_right d N
  have hxM : x^M=1 := (hx.pow_eq_one_iff_dvd M).mpr hdM
  have htM : t^M=1 := (ht.pow_eq_one_iff_dvd M).mpr hdM
  have liftN (a : ℂ) (ha : a^N=1) : a^M=1 := by
    obtain ⟨k,hk⟩:=hNM
    rw [hk,pow_mul,ha,one_pow]
  have hyM:=liftN y hy
  have hzM:=liftN z hz
  let X : CommonRootField M := ⟨x,root_mem_commonField hM hxM⟩
  let T : CommonRootField M := ⟨t,root_mem_commonField hM htM⟩
  let V : CommonRootField M := ⟨y,root_mem_commonField hM hyM⟩
  let W : CommonRootField M := ⟨z,root_mem_commonField hM hzM⟩
  have hX : IsPrimitiveRoot X d := by rwa [← IsPrimitiveRoot.coe_submonoidClass_iff]
  have hT : IsPrimitiveRoot T d := by rwa [← IsPrimitiveRoot.coe_submonoidClass_iff]
  obtain ⟨f,hf⟩ := exists_primitive_conjugating_automorphism hd hM hdM X T hX hT
  have hinj (A B : CommonRootField M) : (f A : ℂ)=(f B : ℂ) ↔ (A : ℂ)=(B : ℂ) := by
    constructor
    · intro he
      exact congrArg (fun u : CommonRootField M => (u : ℂ)) (f.injective (Subtype.ext he))
    · intro he
      exact congrArg (fun u : CommonRootField M => (u : ℂ)) (congrArg f (Subtype.ext he))
  refine ⟨(f V : ℂ),(f W : ℂ),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hv : V^N=1 := by apply Subtype.ext; exact hy
    exact congrArg (fun u : CommonRootField M => (u : ℂ)) (by simpa using congrArg f hv)
  · have hw : W^N=1 := by apply Subtype.ext; exact hz
    exact congrArg (fun u : CommonRootField M => (u : ℂ)) (by simpa using congrArg f hw)
  · intro he
    have heK : 2*(X+X⁻¹)=(V+V⁻¹)+(W+W⁻¹) := by apply Subtype.ext; exact he
    have heF := congrArg f heK
    simp only [map_mul,map_ofNat,map_add,map_inv₀,hf] at heF
    exact congrArg (fun u : CommonRootField M => (u : ℂ)) heF
  · simpa only [map_add,map_inv₀,hf,IntermediateField.coe_add,IntermediateField.coe_inv, X,T,V,W,Subtype.coe_mk] using hinj (V+V⁻¹) (X+X⁻¹)
  · simpa only [map_add,map_inv₀,hf,IntermediateField.coe_add,IntermediateField.coe_inv, X,T,V,W,Subtype.coe_mk] using hinj (W+W⁻¹) (X+X⁻¹)
  · simpa only [map_one,IntermediateField.coe_one,V,W,Subtype.coe_mk] using hinj V 1
  · simpa only [map_neg,map_one,IntermediateField.coe_neg,IntermediateField.coe_one,V,W,Subtype.coe_mk] using hinj V (-1)
  · simpa only [map_one,IntermediateField.coe_one,V,W,Subtype.coe_mk] using hinj W 1
  · simpa only [map_neg,map_one,IntermediateField.coe_neg,IntermediateField.coe_one,V,W,Subtype.coe_mk] using hinj W (-1)

end
end LinIsing.UISDC.Radial.Diagonal

/- PrimitiveEndpoints -/
namespace LinIsing.UISDC.Radial.Diagonal
noncomputable section
set_option maxHeartbeats 1800000

def gridAngle (N a : ℕ) : ℝ := 2*Real.pi*a/N
def gridRoot (N a : ℕ) : ℂ := Complex.exp ((gridAngle N a : ℂ)*Complex.I)

theorem gridRoot_primitive {N a : ℕ} (hN : 0<N) (ha : a.Coprime N) :
    IsPrimitiveRoot (gridRoot N a) N := by
  have he : (gridAngle N a : ℂ)*Complex.I=2*Real.pi*Complex.I*((a : ℂ)/N) := by
    simp only [gridAngle,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat]
    ring
  rw [gridRoot,he]
  exact Complex.isPrimitiveRoot_exp_of_coprime a N hN.ne' ha

theorem gridRoot_pow (N a : ℕ) (hN : 0<N) : gridRoot N a^N=1 := by
  have hNz : (N : ℂ)≠0 := by exact_mod_cast hN.ne'
  rw [gridRoot,←Complex.exp_nat_mul]
  convert Complex.exp_nat_mul_two_pi_mul_I a using 1
  congr 1
  simp only [gridAngle,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat]
  field_simp

theorem gridRoot_trace (N a : ℕ) :
    gridRoot N a+(gridRoot N a)⁻¹=(2*Real.cos (gridAngle N a) : ℝ) := by
  rw [gridRoot,←Complex.exp_neg]
  rw [show -((gridAngle N a : ℂ)*Complex.I)=((-gridAngle N a : ℝ) : ℂ)*Complex.I by push_cast;ring]
  rw [Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I]
  simp only [Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

end
end LinIsing.UISDC.Radial.Diagonal

/-! UISDC 2017–2026. An endpoint equality makes the cosine of the other
root an algebraic integer. Its conjugates are real and lie in [-1,1].
An endpoint conjugate gives the same rational endpoint before conjugation.
Otherwise a nonzero integer norm would be strictly smaller than one. -/
namespace LinIsing.UISDC.Radial.Diagonal
noncomputable section
open Set IntermediateField Complex
open scoped BigOperators IntermediateField
set_option maxHeartbeats 1050000

theorem algebraic_cosine_trichotomy (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    {N : ℕ} (hN : 0<N) {y c : K} (hy : y^N=1) (hc : c=(y+y⁻¹)/2)
    (hi : IsIntegral ℤ c) : c= -1 ∨ c=0 ∨ c=1 := by
  classical
  by_contra h
  push Not at h
  let T:=K→ₐ[ℚ]ℂ
  have hNZ : Algebra.norm ℚ c≠0 := Algebra.norm_ne_zero_iff.mpr h.2.1
  obtain ⟨k,hk⟩:=IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hi)
  have hk0 : k≠0 := by rintro rfl;simp at hk;exact hNZ hk.symm
  have hk1 : 1≤‖(k:ℂ)‖ := by
    rw [show (k:ℂ)=((k:ℝ):ℂ) by norm_cast,Complex.norm_real,Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hk0 with hneg|hpos
    · rw [abs_of_neg (by exact_mod_cast hneg)]
      have H : (k:ℝ)≤ -1 := by exact_mod_cast (by omega : k≤ -1)
      linarith
    · rw [abs_of_pos (by exact_mod_cast hpos)]
      exact_mod_cast (by omega : 1≤k)
  have hbelow (σ : T) : ‖σ c‖<1 := by
    have hyσ : (σ y)^N=1 := by simpa using congrArg σ hy
    have hnorm:=Complex.norm_eq_one_of_pow_eq_one hyσ hN.ne'
    have he : σ c=((σ y).re:ℂ) := by
      rw [hc,map_div₀,map_add,map_inv₀,map_ofNat,Complex.inv_eq_conj hnorm]
      have H:=Complex.add_conj (σ y)
      rw [H]
      push_cast
      ring
    have hb : |(σ y).re|≤1 := (Complex.abs_re_le_norm _).trans hnorm.le
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    apply lt_of_le_of_ne hb
    intro hunit
    rcases le_or_gt 0 (σ y).re with hp|hp
    · rw [abs_of_nonneg hp] at hunit
      apply h.2.2
      apply σ.injective
      change σ c=σ 1
      rw [he,hunit,map_one,Complex.ofReal_one]
    · rw [abs_of_neg hp] at hunit
      have hneg : (σ y).re= -1 := by linarith
      apply h.1
      apply σ.injective
      change σ c=σ (-1)
      rw [he,hneg,map_neg,map_one,Complex.ofReal_neg,Complex.ofReal_one]
  have hprod : (∏ σ : T,‖σ c‖)<1 := by
    have HT : (Finset.univ:Finset T).Nonempty := ⟨K.val,Finset.mem_univ _⟩
    simpa only [Finset.prod_const_one] using Finset.prod_lt_prod_of_nonempty₀
      (s:=(Finset.univ:Finset T)) (f:=fun σ : T => ‖σ c‖) (g:=fun _ => (1:ℝ))
      (fun σ _ => norm_pos_iff.mpr (fun hz => h.2.1 (σ.injective (hz.trans (map_zero σ).symm)))) (fun σ _ => hbelow σ) HT
  have H : 1≤(∏ σ : T,‖σ c‖) := by
    rw [←norm_prod,←Algebra.norm_eq_prod_embeddings ℚ ℂ,←hk]
    simpa using hk1
  exact (not_lt_of_ge H) hprod

theorem admissible_trace_not_small {d : ℕ} (hd : 5≤d) (hd6 : d≠6) {x : ℂ}
    (hx : IsPrimitiveRoot x d) :
    x+x⁻¹≠ -2 ∧ x+x⁻¹≠ -1 ∧ x+x⁻¹≠0 ∧ x+x⁻¹≠1 ∧ x+x⁻¹≠2 := by
  have hx0:=hx.ne_zero (by omega)
  have hquad (a : ℂ) (ha : x+x⁻¹=a) : x^2+1=a*x := by
    have H:=congrArg (·*x) ha
    simpa only [add_mul,inv_mul_cancel₀ hx0,←sq] using H
  have h4 : x^4≠1 := fun h => by have H:=Nat.le_of_dvd (by decide : 0<4) ((hx.pow_eq_one_iff_dvd 4).mp h);omega
  have h3 : x^3≠1 := fun h => by have H:=Nat.le_of_dvd (by decide : 0<3) ((hx.pow_eq_one_iff_dvd 3).mp h);omega
  have h6 : x^6≠1 := by
    intro e
    have hdv:=(hx.pow_eq_one_iff_dvd 6).mp e
    have hd6':=Nat.le_of_dvd (by decide : 0<6) hdv
    have he : d=5 := by omega
    norm_num [he] at hdv
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro H
    have hp : (x+1)^2=0 := by linear_combination hquad (-2) H
    have hx' : x= -1 := by linear_combination (sq_eq_zero_iff.mp hp)
    apply h4
    norm_num [hx']
  · intro H
    apply h3
    linear_combination (x-1)*(hquad (-1) H)
  · intro H
    apply h4
    linear_combination (x^2-1)*(hquad 0 H)
  · intro H
    apply h6
    linear_combination (x^4+x^3-x-1)*(hquad 1 H)
  · intro H
    have hp : (x-1)^2=0 := by linear_combination hquad 2 H
    have hx' : x=1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hp)
    apply h4
    norm_num [hx']

theorem integral_excludes_endpoint {d N : ℕ} (hd : 5≤d) (hd6 : d≠6) (hN : 0<N)
    {x z : ℂ} (hx : IsPrimitiveRoot x d) (hz : z^N=1) :
    x+x⁻¹≠1+(z+z⁻¹)/2 ∧ x+x⁻¹≠ -1+(z+z⁻¹)/2 := by
  let M:=Nat.lcm d N
  have hM : 0<M := Nat.lcm_pos (by omega) hN
  let K:=CommonRootField M
  let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional
    ((cyclotomicGenerator_primitive hM).isIntegral hM).tower_top
  let X : K:=⟨x,root_mem_commonField hM ((hx.pow_eq_one_iff_dvd M).mpr (Nat.dvd_lcm_left d N))⟩
  have hzM : z^M=1 := by
    obtain ⟨k,hk⟩:=Nat.dvd_lcm_right d N
    rw [show M=N*k from hk,pow_mul,hz,one_pow]
  let Z : K:=⟨z,root_mem_commonField hM hzM⟩
  let c : K:=(Z+Z⁻¹)/2
  have hX : IsPrimitiveRoot X d := by rwa [←IsPrimitiveRoot.coe_submonoidClass_iff]
  have hZ : Z^N=1 := Subtype.ext hz
  have hI : IsIntegral ℤ (X+X⁻¹) := (hX.isIntegral (by omega)).add (hX.inv.isIntegral (by omega))
  obtain ⟨hm₂,hm₁,h₀,h₁,h₂⟩:=admissible_trace_not_small hd hd6 hx
  have lift (e : ℤ) (he : x+x⁻¹=(e:ℂ)+(z+z⁻¹)/2) :
      (z+z⁻¹)/2= -1 ∨ (z+z⁻¹)/2=0 ∨ (z+z⁻¹)/2=1 := by
    have ha : c=X+X⁻¹-(e:K) := by
      apply Subtype.ext
      change (z+z⁻¹)/2=x+x⁻¹-(e:ℂ)
      rw [he]
      ring
    have hi : IsIntegral ℤ c := by rw [ha];exact hI.sub (isIntegral_intCast e)
    rcases algebraic_cosine_trichotomy K hN hZ rfl hi with h|h|h
    · left;exact congrArg (fun a : K => (a:ℂ)) h
    · right;left;exact congrArg (fun a : K => (a:ℂ)) h
    · right;right;exact congrArg (fun a : K => (a:ℂ)) h
  constructor
  · intro he
    rcases lift 1 (by simpa using he) with h|h|h
    · apply h₀;rw [he,h];ring
    · exact h₁ (by rw [he,h,add_zero])
    · apply h₂;rw [he,h];ring
  · intro he
    rcases lift (-1) (by simpa using he) with h|h|h
    · apply hm₂;rw [he,h];ring
    · exact hm₁ (by rw [he,h,add_zero])
    · apply h₀;rw [he,h];ring

theorem primitive_diagonal_no_endpoints {d N : ℕ} (hd : 5≤d) (hd6 : d≠6)
    (hN : 0<N) {x y z : ℂ} (hx : IsPrimitiveRoot x d) (hy : y^N=1) (hz : z^N=1)
    (he : 2*(x+x⁻¹)=(y+y⁻¹)+(z+z⁻¹)) : y≠1 ∧ y≠-1 ∧ z≠1 ∧ z≠-1 := by
  have first {u v : ℂ} (hv : v^N=1) (hq : 2*(x+x⁻¹)=(u+u⁻¹)+(v+v⁻¹)) : u≠1 ∧ u≠-1 := by
    obtain ⟨hpos,hneg⟩:=integral_excludes_endpoint hd hd6 hN hx hv
    constructor
    · rintro rfl
      apply hpos
      simp only [inv_one] at hq
      linear_combination hq/2
    · rintro rfl
      apply hneg
      norm_num only [inv_neg,inv_one] at hq
      linear_combination hq/2
  exact ⟨(first hz he).1,(first hz he).2,first hy (he.trans (add_comm _ _))⟩

end
end LinIsing.UISDC.Radial.Diagonal

/- PrimitiveGrid -/
namespace LinIsing.UISDC.Radial.Diagonal
noncomputable section
set_option maxHeartbeats 1800000

theorem gridRoot_one_pow (N a : ℕ) : gridRoot N 1^a=gridRoot N a := by
  rw [gridRoot,←Complex.exp_nat_mul,gridRoot]
  congr 1
  simp only [gridAngle,Nat.cast_one,mul_one,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_ofNat]
  ring

theorem root_eq_gridRoot {N : ℕ} (hN : 0<N) {z : ℂ} (hz : z^N=1) :
    ∃ a : ℕ,a<N ∧ gridRoot N a=z := by
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨a,ha,haz⟩ := (gridRoot_primitive hN (Nat.coprime_one_left N)).eq_pow_of_pow_eq_one hz
  exact ⟨a,ha,(gridRoot_one_pow N a).symm.trans haz⟩

theorem root_trace_real {N : ℕ} (hN : 0<N) {z : ℂ} (hz : z^N=1) :
    z+z⁻¹=((z+z⁻¹).re : ℂ) := by
  obtain ⟨a,ha,rfl⟩ := root_eq_gridRoot hN hz
  rw [gridRoot_trace,Complex.ofReal_re]

theorem root_trace_eq_of_re_eq {N M : ℕ} (hN : 0<N) (hM : 0<M)
    {y z : ℂ} (hy : y^N=1) (hz : z^M=1)
    (he : (y+y⁻¹).re=(z+z⁻¹).re) : y+y⁻¹=z+z⁻¹ := by
  rw [root_trace_real hN hy,root_trace_real hM hz,he]

theorem gridAngle_reflect {N a : ℕ} (hN : 0<N) (ha : a≤N) :
    gridAngle N (N-a)=2*Real.pi-gridAngle N a := by
  have hNR : (N : ℝ)≠0 := by exact_mod_cast hN.ne'
  simp only [gridAngle,Nat.cast_sub ha]
  field_simp

theorem grid_cos_le_first {N a : ℕ} (hN : 2≤N) (ha : 0<a) (haN : a<N) :
    Real.cos (gridAngle N a)≤Real.cos (gridAngle N 1) := by
  have hNR : (0 : ℝ)<N := by positivity
  have hbase : 0≤gridAngle N 1 := by simp only [gridAngle]; positivity
  have hhalf (b : ℕ) (hb : 0<b) (hbN : 2*b≤N) :
      Real.cos (gridAngle N b)≤Real.cos (gridAngle N 1) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi hbase
    · have hh : 2*(b : ℝ)≤N := by exact_mod_cast hbN
      rw [gridAngle,div_le_iff₀ hNR]
      nlinarith [Real.pi_pos]
    · have hh : (1 : ℝ)≤b := by exact_mod_cast hb
      simp only [gridAngle,Nat.cast_one,mul_one]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hNR.le
  by_cases hh : 2*a≤N
  · exact hhalf a ha hh
  · have hb : 0<N-a := Nat.sub_pos_of_lt haN
    have hbN : 2*(N-a)≤N := by omega
    have hc := hhalf (N-a) hb hbN
    rwa [gridAngle_reflect (by omega) haN.le,Real.cos_two_pi_sub] at hc

theorem root_trace_grid_upper {N : ℕ} (hN : 2≤N) {z : ℂ} (hz : z^N=1)
    (hz1 : z≠1) : (z+z⁻¹).re≤2*Real.cos (gridAngle N 1) := by
  obtain ⟨a,ha,rfl⟩ := root_eq_gridRoot (by omega) hz
  have ha0 : 0<a := by
    by_contra hh
    have ha0 : a=0 := by omega
    simp [ha0,gridRoot,gridAngle] at hz1
  rw [gridRoot_trace,Complex.ofReal_re]
  linarith [grid_cos_le_first hN ha0 ha]

theorem root_trace_grid_lower {N : ℕ} (hN : 2≤N) (hEven : Even N)
    {z : ℂ} (hz : z^N=1) (hzn : z≠-1) :
    -2*Real.cos (gridAngle N 1)≤(z+z⁻¹).re := by
  have hneg : (-z)^N=1 := by rw [hEven.neg_pow,hz]
  have hneg1 : -z≠1 := by intro he; apply hzn; linear_combination -he
  have hh := root_trace_grid_upper hN hneg hneg1
  simp only [inv_neg,←neg_add,Complex.neg_re] at hh
  linarith

theorem grid_cos_strict_mono_order {N M : ℕ} (hN : 2≤N) (hNM : N<M) :
    Real.cos (gridAngle N 1)<Real.cos (gridAngle M 1) := by
  have hNR : (0 : ℝ)<N := by positivity
  have hMR : (0 : ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hNM' : (N : ℝ)<M := by exact_mod_cast hNM
  apply Real.cos_lt_cos_of_nonneg_of_le_pi
  · simp only [gridAngle]; positivity
  · have hh : (2 : ℝ)≤N := by exact_mod_cast hN
    simp only [gridAngle,Nat.cast_one,mul_one]
    rw [div_le_iff₀ hNR]
    nlinarith [Real.pi_pos]
  · simp only [gridAngle,Nat.cast_one,mul_one]
    exact div_lt_div_of_pos_left (by positivity) hNR hNM'

/-- Endpoint-free grids of order at most two are empty. -/
theorem root_nonendpoint_order_gt_two {N : ℕ} (hN : 0<N) {z : ℂ}
    (hz : z^N=1) (h1 : z≠1) (hn : z≠-1) : 2<N := by
  by_contra hh
  have hc : N=1 ∨ N=2 := by omega
  rcases hc with rfl|rfl
  · exact h1 (by simpa using hz)
  · rcases (sq_eq_one_iff).mp hz with he|he
    · exact h1 he
    · exact hn he

end
end LinIsing.UISDC.Radial.Diagonal

/- PrimitiveFirst -/
namespace LinIsing.UISDC.Radial.Diagonal
noncomputable section
set_option maxHeartbeats 1800000

theorem primitive_diagonal_first_grid {d N : ℕ} (hd : 5≤d) (hd6 : d≠6)
    (hN : 0<N) (hNd : N≤d) {x y z : ℂ} (hx : IsPrimitiveRoot x d)
    (hy : y^N=1) (hz : z^N=1)
    (he : 2*(x+x⁻¹)=(y+y⁻¹)+(z+z⁻¹)) :
    N=d ∧ y+y⁻¹=x+x⁻¹ ∧ z+z⁻¹=x+x⁻¹ := by
  let t := gridRoot d 1
  have ht : IsPrimitiveRoot t d := gridRoot_primitive (by omega) (Nat.coprime_one_left d)
  obtain ⟨Y,Z,hY,hZ,hrel,hyt,hzt,_⟩ :=
    primitive_pair_trace_transport (by omega) hN hx ht hy hz
  have heT := hrel he
  obtain ⟨hY1,hYn,hZ1,_⟩ := primitive_diagonal_no_endpoints hd hd6 hN ht hY hZ heT
  have hN2 : 2<N := root_nonendpoint_order_gt_two hN hY hY1 hYn
  have hYu := root_trace_grid_upper hN2.le hY hY1
  have hZu := root_trace_grid_upper hN2.le hZ hZ1
  have hr : 2*(t+t⁻¹).re=(Y+Y⁻¹).re+(Z+Z⁻¹).re := by
    simpa using congrArg Complex.re heT
  have htr : (t+t⁻¹).re=2*Real.cos (gridAngle d 1) := by
    dsimp only [t]
    rw [gridRoot_trace,Complex.ofReal_re]
  have hNd' : N=d := by
    by_contra hn
    have hc := grid_cos_strict_mono_order hN2.le (show N<d by omega)
    rw [htr] at hr
    linarith
  subst N
  have hYr : (Y+Y⁻¹).re=(t+t⁻¹).re := by rw [htr] at hr ⊢; linarith
  have hZr : (Z+Z⁻¹).re=(t+t⁻¹).re := by rw [htr] at hr ⊢; linarith
  exact ⟨rfl,hyt.mp (root_trace_eq_of_re_eq (by omega) (by omega) hY ht.pow_eq_one hYr),
    hzt.mp (root_trace_eq_of_re_eq (by omega) (by omega) hZ ht.pow_eq_one hZr)⟩

theorem odd_extremal_primitive_trace {d : ℕ} (hd : 5≤d) (hodd : Odd d) :
    ∃ t : ℂ,IsPrimitiveRoot t d ∧
      (t+t⁻¹).re=-2*Real.cos (gridAngle (2*d) 1) := by
  obtain ⟨a,ha⟩ := hodd
  have hac : a.Coprime d := by
    rw [ha,show 2*a+1=1+2*a by omega,Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right a
  refine ⟨gridRoot d a,gridRoot_primitive (by omega) hac,?_⟩
  rw [gridRoot_trace,Complex.ofReal_re]
  have hdR : (d : ℝ)≠0 := by exact_mod_cast (show d≠0 by omega)
  have had : (d : ℝ)=2*a+1 := by exact_mod_cast ha
  have hangle : gridAngle d a=Real.pi-gridAngle (2*d) 1 := by
    simp only [gridAngle,Nat.cast_one,mul_one,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    nlinarith only [had]
  rw [hangle,Real.cos_pi_sub]
  ring

theorem primitive_diagonal_first_even_grid {d N : ℕ} (hd : 5≤d) (hodd : Odd d)
    (hN : 0<N) (hEven : Even N) (hNd : N≤2*d) {x y z : ℂ}
    (hx : IsPrimitiveRoot x d) (hy : y^N=1) (hz : z^N=1)
    (he : 2*(x+x⁻¹)=(y+y⁻¹)+(z+z⁻¹)) :
    N=2*d ∧ y+y⁻¹=x+x⁻¹ ∧ z+z⁻¹=x+x⁻¹ := by
  obtain ⟨t,ht,htr⟩ := odd_extremal_primitive_trace hd hodd
  have hd6 : d≠6 := by obtain ⟨v,hv⟩ := hodd; omega
  obtain ⟨Y,Z,hY,hZ,hrel,hyt,hzt,_⟩ :=
    primitive_pair_trace_transport (by omega) hN hx ht hy hz
  have heT := hrel he
  obtain ⟨hY1,hYn,_,hZn⟩ := primitive_diagonal_no_endpoints hd hd6 hN ht hY hZ heT
  have hN2 : 2<N := root_nonendpoint_order_gt_two hN hY hY1 hYn
  have hYl := root_trace_grid_lower hN2.le hEven hY hYn
  have hZl := root_trace_grid_lower hN2.le hEven hZ hZn
  have hr : 2*(t+t⁻¹).re=(Y+Y⁻¹).re+(Z+Z⁻¹).re := by
    simpa using congrArg Complex.re heT
  have hNd' : N=2*d := by
    by_contra hn
    have hc := grid_cos_strict_mono_order hN2.le (show N<2*d by omega)
    rw [htr] at hr
    linarith
  have hYr : (Y+Y⁻¹).re=(t+t⁻¹).re := by rw [htr] at hr ⊢; rw [hNd'] at hYl hZl; linarith
  have hZr : (Z+Z⁻¹).re=(t+t⁻¹).re := by rw [htr] at hr ⊢; rw [hNd'] at hYl hZl; linarith
  exact ⟨hNd',hyt.mp (root_trace_eq_of_re_eq hN (by omega) hY ht.pow_eq_one hYr),
    hzt.mp (root_trace_eq_of_re_eq hN (by omega) hZ ht.pow_eq_one hZr)⟩

theorem equal_trace_two_roots {x y : ℂ} (hx : x≠0) (hy : y≠0)
    (he : y+y⁻¹=x+x⁻¹) : y=x ∨ y=x⁻¹ := by
  have hf : (y-x)*(y-x⁻¹)=0 := by
    calc
      (y-x)*(y-x⁻¹)=y*(y+y⁻¹-(x+x⁻¹)) := by field_simp; ring
      _=0 := by rw [he,sub_self,mul_zero]
  rcases mul_eq_zero.mp hf with hh|hh
  · exact Or.inl (sub_eq_zero.mp hh)
  · exact Or.inr (sub_eq_zero.mp hh)

/-- The exact two allowable grid angles at the first diagonal order.
This is a statement about each of the two grid variables separately. -/
theorem primitive_diagonal_two_roots {d : ℕ} (hd : 5≤d) (hd6 : d≠6)
    {x y z : ℂ} (hx : IsPrimitiveRoot x d) (hy : y^d=1) (hz : z^d=1)
    (he : 2*(x+x⁻¹)=(y+y⁻¹)+(z+z⁻¹)) :
    (y=x ∨ y=x⁻¹) ∧ (z=x ∨ z=x⁻¹) := by
  obtain ⟨_,hyx,hzx⟩ := primitive_diagonal_first_grid hd hd6 (by omega) le_rfl hx hy hz he
  have hx0 := hx.ne_zero (by omega)
  have hy0 : y≠0 := by intro hh; rw [hh,zero_pow (by omega)] at hy; exact zero_ne_one hy
  have hz0 : z≠0 := by intro hh; rw [hh,zero_pow (by omega)] at hz; exact zero_ne_one hz
  exact ⟨equal_trace_two_roots hx0 hy0 hyx,equal_trace_two_roots hx0 hz0 hzx⟩

end
end LinIsing.UISDC.Radial.Diagonal

/- PrimitiveParity -/
namespace LinIsing.UISDC.Radial.Diagonal
noncomputable section
set_option maxHeartbeats 1800000

theorem even_lcm_two {d : ℕ} (hd : Even d) : Nat.lcm d 2=d :=
  Nat.lcm_eq_left_iff_dvd.mpr (even_iff_two_dvd.mp hd)

theorem odd_lcm_two {d : ℕ} (hd : Odd d) : Nat.lcm d 2=2*d := by
  rw [(Nat.coprime_two_right.mpr hd).lcm_eq_mul,Nat.mul_comm]

theorem primitive_diagonal_first_lcm_grid {d N : ℕ} (hd : 5≤d) (hd6 : d≠6)
    (hN : 0<N) (hEven : Even N) (hNd : N≤Nat.lcm d 2) {x y z : ℂ}
    (hx : IsPrimitiveRoot x d) (hy : y^N=1) (hz : z^N=1)
    (he : 2*(x+x⁻¹)=(y+y⁻¹)+(z+z⁻¹)) :
    N=Nat.lcm d 2 ∧ y+y⁻¹=x+x⁻¹ ∧ z+z⁻¹=x+x⁻¹ := by
  rcases Nat.even_or_odd d with hev|hod
  · rw [even_lcm_two hev] at hNd ⊢
    exact primitive_diagonal_first_grid hd hd6 hN hNd hx hy hz he
  · rw [odd_lcm_two hod] at hNd ⊢
    exact primitive_diagonal_first_even_grid hd hod hN hEven hNd hx hy hz he

theorem primitive_diagonal_lower_grid_empty {d N : ℕ} (hd : 5≤d) (hd6 : d≠6)
    (hN : 0<N) (hNd : N<d) {x : ℂ} (hx : IsPrimitiveRoot x d) :
    ¬ ∃ y z : ℂ,y^N=1 ∧ z^N=1 ∧ 2*(x+x⁻¹)=(y+y⁻¹)+(z+z⁻¹) := by
  rintro ⟨y,z,hy,hz,he⟩
  have hh := (primitive_diagonal_first_grid hd hd6 hN hNd.le hx hy hz he).1
  omega

theorem primitive_diagonal_lower_even_grid_empty {d N : ℕ} (hd : 5≤d) (hd6 : d≠6)
    (hN : 0<N) (hEven : Even N) (hNd : N<Nat.lcm d 2) {x : ℂ}
    (hx : IsPrimitiveRoot x d) :
    ¬ ∃ y z : ℂ,y^N=1 ∧ z^N=1 ∧ 2*(x+x⁻¹)=(y+y⁻¹)+(z+z⁻¹) := by
  rintro ⟨y,z,hy,hz,he⟩
  have hh := (primitive_diagonal_first_lcm_grid hd hd6 hN hEven hNd.le hx hy hz he).1
  omega

theorem primitive_root_ne_inverse {d : ℕ} (hd : 3≤d) {x : ℂ}
    (hx : IsPrimitiveRoot x d) : x≠x⁻¹ := by
  intro he
  have hx0 := hx.ne_zero (by omega)
  have hp : x^2=1 := by
    have hh := congrArg (fun z : ℂ => x*z) he
    rw [mul_inv_cancel₀ hx0] at hh
    simpa only [sq] using hh
  have hdiv := (hx.pow_eq_one_iff_dvd 2).mp hp
  have hle := Nat.le_of_dvd (by norm_num) hdiv
  omega

theorem primitive_diagonal_center_iff {d : ℕ} (hd : 5≤d) (hd6 : d≠6)
    {x y : ℂ} (hx : IsPrimitiveRoot x d) :
    (y^d=1 ∧ ∃ z : ℂ,z^d=1 ∧ 2*(x+x⁻¹)=(y+y⁻¹)+(z+z⁻¹)) ↔
      y=x ∨ y=x⁻¹ := by
  constructor
  · rintro ⟨hy,z,hz,he⟩
    exact (primitive_diagonal_two_roots hd hd6 hx hy hz he).1
  · intro he
    rcases he with he|he
    · rw [he]
      exact ⟨hx.pow_eq_one,x,hx.pow_eq_one,by ring⟩
    · rw [he]
      exact ⟨by rw [inv_pow,hx.pow_eq_one,inv_one],x,hx.pow_eq_one,by rw [inv_inv];ring⟩

theorem primitive_diagonal_even_center_iff {d : ℕ} (hd : 5≤d) (hd6 : d≠6)
    {x y : ℂ} (hx : IsPrimitiveRoot x d) :
    (y^(Nat.lcm d 2)=1 ∧ ∃ z : ℂ,z^(Nat.lcm d 2)=1 ∧
      2*(x+x⁻¹)=(y+y⁻¹)+(z+z⁻¹)) ↔ y=x ∨ y=x⁻¹ := by
  have hn : 0<Nat.lcm d 2 := Nat.lcm_pos (by omega) (by norm_num)
  have hev : Even (Nat.lcm d 2) := even_iff_two_dvd.mpr (Nat.dvd_lcm_right d 2)
  have hxN : x^(Nat.lcm d 2)=1 := (hx.pow_eq_one_iff_dvd _).mpr (Nat.dvd_lcm_left d 2)
  constructor
  · rintro ⟨hy,z,hz,he⟩
    have hyx := (primitive_diagonal_first_lcm_grid hd hd6 hn hev le_rfl hx hy hz he).2.1
    have hy0 : y≠0 := by intro hh; rw [hh,zero_pow hn.ne'] at hy; exact zero_ne_one hy
    exact equal_trace_two_roots (hx.ne_zero (by omega)) hy0 hyx
  · intro he
    rcases he with he|he
    · rw [he]
      exact ⟨hxN,x,hxN,by ring⟩
    · rw [he]
      exact ⟨by rw [inv_pow,hxN,inv_one],x,hxN,by rw [inv_inv];ring⟩

end
end LinIsing.UISDC.Radial.Diagonal

/- PrimitiveArcGrid -/
namespace LinIsing.UISDC.Radial.Diagonal
noncomputable section
set_option maxHeartbeats 1800000

def integerGridAngle (N : ℕ) (k : ℤ) : ℝ := (2*Real.pi/N)*k

def integerGridRoot (N : ℕ) (k : ℤ) : ℂ := gridRoot N 1^k

theorem integerGridRoot_exp (N : ℕ) (k : ℤ) :
    integerGridRoot N k=Complex.exp ((integerGridAngle N k : ℂ)*Complex.I) := by
  rw [integerGridRoot,gridRoot,←Complex.exp_int_mul]
  congr 1
  simp only [gridAngle,integerGridAngle,Nat.cast_one,mul_one,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_intCast,Complex.ofReal_ofNat]
  ring

theorem integerGridRoot_eq_one_iff {N : ℕ} (hN : 0<N) (k : ℤ) :
    integerGridRoot N k=1 ↔ (N : ℤ)∣k :=
  (gridRoot_primitive hN (Nat.coprime_one_left N)).zpow_eq_one_iff_dvd k

theorem integerGridRoot_primitive {N : ℕ} (hN : 0<N) {k : ℤ}
    (hk : k.natAbs.Coprime N) : IsPrimitiveRoot (integerGridRoot N k) N := by
  apply (gridRoot_primitive hN (Nat.coprime_one_left N)).zpow_of_gcd_eq_one
  simpa only [Int.gcd_def,Int.natAbs_natCast] using hk

theorem integerGridRoot_pow {N : ℕ} (hN : 0<N) (k : ℤ) :
    integerGridRoot N k^N=1 := by
  rw [integerGridRoot,←zpow_natCast,←zpow_mul,mul_comm, zpow_mul,
    zpow_natCast,gridRoot_pow N 1 hN,one_zpow]

theorem integerGridRoot_even_nonendpoints {v : ℕ} (hv : 0<v) {k : ℤ}
    (hk : ¬(v : ℤ)∣k) : integerGridRoot (2*v) k≠1 ∧ integerGridRoot (2*v) k≠-1 := by
  have hN : 0<2*v := by omega
  constructor
  · intro hh
    have hdiv := (integerGridRoot_eq_one_iff hN k).mp hh
    apply hk
    exact dvd_trans (by exact_mod_cast (dvd_mul_left v 2)) hdiv
  · intro hh
    have hs : integerGridRoot (2*v) (2*k)=1 := by
      rw [integerGridRoot,show 2*k=k*2 by ring,zpow_mul,zpow_ofNat,
        show gridRoot (2*v) 1^k=integerGridRoot (2*v) k from rfl,hh]
      norm_num
    have hdiv := (integerGridRoot_eq_one_iff hN (2*k)).mp hs
    apply hk
    rw [Nat.cast_mul,Nat.cast_ofNat] at hdiv
    exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ)≠0)).mp hdiv

/-- Any predicate met by one of two consecutive integers gives a point
in every open real interval of length greater than twice the mesh. -/
theorem exists_integer_mesh_hit {h ell : ℝ} (hh : 0<h) (he : 2*h<ell)
    (a : ℝ) (P : ℤ→Prop) (hP : ∀ k,P k ∨ P (k+1)) :
    ∃ k : ℤ,a<h*k ∧ h*k<a+ell ∧ P k := by
  let k : ℤ := ⌊a/h⌋+1
  have hklo : a/h<(k : ℝ) := by
    exact Int.floor_lt.mp (show ⌊a/h⌋<k by dsimp [k];omega)
  have hkhi : (k : ℝ)≤a/h+1 := by
    dsimp [k]
    push_cast
    linarith [Int.floor_le (a/h)]
  have hlo : a<h*k := by
    have ht := (div_lt_iff₀ hh).mp hklo
    nlinarith only [ht]
  have hhi : h*k≤a+h := by
    have ht := mul_le_mul_of_nonneg_left hkhi hh.le
    have heq : h*(a/h+1)=a+h := by field_simp
    rwa [heq] at ht
  rcases hP k with hp|hp
  · exact ⟨k,hlo,by linarith,hp⟩
  · refine ⟨k+1,?_,?_,hp⟩ <;> push_cast <;> nlinarith only [hlo,hhi,hh,he]

theorem consecutive_not_dvd (q : ℕ) (hq : 2≤q) (k : ℤ) :
    ¬(q : ℤ)∣k ∨ ¬(q : ℤ)∣(k+1) := by
  by_cases hk : (q : ℤ)∣k
  · right
    intro hh
    have h1 : (q : ℤ)∣1 := by convert dvd_sub hh hk using 1; ring
    have hn : q∣1 := by exact_mod_cast h1
    have hle := Nat.le_of_dvd (by norm_num) hn
    omega
  · exact Or.inl hk

theorem every_arc_prime_power_grid {p m : ℕ} (hp : p.Prime) (_hm : 0<m)
    {ell : ℝ} (hell : 4*Real.pi/(p^m : ℕ)<ell) (a : ℝ) :
    ∃ k : ℤ,a < integerGridAngle (p^m) k ∧ integerGridAngle (p^m) k<a+ell ∧
      IsPrimitiveRoot (integerGridRoot (p^m) k) (p^m) := by
  have hN : 0<p^m := pow_pos hp.pos m
  have hstep : 0<2*Real.pi/(p^m : ℕ) := by positivity
  have hlen : 2*(2*Real.pi/(p^m : ℕ))<ell := by
    convert hell using 1; ring
  obtain ⟨k,hlo,hhi,hk⟩ := exists_integer_mesh_hit hstep hlen a
    (fun k => ¬(p : ℤ)∣k) (consecutive_not_dvd p hp.two_le)
  refine ⟨k,hlo,hhi,integerGridRoot_primitive hN ?_⟩
  exact hp.coprime_pow_of_not_dvd (fun hd => hk (Int.natCast_dvd.mpr hd))

theorem every_arc_ordinary_grid {N : ℕ} (hN : 2≤N) {ell : ℝ}
    (hell : 4*Real.pi/N<ell) (a : ℝ) :
    ∃ k : ℤ,a < integerGridAngle N k ∧ integerGridAngle N k<a+ell ∧
      integerGridRoot N k^N=1 ∧ integerGridRoot N k≠1 := by
  have hstep : 0<2*Real.pi/N := by positivity
  have hlen : 2*(2*Real.pi/N)<ell := by convert hell using 1; ring
  obtain ⟨k,hlo,hhi,hk⟩ := exists_integer_mesh_hit hstep hlen a
    (fun k => ¬(N : ℤ)∣k) (consecutive_not_dvd N hN)
  exact ⟨k,hlo,hhi,integerGridRoot_pow (by omega) k,
    fun he => hk ((integerGridRoot_eq_one_iff (by omega) k).mp he)⟩

theorem every_arc_even_grid {v : ℕ} (hv : 2≤v) {ell : ℝ}
    (hell : 4*Real.pi/(2*v : ℕ)<ell) (a : ℝ) :
    ∃ k : ℤ,a < integerGridAngle (2*v) k ∧ integerGridAngle (2*v) k<a+ell ∧
      integerGridRoot (2*v) k^(2*v)=1 ∧
      integerGridRoot (2*v) k≠1 ∧ integerGridRoot (2*v) k≠-1 := by
  have hstep : 0<2*Real.pi/(2*v : ℕ) := by positivity
  have hlen : 2*(2*Real.pi/(2*v : ℕ))<ell := by convert hell using 1; ring
  obtain ⟨k,hlo,hhi,hk⟩ := exists_integer_mesh_hit hstep hlen a
    (fun k => ¬(v : ℤ)∣k) (consecutive_not_dvd v hv)
  exact ⟨k,hlo,hhi,integerGridRoot_pow (by omega) k,integerGridRoot_even_nonendpoints (by omega) hk⟩

end
end LinIsing.UISDC.Radial.Diagonal

/- PrimitiveArcBudget -/
namespace LinIsing.UISDC.Radial.Diagonal
noncomputable section
open Filter
open scoped Topology
set_option maxHeartbeats 1800000

def diagonalOrder (N : ℕ) : ℕ := (N^2-1)/2

theorem diagonalOrder_odd {N : ℕ} (hN : Odd N) :
    (diagonalOrder N : ℝ)=((N : ℝ)^2-1)/2 := by
  obtain ⟨v,hv⟩ := hN
  have hsq : N^2=2*(2*v*(v+1))+1 := by rw [hv];ring
  have hj : diagonalOrder N=2*v*(v+1) := by unfold diagonalOrder;omega
  rw [hj,hv]
  push_cast
  ring

theorem diagonalOrder_even {N : ℕ} (hN : 0<N) (heven : Even N) :
    (diagonalOrder N : ℝ)=(N : ℝ)^2/2-1 := by
  obtain ⟨v,hv⟩ := heven
  have hv1 : 1≤v := by omega
  have hsq : N^2=2*(2*v^2) := by rw [hv];ring
  have hvp : 1≤2*v^2 := by nlinarith
  have hj : diagonalOrder N=2*v^2-1 := by unfold diagonalOrder;omega
  rw [hj,Nat.cast_sub hvp,hv]
  push_cast
  ring

theorem diagonalOrder_le_half_square (N : ℕ) :
    (diagonalOrder N : ℝ)≤(N : ℝ)^2/2 := by
  have hh : 2*diagonalOrder N≤N^2 := by
    have := Nat.div_mul_le_self (N^2-1) 2
    unfold diagonalOrder
    omega
  have hR : 2*(diagonalOrder N : ℝ)≤(N : ℝ)^2 := by exact_mod_cast hh
  linarith

theorem square_max_nonneg {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    (max a b)^2=max (a^2) (b^2) := by
  rcases le_total a b with hh|hh
  · rw [max_eq_right hh,max_eq_right ((sq_le_sq₀ ha hb).mpr hh)]
  · rw [max_eq_left hh,max_eq_left ((sq_le_sq₀ hb ha).mpr hh)]

theorem exists_permitted_power {p : ℝ} (hp : 1<p) (m0 : ℕ) (x : ℝ) :
    ∃ m : ℕ,m0≤m ∧ x<p^m ∧ p^m≤max (p^m0) (p*x) := by
  by_cases hsmall : x<p^m0
  · exact ⟨m0,le_rfl,hsmall,le_max_left _ _⟩
  · have hx0 : 1≤x := (one_le_pow₀ hp.le).trans (le_of_not_gt hsmall)
    obtain ⟨n,hn0,hn1⟩ := exists_nat_pow_near hx0 hp
    have hn : m0≤n+1 := by
      by_contra hh
      have hpow : p^(n+1)≤p^m0 := pow_le_pow_right₀ hp.le (by omega)
      linarith
    refine ⟨n+1,hn,hn1,?_⟩
    rw [pow_succ,mul_comm]
    exact (mul_le_mul_of_nonneg_left hn0 (by linarith)).trans (le_max_right _ _)

theorem exists_high_prime_power_budget {ell : ℝ} (hell : 0<ell) :
    ∃ m : ℕ,2≤m ∧ 4*Real.pi/(3^m : ℕ)<ell ∧
      (diagonalOrder (3^m) : ℝ)≤(max 81 (144*Real.pi^2/ell^2)-1)/2 := by
  obtain ⟨m,hm,hlo,hhi⟩ := exists_permitted_power (by norm_num : (1 : ℝ)<3) 2 (4*Real.pi/ell)
  have hp : (0 : ℝ)<3^m := by positivity
  have hodd : Odd (3^m : ℕ) := (show Odd (3 : ℕ) from ⟨1,by norm_num⟩).pow
  refine ⟨m,hm,?_,?_⟩
  · push_cast
    apply (div_lt_iff₀ hp).mpr
    have hh := (div_lt_iff₀ hell).mp hlo
    nlinarith only [hh]
  · rw [diagonalOrder_odd hodd]
    have hbound : ((3^m : ℕ) : ℝ)^2≤max 81 (144*Real.pi^2/ell^2) := by
      have hs := sq_le_sq₀ hp.le (le_max_of_le_left (by norm_num)) |>.mpr hhi
      have heq : (max ((3 : ℝ)^2) (3*(4*Real.pi/ell)))^2=
          max 81 (144*Real.pi^2/ell^2) := by
        rw [square_max_nonneg (by norm_num) (by positivity)]
        congr 1
        · norm_num
        · field_simp;ring
      exact_mod_cast heq ▸ hs
    linarith

theorem exists_low_prime_power_budget {ell : ℝ} (hell : 0<ell) :
    ∃ m : ℕ,3≤m ∧ 4*Real.pi/(2^m : ℕ)<ell ∧
      (diagonalOrder (2^m) : ℝ)≤max 32 (32*Real.pi^2/ell^2)-1 := by
  obtain ⟨m,hm,hlo,hhi⟩ := exists_permitted_power (by norm_num : (1 : ℝ)<2) 3 (4*Real.pi/ell)
  have hp : (0 : ℝ)<2^m := by positivity
  have hN : 0<(2^m : ℕ) := by positivity
  have hev : Even (2^m : ℕ) := (show Even (2 : ℕ) from ⟨1,by norm_num⟩).pow_of_ne_zero (by omega)
  refine ⟨m,hm,?_,?_⟩
  · push_cast
    apply (div_lt_iff₀ hp).mpr
    have hh := (div_lt_iff₀ hell).mp hlo
    nlinarith only [hh]
  · rw [diagonalOrder_even hN hev]
    have hs := sq_le_sq₀ hp.le (le_max_of_le_left (by norm_num)) |>.mpr hhi
    have heq : (max ((2 : ℝ)^3) (2*(4*Real.pi/ell)))^2=
        2*max 32 (32*Real.pi^2/ell^2) := by
      rw [square_max_nonneg (by norm_num) (by positivity),mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ)≤2)]
      congr 1
      · norm_num
      · field_simp;ring
    rw [heq] at hs
    push_cast
    nlinarith only [hs]

end
end LinIsing.UISDC.Radial.Diagonal

/- PrimitiveArcAsymptotic -/
namespace LinIsing.UISDC.Radial.Diagonal
noncomputable section
open Filter Set
open scoped Topology
set_option maxHeartbeats 1800000

def congruenceGrid (q r : ℕ) (x : ℝ) : ℕ := q*(⌊max 13 x/q⌋₊+1)+r

theorem congruenceGrid_bounds {q r : ℕ} (hq : 0<q) (hr : r<q) (x : ℝ) :
    congruenceGrid q r x%q=r ∧ 13≤congruenceGrid q r x ∧
      x<(congruenceGrid q r x : ℝ) ∧
      (congruenceGrid q r x : ℝ)≤max 13 x+q+r := by
  have hqR : (0 : ℝ)<q := by exact_mod_cast hq
  have hmax : 0≤max 13 x := (by norm_num : (0 : ℝ)≤13).trans (le_max_left _ _)
  have hfloor := Nat.floor_le (div_nonneg hmax hqR.le)
  have hceil := Nat.lt_floor_add_one (max 13 x/q)
  have hlo : max 13 x<(congruenceGrid q r x : ℝ) := by
    have ht := (div_lt_iff₀ hqR).mp hceil
    dsimp only [congruenceGrid]
    push_cast
    nlinarith only [ht,show (0 : ℝ)≤r from Nat.cast_nonneg r]
  have hhi : (congruenceGrid q r x : ℝ)≤max 13 x+q+r := by
    have ht := (le_div_iff₀ hqR).mp hfloor
    dsimp only [congruenceGrid]
    push_cast
    nlinarith only [ht]
  refine ⟨?_,?_,(le_max_right _ _).trans_lt hlo,hhi⟩
  · simp [congruenceGrid,Nat.add_mod,Nat.mod_eq_of_lt hr]
  · have hh : (13 : ℝ)<congruenceGrid q r x := (le_max_left _ _).trans_lt hlo
    exact_mod_cast hh.le

theorem least_congruence_grid {q r : ℕ} (hq : 0<q) (hr : r<q) (x : ℝ) :
    ∃ n : ℕ,n%q=r ∧ 13≤n ∧ x<(n:ℝ) ∧ (n:ℝ)≤max 13 x+q+r ∧
      ∀ k : ℕ,k%q=r → 13≤k → x<(k:ℝ) → n≤k := by
  classical
  let P:=fun k : ℕ => k%q=r ∧ 13≤k ∧ x<(k:ℝ)
  obtain ⟨hc,hm,hx,hb⟩:=congruenceGrid_bounds hq hr x
  have hW : P (congruenceGrid q r x):=⟨hc,hm,hx⟩
  have he : ∃ k,P k:=⟨_,hW⟩
  obtain ⟨hn,hm',hx'⟩:=Nat.find_spec he
  have hmin:=Nat.find_min' he hW
  exact ⟨Nat.find he,hn,hm',hx',(by exact_mod_cast hmin : (Nat.find he:ℝ)≤congruenceGrid q r x).trans hb,
    fun k hk h13 hgt => Nat.find_min' he (show P k from ⟨hk,h13,hgt⟩)⟩

/-- Uniform in the arc position, and with the small-length threshold
chosen before the length or the grid. -/
theorem exists_asymptotic_congruence_budget {q r : ℕ} (hq : 0<q) (hr : r<q)
    {eta : ℝ} (heta : 0<eta) :
    ∃ delta : ℝ,0<delta ∧ ∀ ell∈Ioo 0 delta,
      ∃ N : ℕ,N%q=r ∧ 13≤N ∧ 4*Real.pi/N<ell ∧
        (diagonalOrder N : ℝ)≤(8*Real.pi^2+eta)/ell^2 := by
  let C : ℝ := q+r
  have hC : 0≤C := by dsimp [C];positivity
  have hc : ContinuousAt (fun ell : ℝ => (4*Real.pi+C*ell)^2/2) 0 := by fun_prop
  have hev : ∀ᶠ ell : ℝ in 𝓝 (0 : ℝ),
      (4*Real.pi+C*ell)^2/2<8*Real.pi^2+eta := by
    apply hc.eventually (Iio_mem_nhds ?_)
    dsimp
    nlinarith only [heta]
  obtain ⟨d,hd,hdb⟩ := Metric.eventually_nhds_iff.mp hev
  let delta := min d (4*Real.pi/13)
  have hdelta : 0<delta := lt_min hd (by positivity)
  refine ⟨delta,hdelta,?_⟩
  intro ell hell
  obtain ⟨N,hNr,hN13,hNlo,hNhi,_⟩ := least_congruence_grid hq hr (4*Real.pi/ell)
  have hx : 13≤4*Real.pi/ell := by
    apply (le_div_iff₀ hell.1).mpr
    have ht := hell.2.trans_le (min_le_right d (4*Real.pi/13))
    have hh := (lt_div_iff₀ (by norm_num : (0 : ℝ)<13)).mp ht
    linarith
  rw [max_eq_right hx] at hNhi
  have hN0 : (0 : ℝ)<N := by exact_mod_cast (show 0<N by omega)
  refine ⟨N,hNr,hN13,?_,?_⟩
  · apply (div_lt_iff₀ hN0).mpr
    have ht := (div_lt_iff₀ hell.1).mp hNlo
    nlinarith only [ht]
  · have hlim := hdb (show ell∈Metric.ball 0 d from by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hell.1]
        exact hell.2.trans_le (min_le_left _ _))
    have hnell : (N : ℝ)*ell≤4*Real.pi+C*ell := by
      have ht := (le_div_iff₀ hell.1).mp (show (N : ℝ)≤(4*Real.pi+C*ell)/ell from by
        calc (N : ℝ)≤4*Real.pi/ell+q+r := hNhi
             _=(4*Real.pi+C*ell)/ell := by dsimp [C];field_simp [hell.1.ne'];ring)
      exact ht
    have hn0 : 0≤(N : ℝ)*ell := mul_nonneg hN0.le hell.1.le
    have hR0 : 0≤4*Real.pi+C*ell := add_nonneg (by positivity) (mul_nonneg hC hell.1.le)
    have hsq := (sq_le_sq₀ hn0 hR0).mpr hnell
    apply (le_div_iff₀ (sq_pos_of_pos hell.1)).mpr
    have hbase := mul_le_mul_of_nonneg_right (diagonalOrder_le_half_square N)
      (sq_nonneg ell)
    nlinarith only [hsq,hbase,hlim.le]

end
end LinIsing.UISDC.Radial.Diagonal

/- PrimitiveArcOrders -/
namespace LinIsing.UISDC.Radial.Diagonal
noncomputable section
open Set
set_option maxHeartbeats 1800000

theorem high_grid_divisor_admissible {N d : ℕ} (hN : N%6=1)
    (hd : d∣N) (hd1 : d≠1) : Odd d ∧ 5≤d := by
  have hd5 : 5≤d := by
    by_contra hh
    have hm := Nat.mod_eq_zero_of_dvd hd
    interval_cases d <;> norm_num at * <;> omega
  have hodd : Odd d := by
    rcases Nat.even_or_odd d with hev|ho
    · have hh := Nat.mod_eq_zero_of_dvd ((even_iff_two_dvd.mp hev).trans hd)
      omega
    · exact ho
  exact ⟨hodd,hd5⟩

theorem low_grid_divisor_admissible {N d : ℕ} (hN : N%12=2)
    (hd : d∣N) (hd1 : d≠1) (hd2 : d≠2) :
    5≤d ∧ d≠6 ∧ Nat.lcm d 2∣N := by
  have hd5 : 5≤d := by
    by_contra hh
    have hm := Nat.mod_eq_zero_of_dvd hd
    interval_cases d <;> norm_num at * <;> omega
  have hd6 : d≠6 := by
    intro he
    rw [he] at hd
    have hh := Nat.mod_eq_zero_of_dvd hd
    omega
  have hN2 : 2∣N := Nat.dvd_of_mod_eq_zero (by omega)
  exact ⟨hd5,hd6,Nat.lcm_dvd hd hN2⟩

theorem high_grid_root_admissible {N : ℕ} (hN : N%6=1) (hN0 : 0<N)
    {x : ℂ} (hx : x^N=1) (hx1 : x≠1) :
    ∃ d : ℕ,5≤d ∧ Odd d ∧ d∣N ∧ IsPrimitiveRoot x d := by
  obtain ⟨d,hd0,hprim⟩ := IsPrimitiveRoot.exists_pos hx hN0.ne'
  have hd := (hprim.pow_eq_one_iff_dvd N).mp hx
  have hd1 : d≠1 := by intro he; rw [he] at hprim; exact hx1 (by simpa using hprim.pow_eq_one)
  obtain ⟨hodd,hd5⟩ := high_grid_divisor_admissible hN hd hd1
  exact ⟨d,hd5,hodd,hd,hprim⟩

theorem low_grid_root_admissible {N : ℕ} (hN : N%12=2) (hN0 : 0<N)
    {x : ℂ} (hx : x^N=1) (hx1 : x≠1) (hxn : x≠-1) :
    ∃ d : ℕ,5≤d ∧ d≠6 ∧ Nat.lcm d 2∣N ∧ IsPrimitiveRoot x d := by
  obtain ⟨d,hd0,hprim⟩ := IsPrimitiveRoot.exists_pos hx hN0.ne'
  have hd := (hprim.pow_eq_one_iff_dvd N).mp hx
  have hd1 : d≠1 := by intro he; rw [he] at hprim; exact hx1 (by simpa using hprim.pow_eq_one)
  have hd2 : d≠2 := by
    intro he
    rw [he] at hprim
    rcases sq_eq_one_iff.mp hprim.pow_eq_one with hh|hh
    · exact hx1 hh
    · exact hxn hh
  obtain ⟨hd5,hd6,hdN⟩ := low_grid_divisor_admissible hN hd hd1 hd2
  exact ⟨d,hd5,hd6,hdN,hprim⟩

theorem diagonalOrder_mono {n N : ℕ} (h : n≤N) : diagonalOrder n≤diagonalOrder N := by
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_left h 2) 1)

/-- The original 8 pi squared HT arithmetic budget, with every point
represented by its literal exterior angle in the given open arc. -/
theorem every_short_arc_high_admissible {eta : ℝ} (heta : 0<eta) :
    ∃ delta : ℝ,0<delta ∧ ∀ ell∈Ioo 0 delta,∀ a : ℝ,
      ∃ d : ℕ,∃ θ : ℝ,5≤d ∧ Odd d ∧ a<θ ∧ θ<a+ell ∧
        IsPrimitiveRoot (Complex.exp ((θ : ℂ)*Complex.I)) d ∧
        (diagonalOrder d : ℝ)≤(8*Real.pi^2+eta)/ell^2 := by
  obtain ⟨delta,hd,hbudget⟩ := exists_asymptotic_congruence_budget
    (q := 6) (r := 1) (by norm_num) (by norm_num) heta
  refine ⟨delta,hd,?_⟩
  intro ell hell a
  obtain ⟨N,hN,hN13,hlen,horder⟩ := hbudget ell hell
  obtain ⟨k,hlo,hhi,hpow,hne⟩ := every_arc_ordinary_grid (by omega : 2≤N) hlen a
  obtain ⟨d,hd5,hodd,hdN,hprim⟩ := high_grid_root_admissible hN (by omega) hpow hne
  refine ⟨d,integerGridAngle N k,hd5,hodd,hlo,hhi,?_,?_⟩
  · rwa [integerGridRoot_exp] at hprim
  · have hle := diagonalOrder_mono (Nat.le_of_dvd (by omega) hdN)
    exact (show (diagonalOrder d : ℝ)≤diagonalOrder N by exact_mod_cast hle).trans horder

/-- The corresponding LT statement retains its first EVEN order lcm(d,2),
not d, and explicitly excludes the exceptional order six. -/
theorem every_short_arc_low_admissible {eta : ℝ} (heta : 0<eta) :
    ∃ delta : ℝ,0<delta ∧ ∀ ell∈Ioo 0 delta,∀ a : ℝ,
      ∃ d : ℕ,∃ θ : ℝ,5≤d ∧ d≠6 ∧ a<θ ∧ θ<a+ell ∧
        IsPrimitiveRoot (Complex.exp ((θ : ℂ)*Complex.I)) d ∧
        (diagonalOrder (Nat.lcm d 2) : ℝ)≤(8*Real.pi^2+eta)/ell^2 := by
  obtain ⟨delta,hd,hbudget⟩ := exists_asymptotic_congruence_budget
    (q := 12) (r := 2) (by norm_num) (by norm_num) heta
  refine ⟨delta,hd,?_⟩
  intro ell hell a
  obtain ⟨N,hN,hN13,hlen,horder⟩ := hbudget ell hell
  have hev : Even N := even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero (by omega))
  obtain ⟨v,hv⟩ := hev
  have hNv : N=2*v := by omega
  have hv2 : 2≤v := by omega
  obtain ⟨k,hlo,hhi,hpow,hne,hnen⟩ := every_arc_even_grid hv2 (by simpa only [←hNv] using hlen) a
  rw [←hNv] at hlo hhi hpow hne hnen
  obtain ⟨d,hd5,hd6,hdN,hprim⟩ := low_grid_root_admissible hN (by omega) hpow hne hnen
  refine ⟨d,integerGridAngle N k,hd5,hd6,hlo,hhi,?_,?_⟩
  · rwa [integerGridRoot_exp] at hprim
  · have hle := diagonalOrder_mono (Nat.le_of_dvd (by omega) hdN)
    exact (show (diagonalOrder (Nat.lcm d 2) : ℝ)≤diagonalOrder N by exact_mod_cast hle).trans horder

end
end LinIsing.UISDC.Radial.Diagonal

/- PrimitiveArcExplicit -/
namespace LinIsing.UISDC.Radial.Diagonal
noncomputable section
set_option maxHeartbeats 1800000

theorem every_arc_high_prime_power {ell : ℝ} (hell : 0<ell) :
    ∃ m : ℕ,2≤m ∧
      (diagonalOrder (3^m) : ℝ)≤(max 81 (144*Real.pi^2/ell^2)-1)/2 ∧
      ∀ a : ℝ,∃ θ : ℝ,a<θ ∧ θ<a+ell ∧
        IsPrimitiveRoot (Complex.exp ((θ : ℂ)*Complex.I)) (3^m) := by
  obtain ⟨m,hm,hlen,hbudget⟩ := exists_high_prime_power_budget hell
  refine ⟨m,hm,hbudget,?_⟩
  intro a
  obtain ⟨k,hlo,hhi,hprim⟩ := every_arc_prime_power_grid
    (p := 3) (m := m) Nat.prime_three (by omega) hlen a
  exact ⟨integerGridAngle (3^m) k,hlo,hhi,by rwa [integerGridRoot_exp] at hprim⟩

theorem every_arc_low_prime_power {ell : ℝ} (hell : 0<ell) :
    ∃ m : ℕ,3≤m ∧
      (diagonalOrder (2^m) : ℝ)≤max 32 (32*Real.pi^2/ell^2)-1 ∧
      ∀ a : ℝ,∃ θ : ℝ,a<θ ∧ θ<a+ell ∧
        IsPrimitiveRoot (Complex.exp ((θ : ℂ)*Complex.I)) (2^m) := by
  obtain ⟨m,hm,hlen,hbudget⟩ := exists_low_prime_power_budget hell
  refine ⟨m,hm,hbudget,?_⟩
  intro a
  obtain ⟨k,hlo,hhi,hprim⟩ := every_arc_prime_power_grid
    (p := 2) (m := m) Nat.prime_two (by omega) hlen a
  exact ⟨integerGridAngle (2^m) k,hlo,hhi,by rwa [integerGridRoot_exp] at hprim⟩

end
end LinIsing.UISDC.Radial.Diagonal

