import IsingCommon.UISDCLocalRadialTargets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.NormalizedTrace
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
import IsingCommon.UISDCEqualProofFinite
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.Order.Floor.Semiring

/-! UISDC 1787–1797, 1838–1855 and 1911–1919. Noncriticality and
nonvanishing for both quadrants of the odd family and for the acute even
family. All powers and gamma factors are those of the approved target. -/
noncomputable section
namespace LinIsing.UISDC.Radial
open Set Complex
open IsingManuscript.UISDC
open scoped BigOperators

theorem angle_between {p a : ℕ} (ha : 0 < a) (hap : 2*a < p) :
    0 < angle p a ∧ angle p a < Real.pi := by
  have hp : 0 < p := by omega
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hab : (2 : ℝ) * a < p := by exact_mod_cast hap
  unfold angle
  refine ⟨by positivity, (div_lt_iff₀ hp').mpr ?_⟩
  nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hab)]

theorem strict_cos_bounds {x : ℝ} (hx : 0 < x) (hπ : x < Real.pi) :
    -1 < Real.cos x ∧ Real.cos x < 1 := by
  constructor
  · simpa only [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi hx.le le_rfl hπ
  · simpa only [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) hπ.le hx

theorem selected_energy_and_curvature {D : PrimeFamily} (hD : Admissible D) :
    -2 < E D ∧ E D < 2 ∧ E D ≠ 0 ∧ H D ≠ 0 ∧
      (D.high = false → 0 < H D) := by
  rcases hD with ⟨_,_,ha,ha',hb,hb',_,hbranch⟩
  obtain ⟨ha₀,haπ⟩ := angle_between ha ha'
  obtain ⟨hb₀,hbπ⟩ := angle_between hb hb'
  obtain ⟨hca,hca'⟩ := strict_cos_bounds ha₀ haπ
  obtain ⟨hcb,hcb'⟩ := strict_cos_bounds hb₀ hbπ
  have hprod : Real.cos (angle D.p D.a) * Real.cos (angle D.p D.b) < 1 := by
    have h₁ := abs_lt.mpr ⟨hca,hca'⟩
    have h₂ := abs_lt.mpr ⟨hcb,hcb'⟩
    exact (le_abs_self _).trans_lt (by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right h₁.le (abs_nonneg _)).trans_lt (by simpa using h₂))
  have hsign : (0 < E D) ∨ (D.high = true ∧ E D < 0) := by
    rcases hbranch with h|h
    · left
      exact add_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],h.1⟩)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],h.2⟩)
    · right
      exact ⟨h.1,add_neg
        (Real.cos_neg_of_pi_div_two_lt_of_lt h.2.1 (by linarith [Real.pi_pos]))
        (Real.cos_neg_of_pi_div_two_lt_of_lt h.2.2 (by linarith [Real.pi_pos]))⟩
  have he : E D ≠ 0 := hsign.elim (fun h => h.ne') (fun h => h.2.ne)
  refine ⟨by unfold E; linarith, by unfold E; linarith, he,
    mul_ne_zero he (sub_pos.mpr hprod).ne', ?_⟩
  intro hlow
  rcases hsign with h|h
  · exact mul_pos h (sub_pos.mpr hprod)
  · simp [hlow] at h

theorem selected_zeta_data {D : PrimeFamily} (hD : Admissible D) :
    (zeta D).re = E D/2 ∧ (zeta D).im = Real.sin (theta D) ∧
      0 < Real.sin (theta D) ∧ zeta D ^ 4 ≠ 1 := by
  obtain ⟨hlo,hhi,he,_,_⟩ := selected_energy_and_curvature hD
  have hθ₀ : 0 < theta D := Real.arccos_pos.mpr (by linarith)
  have hθπ : theta D < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hcos : Real.cos (theta D) = E D / 2 := Real.cos_arccos (by linarith) (by linarith)
  have hsin : 0 < Real.sin (theta D) := Real.sin_pos_of_pos_of_lt_pi hθ₀ hθπ
  have hr : (zeta D).re = E D / 2 := (Complex.exp_ofReal_mul_I_re _).trans hcos
  have hi : (zeta D).im = Real.sin (theta D) := Complex.exp_ofReal_mul_I_im _
  refine ⟨hr,hi,hsin,?_⟩
  intro hh
  have hf : (zeta D ^ 2 - 1) * (zeta D ^ 2 + 1) = 0 := by
    linear_combination hh
  have him : (zeta D ^ 2).im = 0 := by
    rcases mul_eq_zero.mp hf with h|h
    · rw [sub_eq_zero.mp h]; rfl
    · have hs : zeta D ^ 2 = -1 := by linear_combination h
      rw [hs]; simp
  have hred : (E D) * Real.sin (theta D) = 0 := by
    rw [pow_two, Complex.mul_im,hr,hi] at him
    linarith
  exact (mul_ne_zero he hsin.ne') hred

theorem selected_particle_ge {D : PrimeFamily} (hD : Admissible D) : 2 ≤ particle D := by
  have hp := hD.2.1
  unfold particle
  split <;> omega

theorem radial_gamma_parameter_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (radialDerivativeOrder n : ℝ)+1-Negative.alpha n := by
  have h₁ : 1 ≤ n^2 := by nlinarith
  have hh : n^2-1 < 2*(radialDerivativeOrder n+1) := by
    unfold radialDerivativeOrder
    omega
  have h' : ((n^2-1 : ℕ) : ℝ) < 2*((radialDerivativeOrder n : ℝ)+1) := by exact_mod_cast hh
  rw [Nat.cast_sub h₁, Nat.cast_pow, Nat.cast_one] at h'
  unfold Negative.alpha
  linarith

theorem selected_amplitudes_ne_zero {D : PrimeFamily} (hD : Admissible D) :
    firstChartAmplitude D ≠ 0 ∧ physicalAmplitude D ≠ 0 := by
  obtain ⟨_,_,hsin,haxis⟩ := selected_zeta_data hD
  have hn := selected_particle_ge hD
  have hnr : (0 : ℝ) < particle D := by exact_mod_cast (show 0 < particle D by omega)
  have hH := (selected_energy_and_curvature hD).2.2.2.1
  have hζ : zeta D ≠ 0 := Complex.exp_ne_zero _
  have hg := Real.Gamma_pos_of_pos (radial_gamma_parameter_pos hn)
  have hP : 0 < Negative.factorialProduct (particle D) := by
    apply Finset.prod_pos
    intro i _
    positivity
  have hden : (-Complex.I * (H D : ℂ)) ^ (Negative.alpha (particle D) : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hH)))
  have hnPow := Real.rpow_pos_of_pos hnr (Negative.alpha (particle D)-3/2)
  have hsPow := Real.rpow_pos_of_pos hsin (Negative.alpha (particle D)-1)
  have hpPow := Real.rpow_pos_of_pos Real.pi_pos (((particle D:ℝ)-1)/2)
  have hI : (Complex.I^((particle D)^2))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
  have ham : firstChartAmplitude D ≠ 0 := by
    unfold firstChartAmplitude
    exact div_ne_zero (by
      apply_rules [hI,mul_ne_zero, pow_ne_zero, Complex.I_ne_zero,
        neg_ne_zero.mpr one_ne_zero, Complex.ofReal_ne_zero.mpr hg.ne',
        Complex.ofReal_ne_zero.mpr hP.ne', Complex.ofReal_ne_zero.mpr hnPow.ne',
        Complex.ofReal_ne_zero.mpr hsPow.ne', Complex.exp_ne_zero])
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hpPow.ne') hden)
  have hbin : 1-(zeta D^4)⁻¹ ≠ 0 := by
    intro h
    exact haxis (inv_eq_one.mp (sub_eq_zero.mp h).symm)
  have hp : pFactor D.high (zeta D) ≠ 0 := by
    apply mul_ne_zero
    · split <;> first | exact hζ | exact one_ne_zero
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl hbin)
  exact ⟨ham, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hζ)) hp) ham⟩

end LinIsing.UISDC.Radial

/-! UISDC 1808–1831. Conjugates in the real cyclotomic subfield, the
integer norm and AM–GM, a Chinese-remainder automorphism of the compositum,
and the actual polynomial relation for the positive half-grid. -/
namespace LinIsing.UISDC.Radial.Arithmetic
noncomputable section
open Polynomial IntermediateField Complex
open scoped IntermediateField BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem isotropic_root_adjoin_cyclotomic {N : ℕ} (hN : 0 < N)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) :
    IsCyclotomicExtension {N} ℚ (IntermediateField.adjoin ℚ {ζ}) := by
  let : NeZero N := ⟨hN.ne'⟩
  have hi : IsIntegral ℚ ζ := (hζ.isIntegral hN).tower_top
  change IsCyclotomicExtension {N} ℚ
    (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic]
  exact hζ.adjoin_isCyclotomicExtension ℚ

theorem exists_isotropic_cyclotomic_power_automorphism {N k : ℕ}
    (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hk : k.Coprime N) :
    ∃ f : (IntermediateField.adjoin ℚ {ζ}) ≃ₐ[ℚ]
        (IntermediateField.adjoin ℚ {ζ}),
      ∀ x : IntermediateField.adjoin ℚ {ζ}, x ^ N = 1 → f x = x ^ k := by
  let : NeZero N := ⟨hN.ne'⟩
  let : NeZero (N : ℚ) := ⟨by exact_mod_cast hN.ne'⟩
  let K := IntermediateField.adjoin ℚ {ζ}
  let z : K := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have hz : IsPrimitiveRoot z N := by
    rwa [← IsPrimitiveRoot.coe_submonoidClass_iff]
  let : IsCyclotomicExtension {N} ℚ K := isotropic_root_adjoin_cyclotomic hN hζ
  have hzk := hz.pow_of_coprime k hk
  let f := (hz.powerBasis ℚ).equivOfMinpoly (hzk.powerBasis ℚ)
    ((hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hN)).symm.trans
      (hzk.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hN)))
  have hf : f z = z ^ k := by
    exact (hz.powerBasis ℚ).equivOfMinpoly_gen (hzk.powerBasis ℚ) _
  refine ⟨f, fun x hx => ?_⟩
  obtain ⟨j, _, rfl⟩ := hz.eq_pow_of_pow_eq_one hx
  rw [map_pow, hf, ← pow_mul, ← pow_mul, Nat.mul_comm]

theorem isotropic_root_mem_cyclotomic_adjoin {N : ℕ} (hN : 0 < N)
    {ζ x : ℂ} (hζ : IsPrimitiveRoot ζ N) (hx : x ^ N = 1) :
    x ∈ IntermediateField.adjoin ℚ {ζ} := by
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨j, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
  exact (IntermediateField.adjoin ℚ {ζ}).pow_mem
    (IntermediateField.mem_adjoin_simple_self ℚ ζ) j

theorem isotropic_root_pow_eq_of_modEq {N a b : ℕ} {x : ℂ}
    (hx : x ^ N = 1) (hab : a ≡ b [MOD N]) : x ^ a = x ^ b := by
  rw [← pow_mod_orderOf x a, ← pow_mod_orderOf x b]
  congr 1
  exact hab.of_dvd (orderOf_dvd_of_pow_eq_one hx)

theorem normalizedTrace_primitive_root {L : Type*} [Field L] [Algebra ℚ L]
    [Algebra.IsIntegral ℚ L] {p : ℕ} (hp : p.Prime)
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    Algebra.normalizedTrace ℚ L ζ = -((p - 1 : ℕ) : ℚ)⁻¹ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [Algebra.normalizedTrace_minpoly,
    ← hζ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hp.pos)]
  have hc : (cyclotomic p ℚ).nextCoeff = 1 := by
    rw [nextCoeff, ite_eq_right (by rw [natDegree_cyclotomic]; exact (Nat.totient_pos.mpr hp.pos).ne'), natDegree_cyclotomic,
      Nat.totient_prime hp, cyclotomic_prime]
    simp [coeff_X_pow, Finset.mem_range, show p-1-1 < p by have := hp.two_le; omega]
  simp [hc, natDegree_cyclotomic, Nat.totient_prime hp]

/-- A relation supported on the nonconstant powers below p must vanish identically. -/
theorem prime_polynomial_zero {L : Type*} [Field L] [Algebra ℚ L]
    {p : ℕ} (hp : p.Prime) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    {P : ℚ[X]} (hdeg : P.natDegree ≤ p - 1) (hzero : P.coeff 0 = 0)
    (hroot : aeval ζ P = 0) : P = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hm := hζ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hp.pos)
  have hdvd : cyclotomic p ℚ ∣ P := by rw [hm]; exact minpoly.dvd ℚ ζ hroot
  have heq := eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le
    (cyclotomic.monic p ℚ) hdvd (by simpa [natDegree_cyclotomic, Nat.totient_prime hp] using hdeg)
  have hc := congrArg (fun Q : ℚ[X] => Q.coeff 0) heq
  simp [hzero, cyclotomic_coeff_zero ℚ hp.one_lt] at hc
  rw [heq, ← hc, C_0, mul_zero]

/-- A wholly real algebraic integer of trace -2 in degree greater than 2
has conjugates of both signs. The product is the actual field norm. -/
theorem trace_minus_two_both_signs {F : Type*} [Field F] [Algebra ℚ F]
    [FiniteDimensional ℚ F] {x : F} (hx : IsIntegral ℤ x)
    (hd : 2 < Module.finrank ℚ F)
    (ht : Algebra.trace ℚ F x = -2) (hr : ∀ σ : F →ₐ[ℚ] ℂ, (σ x).im=0) :
    (∃ σ : F →ₐ[ℚ] ℂ, (σ x).re<0) ∧ (∃ σ : F →ₐ[ℚ] ℂ, 0<(σ x).re) := by
  classical
  let T := F →ₐ[ℚ] ℂ
  have hn : 2 < (Fintype.card T : ℝ) := by
    simpa only [T,AlgHom.card] using (show (2:ℝ)<Module.finrank ℚ F by exact_mod_cast hd)
  have htrace : (∑ σ : T,(σ x).re)= -2 := by
    have h := trace_eq_sum_embeddings ℂ (K:=ℚ) (L:=F) (x:=x)
    rw [ht] at h
    simpa using (congrArg Complex.re h).symm
  have hx' : x≠0 := by rintro rfl; simp at ht
  have hN : Algebra.norm ℚ x≠0 := Algebra.norm_ne_zero_iff.mpr hx'
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx)
  have hm0 : m≠0 := by rintro rfl; simp at hm; exact hN hm.symm
  have hnm : (1:ℝ) ≤ ‖(m:ℂ)‖ := by
    rcases lt_or_gt_of_ne hm0 with h|h
    · have hn' : m ≤ -1 := by omega
      have hreal : (m:ℝ)≤-1 := by exact_mod_cast hn'
      have he : (m:ℂ)=((m:ℝ):ℂ) := by norm_cast
      rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
      linarith
    · have hn' : 1 ≤ m := by omega
      have hreal : (1:ℝ)≤m := by exact_mod_cast hn'
      have he : (m:ℂ)=((m:ℝ):ℂ) := by norm_cast
      rw [he,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
      exact hreal
  have hnorm : (1:ℝ)≤∏ σ : T,‖σ x‖ := by
    rw [←norm_prod,←Algebra.norm_eq_prod_embeddings ℚ ℂ,←hm]
    simpa using hnm
  constructor
  · by_contra! h
    have hs := Finset.sum_nonneg (s:=Finset.univ) (fun (σ : T) _ => h σ)
    linarith
  · by_contra! h
    have habs (σ : T) : ‖σ x‖ = -(σ x).re := by
      have he : σ x = ((σ x).re : ℂ) := by
        apply Complex.ext
        · rfl
        · simpa using hr σ
      conv_lhs => rw [he,Complex.norm_real,Real.norm_eq_abs]
      exact abs_of_nonpos (h σ)
    have hs : (∑ σ : T,‖σ x‖)=2 := by
      simp_rw [habs,Finset.sum_neg_distrib,htrace]
      norm_num
    have hgm := Real.geom_mean_le_arith_mean (Finset.univ : Finset T)
      (fun _ => (1:ℝ)) (fun σ => ‖σ x‖) (fun _ _ => zero_le_one)
      (by simpa using (show (0:ℝ)< Fintype.card T by linarith)) (fun _ _ => norm_nonneg _)
    simp only [Real.rpow_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,one_mul,hs] at hgm
    have hle := (Real.one_le_rpow hnorm (inv_nonneg.mpr (by positivity))).trans hgm
    exact (not_lt_of_ge hle) ((div_lt_one (by linarith)).mpr hn)

/-- If z generates the prime cyclotomic field, trace x+x⁻¹ in the
fixed quadratic subfield is -1 for every primitive pth root x. -/
theorem primitive_real_trace {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]
    {p : ℕ} (hp : p.Prime) (hK : Module.finrank ℚ K=p-1)
    (F : IntermediateField ℚ K) (hf : Module.finrank F K=2) {x : K}
    (hx : IsPrimitiveRoot x p) (hfix : x+x⁻¹∈F) :
    Algebra.trace ℚ F (⟨x+x⁻¹,hfix⟩:F)= -1 := by
  have hpos : (0:ℚ)<((p-1:ℕ):ℚ) := by exact_mod_cast (show 0<p-1 by have := hp.two_le; omega)
  have hr (y : K) (hy : IsPrimitiveRoot y p) : Algebra.trace ℚ K y= -1 := by
    have hh := normalizedTrace_primitive_root hp hy
    rw [Algebra.normalizedTrace_eq_of_finiteDimensional_apply,hK,smul_eq_mul] at hh
    field_simp [hpos.ne'] at hh
    linarith
  let v : F := ⟨x+x⁻¹,hfix⟩
  let _ : FiniteDimensional ℚ F := FiniteDimensional.left ℚ F K
  let _ : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  have hh := Algebra.trace_trace (R:=ℚ) (S:=F) (T:=K) (algebraMap F K v)
  rw [Algebra.trace_algebraMap,hf] at hh
  change _ = Algebra.trace ℚ K (x+x⁻¹) at hh
  simp only [two_nsmul,map_add,hr _ hx,hr _ hx.inv] at hh
  change Algebra.trace ℚ F v= -1
  linarith

/-- The exponent CRT is applied in the actual (pN)-cyclotomic field.
It fixes both arbitrarily selected N-grid roots at once. -/
theorem crt_excludes_grid {p N u : ℕ} (hp : p.Prime) (hN : 0<N) (hpn : ¬ p∣N)
    (hu : u.Coprime p) {x y z w : ℂ} (hx : x^p=1) (hy : y^p=1)
    (hz : z^N=1) (hw : w^N=1)
    (hm : x^u+(x^u)⁻¹+(y^u+(y^u)⁻¹) ≠ x+x⁻¹+(y+y⁻¹)) :
    x+x⁻¹+(y+y⁻¹) ≠ z+z⁻¹+(w+w⁻¹) := by
  let k := Nat.chineseRemainder (hp.coprime_iff_not_dvd.mpr hpn) u 1
  have hk₁ : k.val.Coprime p := by
    change Nat.gcd k.val p=1
    rw [k.property.1.gcd_eq]
    exact hu
  have hk₂ : k.val.Coprime N := by
    change Nat.gcd k.val N=1
    rw [k.property.2.gcd_eq]
    exact Nat.gcd_one_left N
  have hM := Nat.mul_pos hp.pos hN
  let ζ : ℂ := Complex.exp (2*Real.pi*Complex.I/(p*N))
  have hζ : IsPrimitiveRoot ζ (p*N) := by
    simpa only [ζ,Nat.cast_mul] using Complex.isPrimitiveRoot_exp (p*N) hM.ne'
  let K := IntermediateField.adjoin ℚ {ζ}
  have incl₁ (t : ℂ) (h : t^p=1) : t^(p*N)=1 := by rw [pow_mul,h,one_pow]
  have incl₂ (t : ℂ) (h : t^N=1) : t^(p*N)=1 := by rw [Nat.mul_comm p N,pow_mul,h,one_pow]
  let lift (t : ℂ) (h : t^(p*N)=1) : K := ⟨t,isotropic_root_mem_cyclotomic_adjoin hM hζ h⟩
  obtain ⟨f,hf⟩ := exists_isotropic_cyclotomic_power_automorphism hM hζ (hk₁.mul_right hk₂)
  have hact (t : ℂ) (h : t^(p*N)=1) : (f (lift t h) : ℂ)=t^k.val := by
    rw [hf _ (by apply Subtype.ext; exact h)]
    rfl
  have h₁ (t : ℂ) (h : t^p=1) : (f (lift t (incl₁ t h)) : ℂ)=t^u :=
    (hact t (incl₁ t h)).trans (isotropic_root_pow_eq_of_modEq h k.property.1)
  have h₂ (t : ℂ) (h : t^N=1) : (f (lift t (incl₂ t h)) : ℂ)=t :=
    (hact t (incl₂ t h)).trans ((isotropic_root_pow_eq_of_modEq h k.property.2).trans (pow_one t))
  let X := lift x (incl₁ x hx)
  let Y := lift y (incl₁ y hy)
  let Z := lift z (incl₂ z hz)
  let W := lift w (incl₂ w hw)
  intro he
  have hK : X+X⁻¹+(Y+Y⁻¹)=Z+Z⁻¹+(W+W⁻¹) := Subtype.ext he
  have hh := congrArg (fun t : K => (f t:ℂ)) hK
  simp only [map_add,map_inv₀,IntermediateField.coe_add,IntermediateField.coe_inv,
    X,Y,Z,W,h₁ x hx,h₁ y hy,h₂ z hz,h₂ w hw] at hh
  exact hm (hh.trans he.symm)

def doubledPair {L : Type*} [Field L] (z : L) (a b : ℕ) : L :=
  z^a+(z^a)⁻¹+(z^b+(z^b)⁻¹)

theorem root_pair_im_zero {p : ℕ} (hp : 0<p) {z : ℂ} (hz : z^p=1) :
    (z+z⁻¹).im=0 := by
  rw [Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hz hp.ne')]
  simp

theorem prime_pair_has_opposite_conjugates {p a b : ℕ} (hp : p.Prime) (h11 : 11≤p)
    (ha : a.Coprime p) (hb : b.Coprime p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    (∃ u : ℕ, u.Coprime p ∧ (doubledPair (ζ^u) a b).re < 0) ∧
    (∃ u : ℕ, u.Coprime p ∧ 0 < (doubledPair (ζ^u) a b).re) ∧
    (∀ q : ℚ, doubledPair ζ a b ≠ (q : ℂ)) := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let K := ℚ⟮ζ⟯
  let z : K := ⟨ζ,mem_adjoin_simple_self ℚ ζ⟩
  have hz : IsPrimitiveRoot z p := (IsPrimitiveRoot.coe_submonoidClass_iff).mp hζ
  let _ : IsCyclotomicExtension {p} ℚ K := isotropic_root_adjoin_cyclotomic hp.pos hζ
  let _ : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional (hζ.isIntegral hp.pos).tower_top
  have hK : Module.finrank ℚ K=p-1 :=
    (IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat hp.pos)).trans (Nat.totient_prime hp)
  have hcp : (p-1).Coprime p := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega : 0<p-1) (by omega))).symm
  obtain ⟨c,hc⟩ := exists_isotropic_cyclotomic_power_automorphism hp.pos hζ hcp
  have cinv (t : K) (ht : t^p=1) : c t=t⁻¹ := by
    rw [hc t ht]
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ, show p-1+1=p by omega,ht]
  have hcz := cinv z hz.pow_eq_one
  have hc₂ : c^2=1 := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    change (c^2) z=z
    rw [pow_two,AlgEquiv.mul_apply,hcz,map_inv₀,hcz,inv_inv]
  have hc₀ : c≠1 := by
    intro he
    have hz' : z=z⁻¹ := by simpa [he] using hcz
    have hzz : z^2=1 := by
      rw [pow_two]
      nth_rw 2 [hz']
      exact mul_inv_cancel₀ (hz.ne_zero hp.ne_zero)
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p))
      ((hz.pow_eq_one_iff_dvd 2).mp hzz)
  let H := Subgroup.zpowers c
  let F := IntermediateField.fixedField H
  have hFK : Module.finrank F K=2 := by
    rw [show Module.finrank F K=Nat.card H from IntermediateField.finrank_fixedField_eq_card H]
    exact (Nat.card_zpowers c).trans (orderOf_eq_prime hc₂ hc₀)
  have hF : Module.finrank ℚ F=(p-1)/2 := by
    have ht := Module.finrank_mul_finrank ℚ F K
    rw [hFK,hK] at ht
    omega
  have fixed (x : K) (hx : x^p=1) : x+x⁻¹∈F := by
    let J := MulAction.stabilizer (K ≃ₐ[ℚ] K) (x+x⁻¹)
    have hJ : c∈J := by
      change c (x+x⁻¹)=x+x⁻¹
      rw [map_add,map_inv₀,cinv x hx,inv_inv,add_comm]
    have hH : H≤J := Subgroup.zpowers_le.mpr hJ
    exact (IntermediateField.mem_fixedField_iff H _).mpr (fun g hg => hH hg)
  let X := z^a
  let Y := z^b
  have hX : IsPrimitiveRoot X p := hz.pow_of_coprime a ha
  have hY : IsPrimitiveRoot Y p := hz.pow_of_coprime b hb
  let A : F := ⟨X+X⁻¹,fixed X hX.pow_eq_one⟩
  let B : F := ⟨Y+Y⁻¹,fixed Y hY.pow_eq_one⟩
  let v := A+B
  have hpv : IsIntegral ℤ v := (isIntegral_algebraMap_iff (B:=K)).mp
    (((hX.isIntegral hp.pos).add (hX.inv.isIntegral hp.pos)).add
     ((hY.isIntegral hp.pos).add (hY.inv.isIntegral hp.pos)))
  have htv : Algebra.trace ℚ F v= -2 := by
    change Algebra.trace ℚ F (A+B)= -2
    rw [map_add,show Algebra.trace ℚ F A= -1 from primitive_real_trace hp hK F hFK hX _,
      show Algebra.trace ℚ F B= -1 from primitive_real_trace hp hK F hFK hY _]
    norm_num
  have evaluate (σ : F →ₐ[ℚ] ℂ) : ∃ u : ℕ, u.Coprime p ∧ σ v=doubledPair (ζ^u) a b := by
    let _ : Algebra F ℂ := σ.toRingHom.toAlgebra
    let ext : K →ₐ[F] ℂ := IsAlgClosed.lift
    have he : IsPrimitiveRoot (ext z) p := hz.map_of_injective ext.injective
    obtain ⟨u,_,hu⟩ := hζ.eq_pow_of_pow_eq_one he.pow_eq_one
    have hpu : u.Coprime p := (hζ.pow_iff_coprime hp.pos u).mp (hu ▸ he)
    refine ⟨u,hpu,?_⟩
    calc σ v = ext (algebraMap F K v) := (ext.commutes v).symm
         _ = doubledPair (ext z) a b := by
           change ext (z^a+(z^a)⁻¹+(z^b+(z^b)⁻¹))=_
           simp only [map_add,map_pow,map_inv₀,doubledPair]
         _ = _ := by rw [hu]
  have him (σ : F →ₐ[ℚ] ℂ) : (σ v).im=0 := by
    obtain ⟨u,hu,he⟩ := evaluate σ
    have hw := hζ.pow_of_coprime u hu
    rw [he,doubledPair,Complex.add_im,root_pair_im_zero hp.pos (hw.pow_of_coprime a ha).pow_eq_one,
      root_pair_im_zero hp.pos (hw.pow_of_coprime b hb).pow_eq_one,add_zero]
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := trace_minus_two_both_signs hpv (by rw [hF]; omega) htv him
  obtain ⟨i,hi,hsi⟩ := evaluate s
  obtain ⟨j,hj,htj⟩ := evaluate t
  refine ⟨⟨i,hi,hsi ▸ hs⟩,⟨j,hj,htj ▸ ht⟩,?_⟩
  intro q he
  have hq : v=algebraMap ℚ F q := by
    apply Subtype.ext
    apply Subtype.ext
    exact he
  have hs' : (s v).re=(q:ℝ) := by rw [hq,s.commutes]; simp
  have ht' : (t v).re=(q:ℝ) := by rw [hq,t.commutes]; simp
  linarith

theorem prime_pair_excludes_nonmultiples {p a b : ℕ} (hp : p.Prime) (h11 : 11≤p)
    (ha : a.Coprime p) (hb : b.Coprime p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    {N : ℕ} (hN : 0<N) (hpn : ¬p∣N) {z w : ℂ} (hz : z^N=1) (hw : w^N=1) :
    doubledPair ζ a b ≠ z+z⁻¹+(w+w⁻¹) := by
  obtain ⟨⟨i,hi,hi'⟩,⟨j,hj,hj'⟩,_⟩ := prime_pair_has_opposite_conjugates hp h11 ha hb hζ
  obtain ⟨u,hu,hm⟩ : ∃ u : ℕ,u.Coprime p ∧ doubledPair (ζ^u) a b ≠ doubledPair ζ a b := by
    by_cases h : doubledPair (ζ^i) a b=doubledPair ζ a b
    · refine ⟨j,hj,?_⟩
      intro H
      rw [h] at hi'
      rw [H] at hj'
      linarith
    · exact ⟨i,hi,h⟩
  apply crt_excludes_grid hp hN hpn hu (hζ.pow_of_coprime a ha).pow_eq_one
    (hζ.pow_of_coprime b hb).pow_eq_one hz hw
  convert hm using 1 <;> simp only [doubledPair,←pow_mul,Nat.mul_comm]

end
end LinIsing.UISDC.Radial.Arithmetic

/-! UISDC 1816–1831. Unit lifting works even when p divides N. The two
real-signed conjugates therefore exclude both endpoint values at every
order. Polynomial coefficients on the positive half-grid determine the
unordered pair at the first order. -/
namespace LinIsing.UISDC.Radial.Arithmetic
noncomputable section
open Polynomial IntermediateField Complex
open scoped IntermediateField BigOperators
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

theorem lift_coprime_exponent {p N u : ℕ} (hp : 0<p) (hN : 0<N) (hu : u.Coprime p) :
    ∃ k : ℕ, k.Coprime (p*N) ∧ k ≡ u [MOD p] := by
  let _ : NeZero (p*N) := ⟨(Nat.mul_pos hp hN).ne'⟩
  have hd : p∣p*N := dvd_mul_right _ _
  obtain ⟨k,hk⟩ := ZMod.unitsMap_surjective hd (ZMod.unitOfCoprime u hu)
  refine ⟨(k:ZMod (p*N)).val,ZMod.val_coe_unit_coprime k,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [←ZMod.cast_eq_val,←ZMod.unitsMap_val hd k,hk,ZMod.coe_unitOfCoprime]

theorem conjugate_endpoint {p N u a b : ℕ} (hp : 0<p) (hN : 0<N) (hu : u.Coprime p)
    {ζ w : ℂ} (hζ : ζ^p=1) (hw : w^N=1) (s : ℚ)
    (he : doubledPair ζ a b=(s:ℂ)+(w+w⁻¹)) :
    ∃ v : ℂ,v^N=1 ∧ doubledPair (ζ^u) a b=(s:ℂ)+(v+v⁻¹) := by
  obtain ⟨k,hk,hkp⟩ := lift_coprime_exponent hp hN hu
  let M:=p*N
  have hM : 0<M := Nat.mul_pos hp hN
  let t := Complex.exp (2*Real.pi*Complex.I/M)
  have ht : IsPrimitiveRoot t M := Complex.isPrimitiveRoot_exp M hM.ne'
  let K := ℚ⟮t⟯
  have hζM : ζ^M=1 := by dsimp [M]; rw [pow_mul,hζ,one_pow]
  have hwM : w^M=1 := by dsimp [M];rw [Nat.mul_comm,pow_mul,hw,one_pow]
  let Z : K := ⟨ζ,isotropic_root_mem_cyclotomic_adjoin hM ht hζM⟩
  let W : K := ⟨w,isotropic_root_mem_cyclotomic_adjoin hM ht hwM⟩
  obtain ⟨f,hf⟩ := exists_isotropic_cyclotomic_power_automorphism hM ht hk
  have hZ : (f Z:ℂ)=ζ^u := by
    rw [hf Z (by apply Subtype.ext;exact hζM)]
    exact isotropic_root_pow_eq_of_modEq hζ hkp
  have hW : (f W:ℂ)=w^k := by
    rw [hf W (by apply Subtype.ext;exact hwM)]
    rfl
  have he' : doubledPair Z a b=algebraMap ℚ K s+(W+W⁻¹) := by apply Subtype.ext;exact he
  have hh := congrArg (fun v : K => (f v:ℂ)) he'
  refine ⟨w^k,by rw [←pow_mul,Nat.mul_comm,pow_mul,hw,one_pow],?_⟩
  have hRat : (f (algebraMap ℚ K s):ℂ)=(s:ℂ) := congrArg (fun z : K => (z:ℂ)) (f.commutes s)
  simpa only [doubledPair,map_add,map_pow,map_inv₀,hRat,IntermediateField.coe_add,
    IntermediateField.coe_pow,IntermediateField.coe_inv,hZ,hW] using hh

theorem real_root_pair_bounds {N : ℕ} (hN : 0<N) {w : ℂ} (hw : w^N=1) :
    -2≤(w+w⁻¹).re ∧ (w+w⁻¹).re≤2 := by
  have h := Complex.norm_eq_one_of_pow_eq_one hw hN.ne'
  have hr := Complex.abs_re_le_norm w
  rw [h,abs_le] at hr
  rw [Complex.inv_eq_conj h,Complex.add_re,Complex.conj_re]
  constructor <;> linarith

theorem prime_all_endpoints_excluded {p a b : ℕ} (hp : p.Prime) (h11 : 11≤p)
    (ha : a.Coprime p) (hb : b.Coprime p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    {N : ℕ} (hN : 0<N) {w : ℂ} (hw : w^N=1) :
    doubledPair ζ a b≠2+(w+w⁻¹) ∧ doubledPair ζ a b≠ -2+(w+w⁻¹) := by
  obtain ⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩,_⟩ := prime_pair_has_opposite_conjugates hp h11 ha hb hζ
  constructor
  · intro he
    obtain ⟨w',hw',H⟩ := conjugate_endpoint (a:=a) (b:=b) hp.pos hN hu hζ.pow_eq_one hw 2 (by norm_num;exact he)
    rw [H] at hu'
    have h := (real_root_pair_bounds hN hw').1
    norm_num [Complex.add_re] at hu' h
    linarith
  · intro he
    obtain ⟨w',hw',H⟩ := conjugate_endpoint (a:=a) (b:=b) hp.pos hN hv hζ.pow_eq_one hw (-2) (by norm_num;exact he)
    rw [H] at hv'
    have h := (real_root_pair_bounds hN hw').2
    norm_num [Complex.add_re] at hv' h
    linarith

def halfTrace {p : ℕ} (ζ : ℂ) (i : Fin ((p-1)/2)) : ℂ :=
  ζ^(i.val+1)+(ζ^(i.val+1))⁻¹

theorem half_trace_independence {p : ℕ} (hp : p.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    LinearIndependent ℚ (halfTrace ζ (p:=p)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let I:=Fin ((p-1)/2)
  let T := fun i : I => monomial (i.val+1) (c i)+monomial (p-(i.val+1)) (c i)
  let P : ℚ[X] := ∑ i : I,T i
  have hlo (i : I) : i.val+1≤(p-1)/2 := i.isLt
  have hhi (i : I) : (p-1)/2<p-(i.val+1) := by have := hlo i;omega
  have hdeg : P.natDegree≤p-1 := by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le (fun i _ => ?_))
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_monomial_le _).trans (by have := hlo i;omega))
      ((natDegree_monomial_le _).trans (by omega)))
  have hz : P.coeff 0=0 := by
    rw [show P=(∑ i : I,T i) by rfl,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    simp [T,coeff_monomial,show p-(i.val+1)≠0 by have := hhi i;omega]
  have hroot : aeval ζ P=0 := by
    change aeval ζ (∑ i : I,T i)=0
    rw [map_sum]
    convert hc using 1
    apply Finset.sum_congr rfl
    intro i _
    have hr : ζ^(p-(i.val+1))=(ζ^(i.val+1))⁻¹ := by
      rw [pow_sub₀ _ (hζ.ne_zero hp.ne_zero) (by have := hlo i;omega),hζ.pow_eq_one,one_mul]
    simp only [T,map_add,aeval_monomial,hr,Algebra.smul_def,halfTrace,mul_add]
  have hP := prime_polynomial_zero hp hζ hdeg hz hroot
  intro i
  have hcoeff : P.coeff (i.val+1)=c i := by
    rw [show P=(∑ j : I,T j) by rfl,finsetSum_coeff,Finset.sum_eq_single i]
    · simp [T,coeff_monomial,show p-(i.val+1)≠i.val+1 by have := hlo i;have := hhi i;omega]
    · intro j _ hji
      have hne : j.val≠i.val := fun H => hji (Fin.ext H)
      have hne' : p-(j.val+1)≠i.val+1 := by have := hlo i;have := hhi j;omega
      simp [T,coeff_monomial,hne,hne']
    · simp
  rw [←hcoeff,hP,coeff_zero]

theorem matching_two_traces {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℂ)
    (hu : LinearIndependent ℚ u) {a b i j : ι} (hab : a≠b) {s t : ℚ}
    (he : u a+u b=s • u i+t • u j) :
    (i=a ∧ j=b ∨ i=b ∧ j=a) ∧ s=1 ∧ t=1 := by
  classical
  let c := fun k : ι => ((if k=a then 1 else 0)+(if k=b then 1 else 0))-
    ((if k=i then s else 0)+(if k=j then t else 0))
  have H : ∑ k,c k • u k=0 := by
    simp only [c,sub_smul,add_smul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    simpa [ite_smul] using sub_eq_zero.mpr he
  have HC := Fintype.linearIndependent_iff.mp hu c H
  have ha : i=a ∨ j=a := by
    by_contra! h
    have e := HC a
    simp [c,hab,h.1.symm,h.2.symm] at e
  have hb : i=b ∨ j=b := by
    by_contra! h
    have e := HC b
    simp [c,hab.symm,h.1.symm,h.2.symm] at e
  rcases ha with rfl|rfl <;> rcases hb with h|h <;> subst_vars <;> simp_all [c]
  all_goals
    have hi := HC i
    have hj := HC j
    simp_all [Ne.symm hab]
    constructor <;> linarith
  
theorem p_grid_representative {p : ℕ} (hp : p.Prime) (hp₂ : p≠2) {ζ z : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (hz : z^p=1) (hne : z≠1) :
    ∃ i : Fin ((p-1)/2),z+z⁻¹=halfTrace ζ i := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp₂)
  obtain ⟨k,hk,hkz⟩ := hζ.eq_pow_of_pow_eq_one hz
  have hpos : 0<k := by
    by_contra! h
    obtain rfl : k=0 := by omega
    exact hne (hkz.symm.trans (pow_zero ζ))
  by_cases h : k≤(p-1)/2
  · let i : Fin ((p-1)/2) := ⟨k-1,by omega⟩
    refine ⟨i,?_⟩
    simp [halfTrace,i,show k-1+1=k by omega,hkz]
  · let i : Fin ((p-1)/2) := ⟨p-k-1,by have := hp.two_le;omega⟩
    have hpk : i.val+1=p-k := by dsimp [i];omega
    have he : ζ^(p-k)=z⁻¹ := by rw [pow_sub₀ _ (hζ.ne_zero hp.ne_zero) hk.le,hζ.pow_eq_one,one_mul,hkz]
    refine ⟨i,?_⟩
    rw [halfTrace,hpk,he,inv_inv,add_comm]

theorem twice_p_grid_representative {p : ℕ} (hp : p.Prime) (hp' : p≠2) {ζ z : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (hz : z^(2*p)=1) (hz' : z≠1) (hz'' : z≠ -1) :
    ∃ i : Fin ((p-1)/2),∃ s : ℚ,(s=1 ∨ s= -1) ∧ z+z⁻¹=s • halfTrace ζ i := by
  have hh : (z^p)^2=1 := by rw [←pow_mul,Nat.mul_comm];exact hz
  rcases sq_eq_one_iff.mp hh with h|h
  · obtain ⟨i,hi⟩:=p_grid_representative hp hp' hζ h hz'
    exact ⟨i,1,Or.inl rfl,by simpa using hi⟩
  · have hneg : (-z)^p=1 := by rw [(hp.odd_of_ne_two hp').neg_pow,h];ring
    obtain ⟨i,hi⟩:=p_grid_representative hp hp' hζ hneg (by intro H;apply hz'';linear_combination -H)
    exact ⟨i,-1,Or.inr rfl,by simp [←hi,inv_neg]⟩

end
end LinIsing.UISDC.Radial.Arithmetic

/-! UISDC 1787–1834. The trace exclusion and positive-half-grid independence
are applied to the precise first admissible particle number, including the
2p-grid in LT. The first unordered pair is recovered before any use of
local integrals. -/
namespace LinIsing.UISDC.Radial.Arithmetic
noncomputable section
open Set Complex EqualRatio
open scoped Topology BigOperators
set_option maxHeartbeats 1300000

def unitAngle (q : ℝ) : ℂ := exp ((q:ℂ)*I)
def primeUnit (p : ℕ) := exp (2*Real.pi*I/p)

theorem unitAngle_trace (q : ℝ) : unitAngle q+(unitAngle q)⁻¹=2*(Real.cos q:ℂ) := by
  rw [unitAngle,←Complex.exp_neg,Complex.ofReal_cos,Complex.two_cos,neg_mul]

theorem unitAngle_grid (p a : ℕ) : unitAngle (angle p a)=primeUnit p^a := by
  rw [unitAngle,primeUnit,←Complex.exp_nat_mul]
  congr 1
  unfold angle
  push_cast
  ring

theorem selected_coprime {p a : ℕ} (hp : p.Prime) (ha : 0<a) (ha' : 2*a<p) : a.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha (by omega))).symm

theorem selected_trace (D : PrimeFamily) : doubledPair (primeUnit D.p) D.a D.b=2*(E D:ℂ) := by
  rw [doubledPair,←unitAngle_grid,←unitAngle_grid,unitAngle_trace,unitAngle_trace,E]
  push_cast
  ring

theorem angle_endpoint_exclusion {D : PrimeFamily} (hD : Admissible D)
    {N : ℕ} (hN : 0<N) {q : ℝ} (hq : (unitAngle q)^N=1) :
    E D≠1+Real.cos q ∧ E D≠ -1+Real.cos q := by
  have hp:=hD.1
  have ht:=prime_all_endpoints_excluded hp hD.2.1 (selected_coprime hp hD.2.2.1 hD.2.2.2.1)
    (selected_coprime hp hD.2.2.2.2.1 hD.2.2.2.2.2.1)
    (show IsPrimitiveRoot (primeUnit D.p) D.p from Complex.isPrimitiveRoot_exp D.p hp.ne_zero) hN hq
  rw [selected_trace D,unitAngle_trace] at ht
  constructor
  · intro he
    apply ht.1
    rw [he];push_cast;ring
  · intro he
    apply ht.2
    rw [he];push_cast;ring

theorem smaller_index_not_multiple {D : PrimeFamily} (hD : Admissible D) {N : ℕ}
    (hn : 0<N) (hbelow : N<particle D) (hpar : N%2=particle D%2) : ¬D.p∣N := by
  intro h
  obtain ⟨b,hb⟩:=h
  have hp:=hD.1
  have h11:=hD.2.1
  have hp2:=hp.odd_of_ne_two (by omega)
  have hpo : D.p%2=1 := Nat.odd_iff.mp hp2
  by_cases hh : D.high=true
  · rw [particle,ite_eq_left hh] at hbelow
    exact (Nat.not_le_of_lt hbelow) (Nat.le_of_dvd hn ⟨b,hb⟩)
  · rw [particle,ite_eq_right hh] at hpar hbelow
    have hb2 : b<2 := by
      apply (Nat.mul_lt_mul_left hp.pos).mp
      simpa only [←hb,Nat.mul_comm D.p 2] using hbelow
    obtain rfl : b=1 := by
      by_contra! hb'
      have hz : b=0 := by omega
      simp [hz] at hb
      omega
    simp [hb,hpo] at hpar

theorem smaller_sums_excluded {D : PrimeFamily} (hD : Admissible D) {N : ℕ}
    (hn : 0<N) (hbelow : N<particle D) (hpar : N%2=particle D%2)
    {q t : ℝ} (hq : (unitAngle q)^N=1) (ht : (unitAngle t)^N=1) :
    E D≠Real.cos q+Real.cos t := by
  intro h
  have hp:=hD.1
  apply prime_pair_excludes_nonmultiples hp hD.2.1 (selected_coprime hp hD.2.2.1 hD.2.2.2.1)
    (selected_coprime hp hD.2.2.2.2.1 hD.2.2.2.2.2.1)
    (show IsPrimitiveRoot (primeUnit D.p) D.p from Complex.isPrimitiveRoot_exp D.p hp.ne_zero) hn (smaller_index_not_multiple hD hn hbelow hpar) hq ht
  rw [selected_trace D,h,unitAngle_trace,unitAngle_trace]
  push_cast
  ring

theorem smaller_plus_exceptions {D : PrimeFamily} (hD : Admissible D) {N : ℕ}
    (hn : 0<N) (hbelow : N<particle D) (hpar : N%2=particle D%2) :
    E D∉signedExceptions false N := by
  intro hx
  rcases (signed_exceptions_eq hn false _).mp hx with ⟨q,hq,h⟩|⟨q,t,hq,ht,h⟩
  · exact (angle_endpoint_exclusion hD hn hq).1 h
  · exact smaller_sums_excluded hD hn hbelow hpar hq ht h

theorem selected_half_index {p a : ℕ} (ha : 0<a) (ha' : 2*a<p) :
    ∃ i : Fin ((p-1)/2),i.val+1=a := ⟨⟨a-1,by omega⟩,by change a-1+1=a;omega⟩

theorem first_grid_pair {D : PrimeFamily} (hD : Admissible D) {q t : ℝ}
    (hq : (unitAngle q)^(particle D)=1) (ht : (unitAngle t)^(particle D)=1)
    (he : E D=Real.cos q+Real.cos t) :
    (Real.cos q=Real.cos (angle D.p D.a) ∧ Real.cos t=Real.cos (angle D.p D.b)) ∨
    (Real.cos q=Real.cos (angle D.p D.b) ∧ Real.cos t=Real.cos (angle D.p D.a)) := by
  let p:=D.p
  let ζ:=primeUnit p
  let w:=unitAngle q
  let v:=unitAngle t
  have hp:=hD.1
  have h11:=hD.2.1
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hg {c : ℂ} (hc : c^(particle D)=1) : c^(2*p)=1 := by
    unfold particle at hc
    split at hc
    · rw [Nat.mul_comm,pow_mul,hc,one_pow]
    · exact hc
  have hnt:=selected_particle_ge hD
  have hq' := angle_endpoint_exclusion hD (by omega : 0<particle D) hq
  have ht' := angle_endpoint_exclusion hD (by omega : 0<particle D) ht
  have noend {r s : ℝ} (hx : E D=Real.cos r+Real.cos s)
      (hs : E D≠1+Real.cos s ∧ E D≠ -1+Real.cos s) :
      unitAngle r≠1 ∧ unitAngle r≠ -1 := by
    have hh:=unitAngle_trace r
    constructor
    · intro h
      rw [h] at hh
      have hr:=congrArg Complex.re hh
      norm_num [←Complex.ofReal_cos,Complex.mul_re] at hr
      exact hs.1 (by linarith)
    · intro h
      rw [h] at hh
      have hr:=congrArg Complex.re hh
      norm_num [←Complex.ofReal_cos,Complex.mul_re] at hr
      exact hs.2 (by linarith)
  have hqw:=noend he ht'
  have htv:=noend (he.trans (add_comm _ _)) hq'
  obtain ⟨i,s,_,hi⟩:=twice_p_grid_representative hp (by omega) hζ (hg hq) hqw.1 hqw.2
  obtain ⟨j,r,_,hj⟩:=twice_p_grid_representative hp (by omega) hζ (hg ht) htv.1 htv.2
  obtain ⟨a,ha⟩:=selected_half_index hD.2.2.1 hD.2.2.2.1
  obtain ⟨b,hb⟩:=selected_half_index hD.2.2.2.2.1 hD.2.2.2.2.2.1
  have hab : a≠b := by intro H;have H':=congrArg Fin.val H;exact hD.2.2.2.2.2.2.1 (by omega)
  have hsA : halfTrace ζ a=2*(Real.cos (angle p D.a):ℂ) := by
    rw [halfTrace,ha,←unitAngle_grid,unitAngle_trace]
  have hsB : halfTrace ζ b=2*(Real.cos (angle p D.b):ℂ) := by
    rw [halfTrace,hb,←unitAngle_grid,unitAngle_trace]
  have hrel : halfTrace ζ a+halfTrace ζ b=s • halfTrace ζ i+r • halfTrace ζ j := by
    rw [←hi,←hj,unitAngle_trace,unitAngle_trace,hsA,hsB]
    have H:=congrArg (fun x : ℝ => (x:ℂ)) he
    unfold E at H
    simp only [Complex.ofReal_add] at H
    change (2*(Real.cos (angle D.p D.a):ℂ)+2*(Real.cos (angle D.p D.b):ℂ))=_
    linear_combination 2*H
  obtain ⟨hij,hs,hr⟩:=matching_two_traces _ (half_trace_independence hp hζ) hab hrel
  rw [hs,one_smul,unitAngle_trace] at hi
  rw [hr,one_smul,unitAngle_trace] at hj
  have eqreal {x y : ℝ} (h : 2*(x:ℂ)=2*(y:ℂ)) : x=y := by exact_mod_cast mul_left_cancel₀ (by norm_num : (2:ℂ)≠0) h
  rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨eqreal (hi.trans hsA),eqreal (hj.trans hsB)⟩
  · exact Or.inr ⟨eqreal (hi.trans hsB),eqreal (hj.trans hsA)⟩

theorem prime_grid_order (D : PrimeFamily) {a : ℕ} (hp : D.p.Prime) :
    ISO.onGrid .plus (particle D) (angle D.p a) := by
  change (unitAngle (angle D.p a))^(particle D)=1
  have H : (primeUnit D.p)^D.p=1 := (Complex.isPrimitiveRoot_exp D.p hp.ne_zero).pow_eq_one
  rw [unitAngle_grid]
  have h : (primeUnit D.p^a)^D.p=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,H,one_pow]
  unfold particle
  split
  · exact h
  · rw [Nat.mul_comm,pow_mul,h,one_pow]

theorem positive_first_resonances {D : PrimeFamily} (hD : Admissible D)
    (hx : 0<E D) (q : ℝ) :
    ISO.isCollision .plus (E D) (particle D) q ↔
      q=angle D.p D.a ∨ q= -angle D.p D.a ∨ q=angle D.p D.b ∨ q= -angle D.p D.b := by
  have hx' := (selected_energy_and_curvature hD).2.1
  let a:=angle D.p D.a
  let b:=angle D.p D.b
  have ha:=angle_between hD.2.2.1 hD.2.2.2.1
  have hb:=angle_between hD.2.2.2.2.1 hD.2.2.2.2.2.1
  have hE : E D=Real.cos a+Real.cos b := rfl
  have haG := prime_grid_order (a:=D.a) D hD.1
  have hbG := prime_grid_order (a:=D.b) D hD.1
  have inJ {u : ℝ} (hu : |u|<ISO.endpointAngle (E D)) : |u|∈Icc 0 Real.pi :=
    ⟨abs_nonneg _,(hu.trans_le (Real.arccos_le_pi _)).le⟩
  constructor
  · intro hc
    obtain ⟨_,_,hcos⟩:=ISO.interior_phase hx hx' hc.1
    have H:=first_grid_pair hD hc.2.1 hc.2.2 (show E D=Real.cos q+Real.cos _ by linarith)
    have f {v : ℝ} (hv : 0<v) (hv' : v<Real.pi) (he : Real.cos q=Real.cos v) :
        q=v ∨ q= -v := by
      have he' := Real.injOn_cos (inJ hc.1) ⟨hv.le,hv'.le⟩ ((Real.cos_abs q).trans he)
      exact (abs_eq hv.le).mp he'
    rcases H with H|H
    · exact (f ha.1 ha.2 H.1).elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (f hb.1 hb.2 H.1))
  · have make (u w : ℝ) (hu : u∈Ioo 0 Real.pi) (hw : w∈Ioo 0 Real.pi)
        (hcos : E D=Real.cos u+Real.cos w)
        (gu : ISO.onGrid .plus (particle D) u) (gw : ISO.onGrid .plus (particle D) w) :
        ISO.isCollision .plus (E D) (particle D) u ∧
        ISO.isCollision .plus (E D) (particle D) (-u) := by
      have hcosw := strict_cos_bounds hw.1 hw.2
      have hcosu:=strict_cos_bounds hu.1 hu.2
      have hu' : u<ISO.endpointAngle (E D) := by
        have H:=Real.arccos_lt_arccos (x:=E D-1) (y:=Real.cos u) (by linarith) (by linarith) hcosu.2.le
        rw [Real.arccos_cos hu.1.le hu.2.le] at H
        exact H
      have hph : ISO.boundaryPhase (E D) u=w := by
        rw [ISO.boundaryPhase,show E D-Real.cos u=Real.cos w by linarith,Real.arccos_cos hw.1.le hw.2.le]
      have hph' : ISO.boundaryPhase (E D) (-u)=w := by simpa [ISO.boundaryPhase] using hph
      have gn : ISO.onGrid .plus (particle D) (-u) := by
        change (exp (((-u:ℝ):ℂ)*I))^(particle D)=1
        rw [ofReal_neg,neg_mul,Complex.exp_neg,inv_pow,show exp ((u:ℂ)*I)^(particle D)=1 from gu,inv_one]
      refine ⟨⟨by simpa [abs_of_pos hu.1] using hu',gu,hph.symm ▸ gw⟩,?_⟩
      exact ⟨by simpa [abs_of_pos hu.1] using hu',gn,hph'.symm ▸ gw⟩
    have mab:=make a b ha hb hE haG hbG
    have mba:=make b a hb ha (hE.trans (add_comm _ _)) hbG haG
    rintro (rfl|rfl|rfl|rfl)
    exacts [mab.1,mab.2,mba.1,mba.2]

theorem four_distinct_angles {D : PrimeFamily} (hD : Admissible D) :
    ({angle D.p D.a,-angle D.p D.a,angle D.p D.b,-angle D.p D.b} : Finset ℝ).card=4 := by
  classical
  let a:=angle D.p D.a
  let b:=angle D.p D.b
  have ha:=angle_between hD.2.2.1 hD.2.2.2.1
  have hb:=angle_between hD.2.2.2.2.1 hD.2.2.2.2.2.1
  have hp:=hD.1.pos
  have hab : a≠b := by
    intro h
    have hpR : (D.p:ℝ)≠0 := by exact_mod_cast hp.ne'
    have h' : (D.a:ℝ)=(D.b:ℝ) := by
      unfold a b angle at h
      field_simp [hpR] at h
      nlinarith [Real.pi_pos]
    exact hD.2.2.2.2.2.2.1 (by exact_mod_cast h')
  change ({a,-a,b,-b}:Finset ℝ).card=4
  have ha' : 0<a := ha.1
  have hb' : 0<b := hb.1
  simp [Finset.card_insert_of_notMem,hab,show a≠ -a by linarith,show b≠ -b by linarith,
    show a≠ -b by linarith,show -a≠b by linarith]

end
end LinIsing.UISDC.Radial.Arithmetic

/-! UISDC 1829–1834. Two adjacent grid labels strictly between the prescribed
end angles give a first resonance inside any acute interval, and for the
odd family inside any obtuse interval. The prime can be arbitrarily large. -/
namespace LinIsing.UISDC.Radial.Arithmetic
noncomputable section
open Set Filter Complex Metric
open scoped Topology

theorem two_adjacent_prime_angles {a b : ℝ} (ha : 0≤a) (hab : a<b) (P : ℕ) :
    ∃ p k : ℕ,p.Prime ∧ P≤p ∧ 11≤p ∧ 0<k ∧
      a<angle p k ∧ angle p k<angle p (k+1) ∧ angle p (k+1)<b := by
  obtain ⟨n,hn⟩:=exists_nat_gt (4*Real.pi/(b-a))
  obtain ⟨p,hp,prime⟩:=Nat.exists_infinite_primes (max n (max P 11))
  have hnp : n≤p := (le_max_left _ _).trans hp
  have hPp : P≤p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
  have h11 : 11≤p := ((le_max_right _ _).trans (le_max_right _ _)).trans hp
  have hp' : (0:ℝ)<p := by exact_mod_cast prime.pos
  have hgap : 4*Real.pi<(p:ℝ)*(b-a) :=
    (div_lt_iff₀ (sub_pos.mpr hab)).mp (hn.trans_le (by exact_mod_cast hnp))
  let t:=p*a/(2*Real.pi)
  let k:=⌊t⌋₊+1
  have hpos : 0≤t := by dsimp [t];positivity
  have hpi : 0<2*Real.pi := by positivity
  have h₁ : t<(k:ℝ) := by simpa only [k,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one t
  have h₂ : (k:ℝ)≤t+1 := by
    dsimp [k]
    push_cast
    linarith only [Nat.floor_le hpos]
  have ht : t*(2*Real.pi)=p*a := div_mul_cancel₀ _ hpi.ne'
  refine ⟨p,k,prime,hPp,h11,by dsimp [k];omega,?_,?_,?_⟩
  · apply (lt_div_iff₀ hp').mpr
    nlinarith only [mul_lt_mul_of_pos_right h₁ hpi,ht]
  · apply (div_lt_div_iff_of_pos_right hp').mpr
    exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self k) hpi
  · apply (div_lt_iff₀ hp').mpr
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right h₂ hpi.le,hgap,ht]

theorem averaged_angle_between {r s : ℝ} (hr : 0≤r) (hrs : r<s) (hs : s≤Real.pi) :
    r<Real.arccos ((Real.cos r+Real.cos s)/2) ∧ Real.arccos ((Real.cos r+Real.cos s)/2)<s := by
  have h:=Real.cos_lt_cos_of_nonneg_of_le_pi hr hs hrs
  have h₁ : -1≤(Real.cos r+Real.cos s)/2 := by linarith [Real.neg_one_le_cos r,Real.neg_one_le_cos s]
  have h₂ : (Real.cos r+Real.cos s)/2≤1 := by linarith [Real.cos_le_one r,Real.cos_le_one s]
  constructor
  · calc r = Real.arccos (Real.cos r) := (Real.arccos_cos hr (hrs.le.trans hs)).symm
         _ < _ := Real.arccos_lt_arccos h₁ (by linarith) (Real.cos_le_one r)
  · calc _ < Real.arccos (Real.cos s) := Real.arccos_lt_arccos (Real.neg_one_le_cos s) (by linarith) h₂
         _ = s := Real.arccos_cos (hr.trans hrs.le) hs

theorem adjacent_prime_family_every_interval (high : Bool) {a b : ℝ} (ha : 0≤a)
    (hab : a<b) (hb : b≤Real.pi)
    (hside : b≤Real.pi/2 ∨ high=true ∧ Real.pi/2≤a) (P : ℕ) :
    ∃ D : PrimeFamily,Admissible D ∧ D.high=high ∧ P≤D.p ∧ D.b=D.a+1 ∧
      a<angle D.p D.a ∧ angle D.p D.b<b ∧ theta D∈Ioo a b := by
  obtain ⟨p,k,prime,hP,h11,hk,h₁,h₂,h₃⟩:=two_adjacent_prime_angles ha hab P
  let D : PrimeFamily:=⟨high,p,k,k+1⟩
  have hp : (0:ℝ)<p := by exact_mod_cast prime.pos
  have hk' : 2*(k+1)<p := by
    have hlt:=(div_lt_iff₀ hp).mp (show 2*Real.pi*(k+1:ℕ)/p<Real.pi from h₃.trans_le hb)
    have hcast : (2:ℝ)*(k+1:ℕ)<p := by
      apply (mul_lt_mul_iff_right₀ Real.pi_pos).mp
      linarith only [hlt]
    exact_mod_cast hcast
  have hhalf : (angle p k<Real.pi/2 ∧ angle p (k+1)<Real.pi/2) ∨
      (high=true ∧ Real.pi/2<angle p k ∧ Real.pi/2<angle p (k+1)) := by
    rcases hside with h|⟨h,h'⟩
    · exact Or.inl ⟨h₂.trans (h₃.trans_le h),h₃.trans_le h⟩
    · exact Or.inr ⟨h,h'.trans_lt h₁,(h'.trans_lt h₁).trans h₂⟩
  have ht:=averaged_angle_between (ha.trans h₁.le) h₂ (h₃.le.trans hb)
  refine ⟨D,⟨prime,h11,hk,by change 2*k<p;omega,by change 0<k+1;omega,hk',by change k≠k+1;omega,hhalf⟩,rfl,hP,rfl,h₁,h₃,?_⟩
  exact ⟨h₁.trans ht.1,ht.2.trans h₃⟩

theorem dense_prime_arc (high : Bool) {θ : ℝ} (hθ : 0<θ) (hπ : θ<Real.pi)
    (hside : θ<Real.pi/2 ∨ high=true ∧ Real.pi/2<θ) (P : ℕ) :
    exp ((θ:ℂ)*I)∈closure {z | ∃ D : PrimeFamily,Admissible D ∧ D.high=high ∧ P≤D.p ∧ z=zeta D} := by
  let γ:=fun t : ℝ => exp ((t:ℂ)*I)
  let S:={t : ℝ | ∃ D : PrimeFamily,Admissible D ∧ D.high=high ∧ P≤D.p ∧ t=theta D}
  have hγ : Continuous γ := by dsimp [γ];fun_prop
  have ht : θ∈closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let t:=if θ<Real.pi/2 then Real.pi/2-θ else θ-Real.pi/2
    have ht : 0<t := by
      rcases hside with h|h
      · simp only [t,ite_eq_left h];linarith
      · simp only [t,ite_eq_right (not_lt.mpr h.2.le)];linarith [h.2]
    let δ:=min ε (min θ (min (Real.pi-θ) t))/2
    have hm : 0<min ε (min θ (min (Real.pi-θ) t)) :=
      lt_min hε (lt_min hθ (lt_min (sub_pos.mpr hπ) ht))
    have hδ : 0<δ := half_pos hm
    have hε' : δ<ε := (half_lt_self hm).trans_le (min_le_left _ _)
    have hθ' : δ<θ := ((half_lt_self hm).trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hmid := ((half_lt_self hm).trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    have hπ' : δ<Real.pi-θ := hmid.trans_le (min_le_left _ _)
    have hnear : δ<t := hmid.trans_le (min_le_right _ _)
    have hfamily : θ+δ≤Real.pi/2 ∨ high=true ∧ Real.pi/2≤θ-δ := by
      rcases hside with h|h
      · left
        simp only [t,ite_eq_left h] at hnear
        linarith
      · right
        simp only [t,ite_eq_right (not_lt.mpr h.2.le)] at hnear
        exact ⟨h.1,by linarith⟩
    obtain ⟨D,hD,hH,hP,_,_,_,hq⟩:=adjacent_prime_family_every_interval high
      (by linarith : 0≤θ-δ) (by linarith : θ-δ<θ+δ) (by linarith) hfamily P
    exact ⟨theta D,⟨D,hD,hH,hP,rfl⟩,by rw [Real.dist_eq];apply abs_lt.mpr;constructor <;> linarith [hq.1,hq.2]⟩
  have hmem : γ θ∈closure (γ '' S) := (image_closure_subset_closure_image (s:=S) hγ) ⟨θ,ht,rfl⟩
  apply closure_mono _ hmem
  rintro _ ⟨t,⟨D,hD,hH,hP,rfl⟩,rfl⟩
  exact ⟨D,hD,hH,hP,rfl⟩

end
end LinIsing.UISDC.Radial.Arithmetic

