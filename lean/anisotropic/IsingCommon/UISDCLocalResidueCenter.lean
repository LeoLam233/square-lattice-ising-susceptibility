import IsingCommon.UISDCLocalPhysicalDensity

/-! Actual complete divided residue on the first winding, evaluated at
zero shape. Its phase comes from all n² hyperbolic factors and the
genuine t-derivative of the entire dispersion sum. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex IsingBulk.AnisoF002.Isotropic
open scoped BigOperators Topology

theorem twice_pairs_add (n : ℕ) : 2*n.choose 2+n=n^2 := by
  have he := IsingBulk.AnisoF002.RegularTail.vandermonde_degree n
  exact_mod_cast (by linarith only [he] : 2*(n.choose 2:ℝ)+(n:ℝ)=(n:ℝ)^2)

theorem odd_I_square {n : ℕ} (hn : Odd n) : I^(n^2)=I := by
  obtain ⟨m,hm⟩ := hn
  have h : n^2=4*(m*m+m)+1 := by rw [hm];ring
  rw [h,pow_succ,pow_mul,I_pow_four,one_pow,one_mul]

theorem hyperbolic_factors (n m : ℕ) (s : ℂ) :
    (s⁻¹)^n*(((1/2:ℂ)^2/s^2)^m)=1/((2:ℂ)^(2*m)*s^(2*m+n)) := by
  rw [div_pow,←pow_mul,←pow_mul,div_pow,one_pow,inv_pow,pow_add]
  ring

theorem center_divided_weight {φ : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi) (B : ℂ→ℂ)
    (l : ℂ) {n : ℕ} (hn : Odd n) :
    edgeDividedWeight φ B l (tau n:ℂ) (fun _ : Fin n => ((Real.pi/(n:ℝ):ℝ):ℂ)) =
      particleNormalization n l/((2:ℂ)^(2*n.choose 2)*(Real.sin φ:ℂ)^(n^2)*I) := by
  let c : ℂ := ((Real.pi/(n:ℝ):ℝ):ℂ)
  have hg : edgeDispersion φ B (tau n:ℂ) c=(φ:ℂ)*I := by
    unfold edgeDispersion
    rw [spectral_center,arcoshLift_at_angle h₀ hπ]
  have hsh : sinh ((φ:ℂ)*I)=(Real.sin φ:ℂ)*I := by rw [sinh_mul_I,←ofReal_sin]
  have hhalf (z : ℂ) : (z+z)/2=z := by ring
  unfold edgeDividedWeight
  change particleNormalization n l*(∏ _ : Fin n,(sinh (edgeDispersion φ B (tau n) c))⁻¹)*
    (∏ _ ∈ indexPairs n,sineHalfDiv (c-c)^2/(sinh ((edgeDispersion φ B (tau n) c+edgeDispersion φ B (tau n) c)/2))^2)=_
  rw [hg,hhalf,hsh,sub_self,sineHalfDiv_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_const,card_indexPairs,mul_assoc,hyperbolic_factors,twice_pairs_add,mul_pow,odd_I_square hn]
  ring

theorem center_gamma_jet {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∀ᶠ n : ℕ in atTop,∀ η∈parameterSet F,
      let B := fun t : ℂ => F.chart t η
      let q := fun _ : Fin n => ((Real.pi/(n:ℝ):ℝ):ℂ)
      let t : ℂ := tau n
      HasDerivAt (fun z => edgeGamma (phase F) B z q) (-I*(n:ℂ)*B t/(Real.sin (phase F):ℂ)) t := by
  filter_upwards [physical_center_jets hF] with n hn
  intro η hη
  let B := fun z : ℂ => F.chart z η
  let q : ℂ := ((Real.pi/(n:ℝ):ℝ):ℂ)
  let t : ℂ := tau n
  have hd := (hn η hη).2.1.const_mul (n:ℂ)
  have he (z : ℂ) : edgeGamma (phase F) B z (fun _ : Fin n => q)=(n:ℂ)*edgeDispersion (phase F) B z q := by
    simp [edgeGamma]
  change HasDerivAt (fun z : ℂ => edgeGamma (phase F) B z (fun _ : Fin n => q)) _ t
  rw [funext he]
  exact hd.congr_deriv (by ring)

def actualDividedResidue {n : ℕ} (φ : ℝ) (B : ℂ→ℂ) (l t : ℂ) (δ : Fin n→ℂ) : ℂ :=
  (-2)*edgeDividedWeight φ B l t δ / deriv (fun z => edgeGamma φ B z δ) t

def residueConstant {s : ℕ} (F : Family s) (η : Fin s→ℂ) (n : ℕ) : ℂ :=
  (-2)*exp ((((alpha n-1/2:ℝ):ℂ))*chosenLog F.logSheet (F.chart (tau n:ℂ) η)) /
    ((n:ℂ)*(n.factorial:ℂ)*(2*(Real.pi:ℂ))^(n-1)*(2:ℂ)^(n*(n-1))*(Real.sin (phase F):ℂ)^(n^2-1))

theorem physical_center_residue {s : ℕ} {F : Family s} (hF : Admissible F)
    {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∀ᶠ n : ℕ in atTop,Odd n →
      actualDividedResidue (phase F) (fun z => F.chart z η) (chosenLog F.logSheet (F.chart (tau n:ℂ) η))
        (tau n:ℂ) (fun _ : Fin n => ((Real.pi/(n:ℝ):ℝ):ℂ))=residueConstant F η n := by
  have h0 := Complex.slitPlane_ne_zero (admissible_chart_slit hF hη)
  have hb := IsingBulk.Anisotropic.NegativeDominance.tau_complex_tendsto_zero.eventually
    ((chart_continuousAt_zero hF hη).eventually_ne h0)
  have hs : (Real.sin (phase F):ℂ)≠0 := ofReal_ne_zero.mpr (admissible_sine_pos hF).ne'
  have hφ := admissible_phase_bounds hF
  filter_upwards [center_gamma_jet hF,hb,eventually_ge_atTop (1:ℕ)] with n hΓ hB hn
  intro ho
  let b := F.chart (tau n:ℂ) η
  let l := chosenLog F.logSheet b
  let s : ℂ := Real.sin (phase F)
  let A : ℂ := ((alpha n-1/2:ℝ):ℂ)
  have he : exp ((n:ℂ)^2*l/2)=b*exp (A*l) := by
    rw [←exp_chosenLog F.logSheet (show b≠0 from hB),←Complex.exp_add]
    congr 1
    dsimp only [A,alpha,l]
    push_cast
    ring
  have hexp : 2*n.choose 2=n*(n-1) := by
    have h := twice_pairs_add n
    rw [Nat.mul_sub,Nat.mul_one,←pow_two]
    omega
  have hpow : s^(n^2)=s^(n^2-1)*s := by
    rw [←pow_succ]
    congr 1
    have hn2 : 1≤n^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    omega
  have hh := (hΓ η hη).deriv
  rw [actualDividedResidue,hh,center_divided_weight hφ.1 hφ.2 _ _ ho,particleNormalization,residueConstant]
  change (-2)*(exp ((n:ℂ)^2*l/2)/((n.factorial:ℂ)*(2*(Real.pi:ℂ))^(n-1))/
     ((2:ℂ)^(2*n.choose 2)*s^(n^2)*I))/(-I*(n:ℂ)*b/s)=
     (-2)*exp (A*l)/((n:ℂ)*(n.factorial:ℂ)*(2*(Real.pi:ℂ))^(n-1)*(2:ℂ)^(n*(n-1))*s^(n^2-1))
  rw [he,hexp,hpow]
  have hbb : b≠0 := hB
  have hss : s≠0 := hs
  have hnn : (n:ℂ)≠0 := by exact_mod_cast (by omega : n≠0)
  field_simp [hbb,hss,hnn]
  ring_nf
  rw [I_sq]
  ring

end
end LinIsing.UISDC.Negative
