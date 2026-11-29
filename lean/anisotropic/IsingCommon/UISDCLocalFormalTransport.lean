module

public import IsingCommon.UISDCLocalShrinkingCircle

/-! Manuscript 2635–2662. Both upper estimates come from the actual
shrinking Cauchy circles. Composition with the inverse germ and
multiplication by the reciprocal unit give the reverse inequalities. -/
@[expose] public section

namespace LinIsing.UISDC.Negative.Transport
noncomputable section
open Filter Set
open scoped Topology BigOperators ENNReal

theorem analytic_unit_exact (a : ℕ→ℂ) {g : ℂ→ℂ} (hg : AnalyticAt ℂ g 0) (hg₀ : g 0≠0)
    {K : ℝ} (hK : 0≤K) (hI : logarithmicIndicator a=ENNReal.ofReal K) :
    logarithmicIndicator (cauchyProduct a (analyticTaylorCoefficient g))=ENNReal.ofReal K := by
  let b := cauchyProduct a (analyticTaylorCoefficient g)
  have hup : logarithmicIndicator b≤ENNReal.ofReal K := product_upper a hg hK hI.le
  have hfinite : logarithmicIndicator b≠⊤ := ne_of_lt (hup.trans_lt ENNReal.ofReal_lt_top)
  have hbf : logarithmicIndicator b=ENNReal.ofReal (logarithmicIndicator b).toReal :=
    (ENNReal.ofReal_toReal hfinite).symm
  have rev := product_upper b (hg.inv hg₀) ENNReal.toReal_nonneg hbf.le
  have hback : cauchyProduct b (analyticTaylorCoefficient g⁻¹)=a := by
    dsimp only [b]
    rw [cauchyProduct_assoc,cauchyProduct_analytic_inverse hg hg₀,cauchyProduct_one]
  rw [hback,hI,←hbf] at rev
  exact le_antisymm hup rev

theorem analytic_coordinate_exact (a : ℕ→ℂ) {ψ : ℂ→ℂ} (hψ : AnalyticAt ℂ ψ 0)
    (hψ₀ : ψ 0=0) (hd : deriv ψ 0≠0) {K : ℝ} (hK : 0≤K)
    (hI : logarithmicIndicator a=ENNReal.ofReal K) :
    logarithmicIndicator (composeCoefficients a (analyticTaylorCoefficient ψ))=
      ENNReal.ofReal (‖deriv ψ 0‖*K) := by
  let h := hψ.hasStrictDerivAt
  let φ := h.localInverse _ _ _ hd
  have hφ : AnalyticAt ℂ φ 0 := hψ₀ ▸ hψ.analyticAt_localInverse hd
  have left : ∀ᶠ z in 𝓝 (0:ℂ),φ (ψ z)=z := h.eventually_left_inverse hd
  have right : (ψ ∘ φ)=ᶠ[𝓝 (0:ℂ)] id := hψ₀ ▸ h.eventually_right_inverse hd
  have hφ₀ : φ 0=0 := by simpa only [hψ₀] using left.self_of_nhds
  have hder : deriv ψ 0*deriv φ 0=1 := by
    have hdψ : DifferentiableAt ℂ ψ (φ 0) := hφ₀.symm ▸ hψ.differentiableAt
    have dz := deriv_comp 0 hdψ hφ.differentiableAt
    rw [right.deriv_eq,deriv_id,hφ₀] at dz
    exact dz.symm
  have prod : ‖deriv ψ 0‖*‖deriv φ 0‖=1 := by rw [←norm_mul,hder,norm_one]
  let b := composeCoefficients a (analyticTaylorCoefficient ψ)
  have hup : logarithmicIndicator b≤ENNReal.ofReal (‖deriv ψ 0‖*K) := coordinate_upper a hψ hψ₀ hK hI.le
  have hfinite : logarithmicIndicator b≠⊤ := ne_of_lt (hup.trans_lt ENNReal.ofReal_lt_top)
  have hbf : logarithmicIndicator b=ENNReal.ofReal (logarithmicIndicator b).toReal :=
    (ENNReal.ofReal_toReal hfinite).symm
  have rev := coordinate_upper b hφ hφ₀ ENNReal.toReal_nonneg hbf.le
  have hback : composeCoefficients b (analyticTaylorCoefficient φ)=a :=
    composeCoefficients_inverse a hψ hφ hφ₀ right
  rw [hback,hI] at rev
  have hr : K≤‖deriv φ 0‖*(logarithmicIndicator b).toReal :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)).mp rev
  have hv : ‖deriv ψ 0‖*K≤(logarithmicIndicator b).toReal := by
    calc
      _ ≤ ‖deriv ψ 0‖*(‖deriv φ 0‖*(logarithmicIndicator b).toReal) :=
        mul_le_mul_of_nonneg_left hr (norm_nonneg _)
      _ = _ := by rw [←mul_assoc,prod,one_mul]
  exact le_antisymm hup ((ENNReal.ofReal_le_ofReal hv).trans hbf.ge)

/-- An extended nonnegative limsup represents finiteness without the
default value of an unbounded real limsup. The conclusions read all
three answers back as the ordinary real limsups of the paper. -/
theorem manuscript_analytic_transport (a : ℕ→ℂ) {K : ℝ} (hK : 0<K)
    (hI : logarithmicIndicator a=ENNReal.ofReal K) {g ψ reg : ℂ→ℂ}
    (hg : AnalyticAt ℂ g 0) (hg₀ : g 0≠0) (hψ : AnalyticAt ℂ ψ 0)
    (hψ₀ : ψ 0=0) (hd : deriv ψ 0≠0) (hreg : AnalyticAt ℂ reg 0) :
    limsup (weightedRoot a) atTop=K ∧
    limsup (weightedRoot (cauchyProduct a (analyticTaylorCoefficient g))) atTop=K ∧
    limsup (weightedRoot (composeCoefficients a (analyticTaylorCoefficient ψ))) atTop=‖deriv ψ 0‖*K ∧
    limsup (weightedRoot (fun j=>a j+analyticTaylorCoefficient reg j)) atTop=K := by
  obtain ⟨C,R,hC,hR,hb⟩ := analyticTaylorCoefficient_geometric hreg
  have hadd := logarithmicIndicator_add_geometric a (analyticTaylorCoefficient reg) hC hR hb
  exact ⟨real_limsup_eq_of_indicator_eq a hK.le hI,
    real_limsup_eq_of_indicator_eq _ hK.le (analytic_unit_exact a hg hg₀ hK.le hI),
    real_limsup_eq_of_indicator_eq _ (mul_nonneg (norm_nonneg _) hK.le)
      (analytic_coordinate_exact a hψ hψ₀ hd hK.le hI),
    real_limsup_eq_of_indicator_eq _ hK.le (hadd.trans hI)⟩

/-- In the paper the hypothesis is the ordinary finite, positive real
limsup.  Positivity forces an eventual real upper bound: without any
such bound its defining infimum would be the infimum of the empty set. -/
theorem extended_of_real_positive (a : ℕ→ℂ) (h : 0<limsup (weightedRoot a) atTop) :
    logarithmicIndicator a=ENNReal.ofReal (limsup (weightedRoot a) atTop) := by
  let u := weightedRoot a
  have hu : IsBoundedUnder (·≤·) atTop u := by
    by_contra hno
    have hempty : {x : ℝ | ∀ᶠ n in map u atTop,n≤x}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hno ⟨x,hx⟩
    change 0<sInf {x : ℝ | ∀ᶠ n in map u atTop,n≤x} at h
    rw [hempty,Real.sInf_empty] at h
    exact lt_irrefl _ h
  have hn : IsCoboundedUnder (·≤·) atTop u :=
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall (weightedRoot_nonneg a))).isCoboundedUnder_le
  exact (ENNReal.ofReal_limsup hn hu).symm

theorem manuscript_real_analytic_transport (a : ℕ→ℂ) (h : 0<limsup (weightedRoot a) atTop)
    {g ψ reg : ℂ→ℂ} (hg : AnalyticAt ℂ g 0) (hg₀ : g 0≠0) (hψ : AnalyticAt ℂ ψ 0)
    (hψ₀ : ψ 0=0) (hd : deriv ψ 0≠0) (hreg : AnalyticAt ℂ reg 0) :
    limsup (weightedRoot (cauchyProduct a (analyticTaylorCoefficient g))) atTop=limsup (weightedRoot a) atTop ∧
    limsup (weightedRoot (composeCoefficients a (analyticTaylorCoefficient ψ))) atTop=‖deriv ψ 0‖*limsup (weightedRoot a) atTop ∧
    limsup (weightedRoot (fun j=>a j+analyticTaylorCoefficient reg j)) atTop=limsup (weightedRoot a) atTop :=
  (manuscript_analytic_transport a h (extended_of_real_positive a h) hg hg₀ hψ hψ₀ hd hreg).2

end
end LinIsing.UISDC.Negative.Transport
