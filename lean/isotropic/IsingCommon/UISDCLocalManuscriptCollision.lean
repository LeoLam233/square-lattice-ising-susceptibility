import IsingCommon.UISDCLocalA4PeriodTheorem

/-! Appendix A.4, written in the first n−1 independent real coordinates.
The square-power and logarithm both use the principal argument of z/c.
The leading powers of dτ and h use the compatible logarithms produced
in the statement. -/
namespace LinIsing.UISDC.LocalPeriod
noncomputable section
open Set Filter MeasureTheory Metric Complex Asymptotics
open IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.NegativeHT.Angular
open IsingBulk.AnisoF002.Isotropic
open BoundaryJets.Appendix BoundaryJets.Appendix.CommonHalfPlaneBeta
open scoped Topology BigOperators
set_option backward.isDefEq.respectTransparency false

def literalVandermonde (dim : ℕ) (x : Fin dim → ℝ) : ℝ :=
  ∏ ij ∈ indexPairs (dim+1), (Periods.planeCoordinates dim 0 x ij.1-Periods.planeCoordinates dim 0 x ij.2)^2

def literalGaussian (dim : ℕ) : ℝ :=
  ∫ x : Fin dim → ℝ, Real.exp (-(∑ i,(Periods.planeCoordinates dim 0 x i)^2))*literalVandermonde dim x

def literalPeriod (dim : ℕ) (A D : ℂ × zeroSumDisplacements (dim+1) → ℂ)
    (chi : constrainedPlane dim → ℂ) (z : ℂ) : ℂ :=
  ∫ x : Fin dim → ℝ, chi (independentChart dim x)*((literalVandermonde dim x : ℂ)*
    A (z,complexPlaneEmbedding (independentChart dim x))/D (z,complexPlaneEmbedding (independentChart dim x)))

theorem independent_values (dim : ℕ) (x : Fin dim → ℝ) :
    (fun i => (independentChart dim x : Ambient dim) i)=Periods.planeCoordinates dim 0 x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Periods.planeCoordinates]
  · simp [Periods.planeCoordinates]

theorem independent_vandermonde (dim : ℕ) (x : Fin dim → ℝ) :
    planeVandermonde (independentChart dim x)=literalVandermonde dim x := by
  unfold planeVandermonde
  rw [independent_values]
  rfl

theorem literal_gaussian_value (dim : ℕ) : constrainedGaussianIntegral dim=literalGaussian dim := by
  rw [constrainedGaussianIntegral_coordinates]
  apply integral_congr_ae (Eventually.of_forall _)
  intro x
  dsimp only [gaussianWeight]
  rw [constrained_norm_sq,independent_vandermonde]
  change Real.exp (-(∑ i,((fun j => (independentChart dim x : Ambient dim) j) i)^2))*_ = _
  rw [independent_values]

theorem literal_period_value (dim : ℕ) (A D : ℂ × zeroSumDisplacements (dim+1) → ℂ)
    (chi : constrainedPlane dim → ℂ) : collisionCutoffIntegral dim A D chi=literalPeriod dim A D chi := by
  funext z
  unfold collisionCutoffIntegral literalPeriod
  rw [←(independentChart_measurePreserving dim).integral_comp
    (independentChart dim).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun v => chi v*collisionPlaneKernel dim A D z v)]
  simp only [collisionPlaneKernel,independent_vandermonde]

theorem source_shape {d : ℕ} (hd : 0 < d) :
    radialShape d = (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / 2 := by
  have hdeg := IsingBulk.AnisoF002.RegularTail.vandermonde_degree (d + 1)
  unfold radialShape radialPower
  rw [Nat.cast_add, Nat.cast_sub (Nat.succ_le_iff.mpr hd), Nat.cast_one, Nat.cast_mul,
    Nat.cast_ofNat]
  simp only [Nat.cast_add, Nat.cast_one] at hdeg ⊢
  linarith

/-- Both exact sectorial decompositions and all sharp derivative statements for
every bounded measurable cutoff supported in the quantified small ball. -/
theorem manuscript_local_period {dim : ℕ} (hdim : 0<dim)
    {A D : ℂ × zeroSumDisplacements (dim+1) → ℂ} {d h tau : ℂ}
    (hA : AnalyticAt ℂ A (0,0)) (hD : AnalyticAt ℂ D (0,0)) (hd : d≠0) (hh : h≠0)
    (herr : (fun p => D p-d*p.1-h*planeCollisionQuadratic dim p.2)=O[𝓝 0] collisionRemainderWeight)
    (hplane : InCommonOpenHalfPlane (d*tau) h) :
    let a := (((dim+1 : ℕ):ℝ)^2-1)/2
    let k := ⌊a⌋₊
    let nu := (k:ℝ)+1-a
    ∃ Lt Lh : ℂ, Complex.exp Lt=d*tau ∧ Complex.exp Lh=h ∧ (Lt-Lh).im=(tau/(h/d)).arg ∧
      -Real.pi<(Lt-Lh).im ∧ (Lt-Lh).im<Real.pi ∧ ∃ R : ℝ, 0<R ∧
      ∀ chi : constrainedPlane dim → ℂ, Measurable chi → (∃ M : ℝ,∀ v,‖chi v‖≤M) →
        (∀ᶠ v in 𝓝 0,chi v=1) → (∀ v∉closedBall (0:constrainedPlane dim) R,chi v=0) →
      ∃ (P B : ℂ → ℂ) (u : ℂ) (δ : ℝ), AnalyticAt ℂ P 0 ∧ AnalyticAt ℂ B 0 ∧
        B 0=A (0,0)*(literalGaussian dim:ℂ)/(d*(Real.Gamma a:ℂ)) ∧ 0<δ ∧ 0<(u*tau).re ∧ 0<(u*(h/d)).re ∧
        (∀ z : ℂ,‖z‖<δ → 0<(u*z).re → z/(h/d)∈slitPlane ∧
          literalPeriod dim A D chi z=P z+(B z/(h/d))*
            (if nu=1 then (-1:ℂ)^k*(z/(h/d))^(k-1)*Complex.log (z/(h/d))
             else ((Real.pi:ℂ)/(Real.sin (Real.pi*a):ℝ))*(z/(h/d))^((a:ℂ)-1))) ∧
        ((fun e : ℝ => iteratedDeriv k (literalPeriod dim A D chi) (tau*(e:ℂ))-
          ((-1:ℂ)^k*A (0,0)*d^k*(literalGaussian dim:ℂ)*(Real.Gamma nu:ℂ)*
            Complex.exp (-(a:ℂ)*Lh-(nu:ℂ)*Lt))/(e^nu:ℝ))
          =O[𝓝[>] 0] (fun e => if nu=1 then 1+|Real.log e| else (1:ℝ))) ∧
        ∀ j : ℕ,j<k → (fun e : ℝ => iteratedDeriv j (literalPeriod dim A D chi) (tau*(e:ℂ)))
          =O[𝓝[>] 0] (fun e => if nu=1 ∧ j+1=k then 1+|Real.log e| else (1:ℝ)) := by
  rw [←source_shape hdim]
  change ∃ Lt Lh : ℂ, Complex.exp Lt=d*tau ∧ Complex.exp Lh=h ∧ _ ∧ _ ∧ _ ∧ _
  obtain ⟨Lt,Lh,ht,hl,harg,hm,hp,hgamma⟩ := collision_leading_compatible_logs dim (A (0,0)) hd hplane
  obtain ⟨R,hR,htheorem⟩ := local_period hdim hA hD hd hh herr hplane
  refine ⟨Lt,Lh,ht,hl,harg,hm,hp,R,hR,?_⟩
  intro chi hchi hb hone hsupp
  obtain ⟨result⟩ := htheorem chi hchi hb hone hsupp
  let p := result.decomposition
  refine ⟨p.regular,p.amplitude,p.direction,p.radius,p.regular_analytic,p.amplitude_analytic,?_,
    p.radius_pos,p.ray_positive,p.curvature_positive,?_,?_,?_⟩
  · simpa only [collisionAmplitudeCenter,literal_gaussian_value] using p.amplitude_zero
  · intro z hz hu
    refine ⟨(common_half_plane_ratio_slit ⟨p.direction,hu,p.curvature_positive⟩).2,?_⟩
    by_cases hn : (⌊radialShape dim⌋₊:ℝ)+1-radialShape dim=1 <;>
      simpa only [literal_period_value,collisionSingularity,collisionNu,collisionOrder,hn,ite_true,ite_false]
        using (p.integral_eq z hz hu).2
  · have HS := result.top_sharp
    rw [hgamma,literal_gaussian_value,literal_period_value] at HS
    by_cases hn : (⌊radialShape dim⌋₊:ℝ)+1-radialShape dim=1 <;>
      simpa only [collisionNu,collisionOrder,hn,ite_true,ite_false] using HS
  · intro j hj
    by_cases hn : (⌊radialShape dim⌋₊:ℝ)+1-radialShape dim=1 ∧ j+1=⌊radialShape dim⌋₊ <;>
      simpa only [literal_period_value,collisionNu,collisionOrder,hn,ite_true,ite_false] using result.lower_bound j hj

end
end LinIsing.UISDC.LocalPeriod
