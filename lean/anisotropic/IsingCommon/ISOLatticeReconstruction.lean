import IsingCommon.ISOGeometricFlux

/-! ISO 199–220. The genuine reflection symmetry and lattice Fubini
step joining the two previously evaluated coordinate sums. -/
namespace LinIsing.ISO

noncomputable section
open MeasureTheory
open scoped Topology BigOperators

theorem site_even_second (n A : ℕ) (b : ℤ) (E : ℂ) :
    siteCoefficient n A (-b) E=siteCoefficient n A b E := by
  rw [siteCoefficient_as_fourier,siteCoefficient_as_fourier]
  congr 1
  let f := fun q : Fin n → ℝ => siteBase A E q*anglePoint (fourierAngle b q)
  have hθ (q : Fin n → ℝ) : fourierAngle b (-q)=fourierAngle (-b) q := by simp [fourierAngle]
  have hp (q : Fin n → ℝ) : f (-q)=siteBase A E q*anglePoint (fourierAngle (-b) q) := by simp only [f,siteBase_neg,hθ]
  have h := angular_integral_neg f
  simpa only [hp,f] using h

theorem site_abs_second (n A : ℕ) (b : ℤ) (E : ℂ) :
    siteCoefficient n A b E=siteCoefficient n A (b.natAbs:ℤ) E := by
  cases b with
  | ofNat n => rfl
  | negSucc k =>
    have he := site_even_second n A (Int.ofNat (k+1)) E
    exact he

theorem physical_particle_of_site_summable {m : ℕ} {E : ℂ} (hE : E.im≠0 ∨ 2 < |E.re|) (σ : Sign)
    (hs : Summable (fun x : ℤ × ℤ => ‖siteCoefficient (m+1) x.1.natAbs x.2 E‖)) :
    HasSum (fun x : ℤ × ℤ => signValue σ^(x.1+x.2)*siteCoefficient (m+1) x.1.natAbs x.2 E)
      (particleCoefficient σ (m+1) E) := by
  let f := fun x : ℤ × ℤ => signValue σ^(x.1+x.2)*siteCoefficient (m+1) x.1.natAbs x.2 E
  have hsign : ‖signValue σ‖=1 := by cases σ <;> simp [signValue]
  have hf : Summable f := hs.of_norm_bounded fun x => by simp [f,norm_zpow,hsign]
  have hrow (a : ℤ) : HasSum (fun b : ℤ => f (a,b)) (signValue σ^a*siteMarginal m a.natAbs E (signAngle σ)) := by
    have hB : Summable (fun b : ℤ => siteCoefficient (m+1) a.natAbs b E) := (hs.prod_factor a).of_norm
    have h := (physical_site_sum_second_coordinate (siteBase_continuous_slit _ hE) hB σ).mul_left (signValue σ^a)
    simpa [f,zpow_add₀ (norm_pos_iff.mp (hsign ▸ zero_lt_one)),mul_assoc] using h
  have hA := physical_site_sum_first_coordinate (m:=m) hE σ
  exact (hf.hasSum.prod_fiberwise hrow).unique hA ▸ hf.hasSum

end
end LinIsing.ISO
