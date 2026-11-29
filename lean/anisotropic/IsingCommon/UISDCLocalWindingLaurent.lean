import IsingCommon.UISDCLocalMovingAnalytic

/-! For n=p(2k+1), extract the local Laurent residue and the positively
oriented Cauchy coefficient at every shape, including Vandermonde
coincidences. The sign of the coefficient differs from that of the
Laurent residue. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators Interval

theorem prescribed_winding_laurent {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ σ>0,∃ C>0,∀ᶠ k : ℕ in atTop,
      let n := resonantParticle F.denominator k
      ∃ T : complexPlane n→ℂ,AnalyticOnNhd ℂ T (shapeBall n σ) ∧ ∀ v∈shapeBall n σ,
        let t := T v
        let q := fun i => windingCenter n+(v:Fin n→ℂ) i
        let φ := phase F
        let B := fun z : ℂ => F.chart z η
        let l := fun z : ℂ => chosenLog F.logSheet (B z)
        let G := fun z => edgeGamma φ B z q
        let H := fun z => edgeDividedWeight φ B (l z) z q
        let Hraw := fun z => edgeWeight φ B (l z) z q
        let ρ := residueConstant F η n*exp (residueLog F η t (v:Fin n→ℂ))
        exp (-G t)=1 ∧ deriv G t≠0 ∧ ‖residueLog F η t (v:Fin n→ℂ)‖≤C*(n:ℝ)*displacementSquare n v ∧
        ∃ A : ℂ→ℂ,AnalyticAt ℂ A t ∧ A t≠0 ∧ A t=2*H t/deriv G t ∧ A t= -ρ ∧
        (∀ᶠ z in 𝓝[≠] t,cothWeight G H z=A z/(z-t) ∧ cothWeight G Hraw z=edgeVandermonde q*A z/(z-t)) ∧
        Tendsto (fun z => (z-t)*cothWeight G Hraw z) (𝓝[≠] t) (𝓝 (-(edgeVandermonde q*ρ))) ∧
        ∀ j : ℕ, ∀ r>0,r<‖t‖ →
          ((2*(Real.pi:ℂ)*I)⁻¹)*(∮ z in C(0,r),(1/z^(j+1))*((edgeVandermonde q*A t)/(z-t)))=
            edgeVandermonde q*ρ/t^(j+1) := by
  obtain ⟨_,_,S,hS,L,hL,_,_,C,hC,hT⟩ := physical_moving_density hF hη
  obtain ⟨S',hS',hA⟩ := winding_pole_analytic_at_root hF hη hL
  let σ := min S S'
  refine ⟨σ,lt_min hS hS',C,hC,?_⟩
  have htop := resonantParticle_tendsto (by have hp := hF.1;omega : 0<F.denominator)
  filter_upwards [htop.eventually hT,htop.eventually hA,htop.eventually (eventually_ge_atTop (1:ℕ))] with k hT hA hn
  let n := resonantParticle F.denominator k
  obtain ⟨T,hhol,hT⟩ := hT (resonant_odd hF.2.1 k)
  have hsub : shapeBall n σ⊆shapeBall n S := fun v hv => (show displacementSquare n v<σ from hv).trans_le (min_le_left _ _)
  refine ⟨T,hhol.mono hsub,?_⟩
  intro v hv
  let t := T v
  let w : Fin n→ℂ := v
  let q := fun i => windingCenter n+w i
  let φ := phase F
  let B := fun z : ℂ => F.chart z η
  let l := fun z : ℂ => chosenLog F.logSheet (B z)
  let G := fun z => edgeGamma φ B z q
  let H := fun z => edgeDividedWeight φ B (l z) z q
  let Hraw := fun z => edgeWeight φ B (l z) z q
  let ρ := residueConstant F η n*exp (residueLog F η t w)
  obtain ⟨_,hroot,hD,hU,_,hquot,_,hlog,_⟩ := hT v (hsub hv)
  have hρ : ρ≠0 := mul_ne_zero (residue_constant_ne_zero hF η hn) (exp_ne_zero _)
  have he : (-2)*H t/deriv G t=ρ := hquot
  have hH : H t≠0 := fun hz=>hρ (by rw [←he,hz,mul_zero,zero_div])
  have hG := (windingField_zero_iff F η w t hn).mp hroot
  have hres : exp (-G t)=1 := by
    change exp (-edgeGamma φ B t q)=1
    rw [show edgeGamma φ B t q=(n:ℂ)*((φ:ℂ)*I) from hG,←neg_mul]
    exact prescribed_phase_exp hF k
  obtain ⟨hg,ha⟩ := hA w t ((show displacementSquare n w<σ from hv).trans_le (min_le_right _ _)) hU hH
  obtain ⟨A,hAn,hAt,hAz,hbes,hlim⟩ := simple_coth_pole (G:=G) (H:=H) (t:=t) hg ha hres hD hH
  have hsign : A t= -ρ := by rw [hAt,←he];ring
  have hnorm : ∀ z,cothWeight G Hraw z=edgeVandermonde q*cothWeight G H z := by
    intro z
    change _*edgeWeight φ B (l z) z q=_
    rw [raw_weight_factor]
    unfold cothWeight
    ring
  refine ⟨hres,hD,hlog,A,hAn,hAz,hAt,hsign,?_,?_,?_⟩
  · filter_upwards [hbes] with z hz
    exact ⟨hz,(hnorm z).trans (by rw [hz];ring)⟩
  · have hh := hlim.const_mul (edgeVandermonde q)
    rw [show 2*H t/deriv G t= -ρ from hAt.symm.trans hsign,mul_neg] at hh
    exact hh.congr (fun z => by rw [hnorm z];ring)
  · intro j r hr ht
    rw [oriented_pole_coefficient (edgeVandermonde q*A t) hr ht j,hsign,mul_neg,neg_neg]

end
end LinIsing.UISDC.Negative
