import IsingCommon.ISOLatticeShells
import IsingCommon.ISOUpperSiteJet

/-! Symmetric physical site terms, their true boundary jets, and a common
summable envelope for both signs, both parities and every derivative m≤j. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def orderedTailTerm (p : Phase) (σ : Sign) (K : ℕ) (i : ℕ × Site) (E : ℂ) : ℂ :=
  if K<particleNumber p i.1 then signValue σ^(i.2.1+i.2.2)*
    siteCoefficient (particleNumber p i.1) (siteRadius i.2) (siteSmallCoordinate i.2:ℤ) E else 0

def extendedTailSiteJet (p : Phase) (σ : Sign) (K m : ℕ) (i : ℕ × Site) (E : ℂ) : ℂ :=
  if K<particleNumber p i.1 then signValue σ^(i.2.1+i.2.2)*
    upperJet (siteCoefficient (particleNumber p i.1) (siteRadius i.2) (siteSmallCoordinate i.2:ℤ)) m E else 0

theorem orderedTailTerm_function (p : Phase) (σ : Sign) (K : ℕ) (i : ℕ × Site) :
    orderedTailTerm p σ K i = if K<particleNumber p i.1 then
      (fun z => signValue σ^(i.2.1+i.2.2)*siteCoefficient (particleNumber p i.1) (siteRadius i.2) (siteSmallCoordinate i.2:ℤ) z) else (fun _ => 0) := by
  funext z; unfold orderedTailTerm; split_ifs <;> rfl

theorem extendedTailSiteJet_function (p : Phase) (σ : Sign) (K m : ℕ) (i : ℕ × Site) :
    extendedTailSiteJet p σ K m i = if K<particleNumber p i.1 then
      (fun z => signValue σ^(i.2.1+i.2.2)*upperJet (siteCoefficient (particleNumber p i.1) (siteRadius i.2) (siteSmallCoordinate i.2:ℤ)) m z) else (fun _ => 0) := by
  funext z; unfold extendedTailSiteJet; split_ifs <;> rfl

theorem ordered_site_identity (n : ℕ) (q : Site) {E : ℂ} (hE : E∈slitEnergySet) :
    siteCoefficient n (siteRadius q) (siteSmallCoordinate q:ℤ) E=siteCoefficient n q.1.natAbs q.2 E := by
  rw [site_abs_second n q.1.natAbs q.2]
  by_cases h : q.2.natAbs≤q.1.natAbs
  · simp [siteRadius,siteSmallCoordinate,max_eq_left h,min_eq_right h]
  · simpa [siteRadius,siteSmallCoordinate,max_eq_right (le_of_not_ge h),min_eq_left (le_of_not_ge h)] using
      physical_site_interchange n q.2.natAbs q.1.natAbs hE

theorem ordered_physical_tail_sum (p : Phase) (σ : Sign) (K : ℕ) {E : ℂ} (hE : E∈slitEnergySet) :
    (∑' i,orderedTailTerm p σ K i E)=tailEnergy p σ K E := by
  rw [tailEnergy,selected_site_sum p σ (fun k => K<particleNumber p k) hE]
  apply tsum_congr
  intro i
  simp only [orderedTailTerm,signedSite,ordered_site_identity _ _ hE]

theorem analytic_orderedTailTerm (p : Phase) (σ : Sign) (K : ℕ) (i : ℕ × Site) :
    AnalyticOnNhd ℂ (orderedTailTerm p σ K i) slitEnergySet := by
  intro z hz
  by_cases h : K<particleNumber p i.1
  · rw [orderedTailTerm_function,ite_eq_left h]; exact analyticAt_const.mul (physical_site_analytic (particleNumber p i.1) (siteRadius i.2) (siteSmallCoordinate i.2) z hz)
  · rw [orderedTailTerm_function,ite_eq_right h]; exact analyticAt_const

theorem extended_tail_site_on_upper (p : Phase) (σ : Sign) (K m : ℕ) (i : ℕ × Site) {z : ℂ} (hz : z∈openUpper) :
    extendedTailSiteJet p σ K m i z=iteratedDeriv m (orderedTailTerm p σ K i) z := by
  have hIm : z.im≠0 := (show 0<z.im from hz).ne'
  by_cases h : K<particleNumber p i.1
  · rw [orderedTailTerm_function,ite_eq_left h,iteratedDeriv_const_mul_field]; simp only [extendedTailSiteJet,ite_eq_left h,upperJet,ite_eq_right hIm]
  · rw [orderedTailTerm_function,ite_eq_right h,iteratedDeriv_fun_const_zero]; simp only [extendedTailSiteJet,ite_eq_right h]

theorem extended_tail_site_continuous {a b H : ℝ} (ha : 0<a) (hb : b<2)
    (p : Phase) (σ : Sign) (K m : ℕ) (i : ℕ × Site) :
    ContinuousOn (extendedTailSiteJet p σ K m i) (collar a b H) := by
  by_cases h : K<particleNumber p i.1
  · rw [extendedTailSiteJet_function,ite_eq_left h]; exact (continuousOn_const.mul (physical_site_upperJet_continuous (H:=H) ha hb (particleNumber p i.1) (siteRadius i.2) (siteSmallCoordinate i.2) m))
  · rw [extendedTailSiteJet_function,ite_eq_right h]; exact continuousOn_const

theorem siteParticleMajorant_mono {C D : ℝ} (hC : 0≤C) (hCD : C≤D) (n : ℕ) :
    siteParticleMajorant C n≤siteParticleMajorant D n := by unfold siteParticleMajorant; gcongr

theorem all_tail_site_jet_bounds {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ H>0, ∀ j : ℕ, ∃ D>0,
      (∀ x∈Icc a b, ∀ y∈Icc 0 H, ∀ n A B : ℕ, 1≤n → B≤A →
        ∃ w : ℂ, siteJetValue n A B j x y w ∧ ‖w‖≤siteParticleMajorant D n*(1+(A:ℝ))^((j:ℝ)-(n:ℝ)/2)) ∧
      (∀ p σ m, m≤j → ∀ i z, z∈collar a b H →
        ‖extendedTailSiteJet p σ (2*j+4) m i z‖≤tailLatticeMajorant p D i) := by
  obtain ⟨H,hH,hm⟩ := physical_site_derivative_bound ha hb
  choose C hC hbound using hm
  refine ⟨H,hH,?_⟩
  intro j
  let D := ∑ m∈Finset.range (j+1), C m
  have hD (m : ℕ) (hm : m≤j) : C m≤D :=
    Finset.single_le_sum (fun k _ => (hC k).le) (Finset.mem_range.mpr (by omega : m<j+1))
  have hDpos := (hC j).trans_le (hD j le_rfl)
  refine ⟨D,hDpos,?_,?_⟩
  · intro x hx y hy n A B hn hBA
    obtain ⟨w,hw,hb'⟩ := hbound j x hx y hy n A B hn hBA
    exact ⟨w,hw,hb'.trans (mul_le_mul_of_nonneg_right (siteParticleMajorant_mono (hC j).le (hD j le_rfl) n) (by positivity))⟩
  intro p σ m hm i z hz
  let n := particleNumber p i.1
  let A := siteRadius i.2
  let B := siteSmallCoordinate i.2
  have hnt : 0≤tailLatticeMajorant p D i := by dsimp [tailLatticeMajorant,siteParticleMajorant]; positivity
  by_cases hk : 2*j+4<particleNumber p i.1
  · have hBA : B≤A := (min_le_left _ _).trans (le_max_left _ _)
    obtain ⟨w,hw,hb'⟩ := hbound m z.re hz.1 z.im hz.2 n A B (physical_phase_order_positive p i.1) hBA
    have he : energyHeight z.re z.im=z := Complex.re_add_im z
    have hjet := upperJet_site_value hw
    rw [he] at hjet
    have hs : ‖signValue σ^(i.2.1+i.2.2)‖=1 := by cases σ <;> simp [signValue]
    rw [extendedTailSiteJet,ite_eq_left hk,norm_mul,hs,one_mul]
    change ‖upperJet (siteCoefficient n A (B:ℤ)) m z‖≤_
    rw [hjet]
    exact hb'.trans <| mul_le_mul (siteParticleMajorant_mono (hC m).le (hD m hm) n)
      (site_shell_radius_factor hm hk A) (by positivity) (by dsimp [siteParticleMajorant]; positivity)
  · simpa [extendedTailSiteJet,hk] using hnt

end
end LinIsing.ISO
