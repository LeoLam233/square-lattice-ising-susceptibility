import IsingCommon.UISDCRealLatticeModes
import IsingCommon.UISDCRealSiteFourier
import IsingCommon.UISDCComponents

/-! Sum the actual two lattice coordinates in the order of §4. -/
noncomputable section
namespace LinIsing.UISDC.RealLattice
open Complex Real MeasureTheory Set Function PhysicalResidues
open scoped BigOperators Topology

def realZ {n : ℕ} (x y : ℝ) (q : Fin n→ℝ) : ℂ :=
  ∏ i,(Real.exp (-External.gamma x y (q i)):ℂ)

def sitePref (x y : ℝ) (n : ℕ) : ℂ :=
  (((External.realB x y)^((n:ℝ)/2)/((n.factorial:ℝ)*(2*Real.pi)^n):ℝ):ℂ)

def fluxProfile {n : ℕ} (x y : ℝ) (q : Fin n→ℝ) : ℂ :=
  (1+realZ x y q)/(1-realZ x y q)*(realSiteBase x y 0 q:ℂ)

theorem Z_continuous (phase : Phase) {x y : ℝ} (h : realPhase phase x y) (n : ℕ) :
    Continuous (@realZ n x y) := continuous_finsetProd _ (fun i _ =>
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (((real_gamma_continuous phase h).comp (continuous_apply i)).neg)))

theorem Z_inside (phase : Phase) {x y : ℝ} (h : realPhase phase x y)
    {m : ℕ} (q : Fin (m+1)→ℝ) : ‖realZ x y q‖<1 := by
  have each (i : Fin (m+1)) : ‖(Real.exp (-External.gamma x y (q i)):ℂ)‖<1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_lt_one_iff]
    exact neg_neg_of_pos (External.gamma_pos phase h _)
  unfold realZ
  rw [norm_prod,Fin.prod_univ_castSucc]
  have hp := Finset.prod_le_one₀ (s:=Finset.univ (α:=Fin m))
    (fun i _ => norm_nonneg (Real.exp (-External.gamma x y (q i.castSucc)):ℂ)) (fun i _ => (each i.castSucc).le)
  exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans_lt (by simpa only [one_mul] using each (Fin.last m))

theorem flux_continuous (phase : Phase) {x y : ℝ} (h : realPhase phase x y) (m : ℕ) :
    Continuous (@fluxProfile (m+1) x y) := by
  let Z := @realZ (m+1) x y
  have hc := Z_continuous phase h (m+1)
  have hn (q : Fin (m+1)→ℝ) : 1-realZ x y q≠0 := by
    have he := Z_inside phase h q
    intro eq
    rw [←sub_eq_zero.mp eq,norm_one] at he
    exact he.false
  exact ((continuous_const.add hc).div (continuous_const.sub hc) hn).mul
    (Complex.continuous_ofReal.comp (real_site_continuous phase h (m+1) 0))

theorem site_as_mode (phase : Phase) {x y : ℝ} (h : realPhase phase x y) (n : ℕ) (a b : ℤ) :
    (p ((x:ℂ),(y:ℂ)))^((n:ℂ)/2)*doubleSiteAt ((x:ℂ),(y:ℂ)) (circleRadius ((x:ℂ),(y:ℂ))) n a.natAbs b.natAbs =
    sitePref x y n*mode (fun q : Fin n→ℝ => (realSiteBase x y a.natAbs q:ℂ)) b := by
  rw [physical_real_site phase h n (a,b)]
  unfold mode
  simp_rw [←ISO.fourierAngle_character]
  rw [even_fourier_cosine _ (real_site_continuous phase h _ _) (real_site_neg x y _) b]
  unfold sitePref External.publishedSiteParticle ISO.fourierAngle
  rw [←Complex.ofReal_mul]
  rfl

theorem site_base_power {n : ℕ} (x y : ℝ) (a : ℕ) (q : Fin n→ℝ) :
    (realSiteBase x y a q:ℂ)=realZ x y q^a*(realSiteBase x y 0 q:ℂ) := by
  unfold realSiteBase realZ
  push_cast
  simp only [pow_zero,mul_one]
  ring

theorem sum_horizontal (phase : Phase) {x y : ℝ} (h : realPhase phase x y)
    (m : ℕ) (b : ℤ) :
    HasSum (fun a : ℤ => (p ((x:ℂ),(y:ℂ)))^(((m+1:ℕ):ℂ)/2)*
      doubleSiteAt ((x:ℂ),(y:ℂ)) (circleRadius ((x:ℂ),(y:ℂ))) (m+1) a.natAbs b.natAbs)
      (sitePref x y (m+1)*mode (@fluxProfile (m+1) x y) b) := by
  let H := fun q : Fin (m+1)→ℝ => (realSiteBase x y 0 q:ℂ)*ISO.angularCharacter b (∑ i,q i)
  have Hc : Continuous H := (Complex.continuous_ofReal.comp (real_site_continuous phase h _ _)).mul
    ((ISO.angularCharacter_continuous b).comp (by fun_prop))
  have hsum := (ISO.geometric_integral_compact (@realZ (m+1) x y) H
    (Z_continuous phase h _) Hc (fun q _ => Z_inside phase h q)).mul_left (sitePref x y (m+1))
  simp_rw [site_as_mode phase h]
  have term (a : ℤ) : mode (fun q : Fin (m+1)→ℝ => (realSiteBase x y a.natAbs q:ℂ)) b=
      ∫ q in ISO.angularCube (m+1),realZ x y q^a.natAbs*H q := by
    unfold mode
    apply setIntegral_congr_fun (ISO.cube_compact _).measurableSet
    intro q _
    change (realSiteBase x y a.natAbs q:ℂ)*ISO.angularCharacter b (∑ i,q i)=realZ x y q^a.natAbs*H q
    rw [site_base_power x y a.natAbs q]
    exact mul_assoc _ _ _
  simp_rw [term]
  simpa only [mode,fluxProfile,H,mul_assoc] using hsum

theorem Z_last {m : ℕ} (x y : ℝ) (q : Fin m→ℝ) :
    Periodic (fun t => realZ x y (Fin.snoc q t)) window := by
  intro t
  unfold realZ
  simp only [Fin.prod_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
  unfold External.gamma External.realW window
  rw [Real.cos_add_two_pi]

theorem flux_last (phase : Phase) {x y : ℝ} (h : realPhase phase x y) (m : ℕ) :
    lastPeriodic (@fluxProfile (m+1) x y) := by
  have fn (q : Fin (m+1)→ℝ) : (realSiteBase x y 0 q:ℂ)=
      outerDensity (realC x y) (External.realB x y) 0 0 (fun i => ISO.siteCirclePoint 1 (q i)) := by
    simpa [ISO.fourierAngle,ISO.anglePoint] using
      (outer_density_site phase h 0 0 q).symm
  intro q t
  have hz : realZ x y (Fin.snoc q (t+window))=realZ x y (Fin.snoc q t) := Z_last x y q t
  change fluxProfile x y (Fin.snoc q (t+window))=fluxProfile x y (Fin.snoc q t)
  unfold fluxProfile
  rw [hz,fn,fn]
  congr 2
  funext i
  cases i using Fin.lastCases with
  | last => simp only [Fin.snoc_last,ISO.siteCirclePoint,ISO.shifted_anglePoint,window]
  | cast j => simp only [Fin.snoc_castSucc]

theorem sitePref_nonzero (phase : Phase) {x y : ℝ} (h : realPhase phase x y) (n : ℕ) :
    sitePref x y n≠0 := by
  apply Complex.ofReal_ne_zero.mpr
  exact (div_pos (Real.rpow_pos_of_pos (physical_parameters phase h).2.1 _)
    (mul_pos (by positivity) (pow_pos Real.two_pi_pos _))).ne'

/-- For every n≥1 the true full-lattice site sum is the claimed total-angle
density at zero, evaluated after the horizontal geometric series. -/
theorem physical_site_zero_angle (phase : Phase) {x y : ℝ} (h : realPhase phase x y) (m : ℕ) :
    (p ((x:ℂ),(y:ℂ)))^(((m+1:ℕ):ℂ)/2)*fullSiteSum ((x:ℂ),(y:ℂ)) (m+1)=
      sitePref x y (m+1)*(2*(Real.pi:ℂ))*marginal (@fluxProfile (m+1) x y) 0 := by
  let K : Coupling := ((x:ℂ),(y:ℂ))
  let n := m+1
  let P := (p K)^((n:ℂ)/2)
  let v := fun z : ℤ×ℤ => doubleSiteAt K (circleRadius K) n z.1.natAbs z.2.natAbs
  have hs : Summable (fun z => ‖v z‖) := InteriorSite.chosen_site_summable (Components.real_point_out phase h) (Nat.succ_ne_zero m)
  have hswap : HasSum (fun z : ℤ×ℤ => P*v (z.2,z.1)) (P*∑' z,v z) :=
    (Equiv.prodComm ℤ ℤ).hasSum_iff.mpr (hs.of_norm.hasSum.mul_left P)
  have hfib : HasSum (fun b : ℤ => sitePref x y n*mode (@fluxProfile n x y) b) (P*∑' z,v z) :=
    hswap.prod_fiberwise (sum_horizontal phase h m)
  have hs' : Summable (mode (@fluxProfile n x y)) :=
    (summable_mul_left_iff (sitePref_nonzero phase h n)).mp hfib.summable
  have hh := (summable_modes_at_zero (flux_continuous phase h m) (flux_last phase h m) hs').mul_left (sitePref x y n)
  rw [mul_assoc]
  exact hfib.unique hh

end LinIsing.UISDC.RealLattice
