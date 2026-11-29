import IsingCommon.UISDCRealSiteFourier
import IsingCommon.UISDCParticleMajorants

/-! Exponential clustering of the particular homogeneous state's actual
two-spin function follows from the published site expansion and the
anisotropic compact contour bound, before any identification of states. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Real Complex MeasureTheory Set Filter BoundaryJets.Physical
open scoped Topology BigOperators

def connectedValue (phase : Phase) (x y : ℝ) (μ : Measure External.Configuration) (v : LatticeSite) :=
  External.correlation μ v-realSquaredMagnetization phase (External.realP x y)

def distanceIndex (v : LatticeSite) : ℕ := v.1.natAbs+v.2.natAbs

theorem physical_power_norm (phase : Phase) {x y : ℝ} (h : realPhase phase x y) (n : ℕ) :
    ‖p ((x:ℂ),(y:ℂ))^((n:ℂ)/2)‖=(External.realP x y^(1/2:ℝ))^n := by
  have hP : 0<External.realP x y := mul_pos (Real.sinh_pos_iff.mpr (by linarith [h.1]))
    (Real.sinh_pos_iff.mpr (by linarith [h.2.1]))
  have he : p ((x:ℂ),(y:ℂ))=(External.realP x y:ℂ) := by
    unfold p S T z w External.realP
    push_cast
    rfl
  rw [he,show (n:ℂ)/2=(((n:ℝ)/2:ℝ):ℂ) by push_cast; rfl,←Complex.ofReal_cpow hP.le,
    Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg hP.le _),←Real.rpow_natCast,←Real.rpow_mul hP.le]
  congr 1
  ring

theorem particle_positive (phase : Phase) (k : ℕ) : 0<particleIndex phase k := by
  cases phase <;> simp [particleIndex]

theorem particle_injective (phase : Phase) : Function.Injective (particleIndex phase) := by
  intro k j h
  cases phase <;> simp [particleIndex] at h <;> omega

theorem real_site_majorant (phase : Phase) {x y : ℝ} (h : realPhase phase x y) :
    ∃ r>0,r<1 ∧ ∃ M : ℕ→ℝ,Summable M ∧ (∀ k,0≤M k) ∧ ∀ k v,
      |External.realPrefix phase (External.realP x y)*External.publishedSiteParticle x y v (particleIndex phase k)|≤
        M k*r^(distanceIndex v) := by
  let K : Coupling := ((x:ℂ),(y:ℂ))
  have hk : K∉spectrum := Components.real_point_out phase h
  obtain ⟨V,_,hV,r,hr,h1,C,hC,κ,hκ,hsite⟩ := InteriorSite.compact_chosen_site (L:={K}) isCompact_singleton (singleton_subset_iff.mpr hk)
  let P := External.realP x y^(1/2:ℝ)
  let e := External.realPrefix phase (External.realP x y)
  let f := fun k => (P*C)^particleIndex phase k/((particleIndex phase k).factorial:ℝ)
  have hP : 0<P := Real.rpow_pos_of_pos (mul_pos (Real.sinh_pos_iff.mpr (by linarith [h.1]))
    (Real.sinh_pos_iff.mpr (by linarith [h.2.1]))) _
  have hs : Summable f := (Real.summable_pow_div_factorial (P*C)).comp_injective (particle_injective phase)
  have hn (k) : 0≤f k := by dsimp [f];positivity
  refine ⟨r,hr,h1,fun k => |e| * f k,hs.mul_left _,fun k => mul_nonneg (abs_nonneg _) (hn k),?_⟩
  intro k v
  let n := particleIndex phase k
  have hfirst := PhysicalResidues.physical_real_site phase h n v
  have hh := congrArg norm hfirst
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,physical_power_norm phase h] at hh
  have hg : Real.exp (-κ*(n:ℝ)^2)≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  have hD := hsite K (hV (mem_singleton K)) n v.1.natAbs v.2.natAbs
  have hpw : r^(n*distanceIndex v)≤r^distanceIndex v :=
    pow_le_pow_of_le_one hr.le h1.le (Nat.le_mul_of_pos_left _ (particle_positive phase k))
  have hsite' : ‖doubleSiteAt K (circleRadius K) n v.1.natAbs v.2.natAbs‖≤
      (C^n/(n.factorial:ℝ))*r^distanceIndex v :=
    hD.trans (mul_le_mul (mul_le_of_le_one_right (by positivity) hg) hpw (pow_nonneg hr.le _) (by positivity))
  rw [abs_mul,←hh]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsite' (pow_nonneg hP.le _)) (abs_nonneg _)).trans_eq
  dsimp only [f,n,P,e]
  rw [mul_pow]
  ring

theorem homogeneous_state_clustered (input : External.publishedONGP) (phase : Phase)
    {x y : ℝ} (h : realPhase phase x y) :
    ∃ μ : Measure External.Configuration, External.homogeneousGibbs x y μ ∧
      (∀ v,HasSum (fun k : ℕ => External.realPrefix phase (External.realP x y)*
        External.publishedSiteParticle x y v (particleIndex phase k)) (connectedValue phase x y μ v)) ∧
      ∃ r>0,r<1 ∧ ∃ D≥0,∀ v,|connectedValue phase x y μ v|≤D*r^(distanceIndex v) := by
  obtain ⟨_,μ,hμ,hm⟩ := input phase x y h
  obtain ⟨r,hr,h1,M,hM,hM₀,hb⟩ := real_site_majorant phase h
  refine ⟨μ,hμ,hm,r,hr,h1,∑' k,M k,tsum_nonneg hM₀,?_⟩
  intro v
  let f := fun k : ℕ => External.realPrefix phase (External.realP x y)*
    External.publishedSiteParticle x y v (particleIndex phase k)
  let d := r^(distanceIndex v)
  have hmajor := hM.mul_right d
  have ha : Summable (fun k => ‖f k‖) := hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by simpa [f,Real.norm_eq_abs] using hb k v)
  have hval : ∑' k,f k=connectedValue phase x y μ v := (hm v).tsum_eq
  rw [←hval,←Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm ha).trans
  rw [←tsum_mul_right]
  exact ha.tsum_le_tsum (fun k => by simpa [f,Real.norm_eq_abs] using hb k v) hmajor

theorem exponential_estimate {r D : ℝ} (hr : 0<r) (h1 : r<1) (f : LatticeSite→ℝ)
    (h : ∀ v,|f v|≤D*r^(distanceIndex v)) :
    ∃ c>0,∀ v,|f v|≤D*Real.exp (-c*(distanceIndex v:ℝ)) := by
  refine ⟨-Real.log r,neg_pos.mpr (Real.log_neg hr h1),?_⟩
  intro v
  rw [neg_neg,mul_comm (Real.log r),Real.exp_nat_mul,Real.exp_log hr]
  exact h v

end LinIsing.UISDC.Gibbs
