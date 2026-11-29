import IsingCommon.UISDCPhysicalContours

/-! Summable envelopes for the original double-site particle expansion,
uniform on arbitrary compact subsets of the physical coupling domains. -/
noncomputable section
namespace LinIsing.UISDC.InteriorSite
open Set
open scoped Topology BigOperators

private theorem index_positive (phase : Phase) (k : ℕ) : 0<particleIndex phase k := by
  cases phase <;> simp [particleIndex]

private theorem index_injective (phase : Phase) : Function.Injective (particleIndex phase) := by
  intro k l he
  cases phase <;> simp [particleIndex] at he <;> omega

def siteEnvelope (r : ℝ) (u : ℤ × ℤ) : ℝ := r^u.1.natAbs*r^u.2.natAbs

theorem site_envelope_summable {r : ℝ} (hr : 0≤r) (h1 : r<1) : Summable (siteEnvelope r) :=
  (bilateral_geometric hr h1).mul_of_nonneg (bilateral_geometric hr h1)
    (fun _ => pow_nonneg hr _) (fun _ => pow_nonneg hr _)

private theorem bound_spatial_power {r : ℝ} (hr : 0≤r) (h1 : r≤1) {n : ℕ} (hn : 0<n)
    (u : ℤ × ℤ) : r^(n*(u.1.natAbs+u.2.natAbs)) ≤ siteEnvelope r u := by
  rw [siteEnvelope,←pow_add]
  exact pow_le_pow_of_le_one hr h1 (Nat.le_mul_of_pos_left _ hn)

/-- The compact bound before any rearrangement of the true particle and site
sums.  The same Gaussian remains valid after summing the lattice. -/
theorem compact_full_site {L : Set Coupling} (hL : IsCompact L) (hs : L⊆spectrumᶜ) :
    ∃ V : Set Coupling, IsOpen V ∧ L⊆V ∧ ∃ B≥0,∃ C>0,∃ κ>0,
      ∀ K∈V,∀ n : ℕ,0<n →
      ‖fullSiteSum K n‖ ≤ B*(C^n/(n.factorial:ℝ)*Real.exp (-κ*(n:ℝ)^2)) := by
  obtain ⟨V,hV,hLV,r,hr,hr',C,hC,κ,hκ,hb⟩ := compact_chosen_site hL hs
  have hg := site_envelope_summable hr.le hr'
  let B := ∑' u, siteEnvelope r u
  have hgr (u : ℤ × ℤ) : 0≤siteEnvelope r u :=
    mul_nonneg (pow_nonneg hr.le _) (pow_nonneg hr.le _)
  refine ⟨V,hV,hLV,B,tsum_nonneg hgr,C,hC,κ,hκ,?_⟩
  intro K hK n hn
  let D := C^n/(n.factorial:ℝ)*Real.exp (-κ*(n:ℝ)^2)
  let f := fun u : ℤ × ℤ => doubleSiteAt K (circleRadius K) n u.1.natAbs u.2.natAbs
  have hD : 0≤D := by dsimp [D]; positivity
  have hbound (u : ℤ × ℤ) : ‖f u‖≤D*siteEnvelope r u :=
    (hb K hK n _ _).trans (mul_le_mul_of_nonneg_left (bound_spatial_power hr.le hr'.le hn u) hD)
  have hmajor := hg.mul_left D
  have hf := hmajor.of_nonneg_of_le (fun u => norm_nonneg (f u)) hbound
  calc
    ‖fullSiteSum K n‖ ≤ ∑' u, ‖f u‖ := norm_tsum_le_tsum_norm hf
    _ ≤ ∑' u, D*siteEnvelope r u := hf.tsum_le_tsum hbound hmajor
    _ = B*D := by rw [tsum_mul_left,mul_comm]

/-- All positive orders and both unbounded lattice variables at once. -/
theorem compact_joint_majorant {L : Set Coupling} (hL : IsCompact L) (hs : L⊆spectrumᶜ)
    (phase : Phase) : ∃ V : Set Coupling, IsOpen V ∧ L⊆V ∧
      ∃ M : ℕ × (ℤ × ℤ) → ℝ, Summable M ∧ (∀ x,0≤M x) ∧
        ∀ K∈V,∀ x,‖doubleSiteAt K (circleRadius K) (particleIndex phase x.1)
          x.2.1.natAbs x.2.2.natAbs‖≤M x := by
  obtain ⟨V,hV,hLV,r,hr,hr',C,hC,κ,hκ,hb⟩ := compact_chosen_site hL hs
  let f := fun k : ℕ => C^(particleIndex phase k)/((particleIndex phase k).factorial:ℝ)
  have hf : Summable f := (Real.summable_pow_div_factorial C).comp_injective (index_injective phase)
  have hf₀ (k) : 0≤f k := by dsimp [f]; positivity
  have hg := site_envelope_summable hr.le hr'
  have hg₀ (u : ℤ × ℤ) : 0≤siteEnvelope r u :=
    mul_nonneg (pow_nonneg hr.le _) (pow_nonneg hr.le _)
  refine ⟨V,hV,hLV,fun x => f x.1*siteEnvelope r x.2,hf.mul_of_nonneg hg hf₀ hg₀,
    fun _ => mul_nonneg (hf₀ _) (hg₀ _),?_⟩
  intro K hK ⟨k,u⟩
  let n := particleIndex phase k
  have hdec : Real.exp (-κ*(n:ℝ)^2)≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (sq_nonneg _))
  have hleft : f k*Real.exp (-κ*(n:ℝ)^2)≤f k :=
    mul_le_of_le_one_right (hf₀ _) hdec
  exact (hb K hK n _ _).trans (mul_le_mul hleft (bound_spatial_power hr.le hr'.le (index_positive phase k) u)
    (pow_nonneg hr.le _) (hf₀ _))

theorem phase_in_complement (phase : Phase) : phaseDomain phase ⊆ spectrumᶜ := by
  have data : ∃ x y : ℝ, realPhase phase x y := by
    cases phase with
    | high =>
      refine ⟨Real.arsinh (1/2)/2,Real.arsinh (1/2)/2,?_⟩
      have hp := Real.arsinh_pos_iff.mpr (show 0<(1/2:ℝ) by norm_num)
      simp only [realPhase,show 2*(Real.arsinh (1/2)/2)=Real.arsinh (1/2) by ring,Real.sinh_arsinh]
      exact ⟨half_pos hp,half_pos hp,by norm_num,by norm_num⟩
    | low =>
      refine ⟨1,1,by constructor <;> norm_num [realPhase]; nlinarith [Real.self_le_sinh_iff.mpr (show (0:ℝ)≤2 by norm_num)]⟩
  obtain ⟨x,y,hxy⟩ := data
  rw [Components.physical_component phase hxy]
  exact connectedComponentIn_subset _ _

/-- Uniform majorant of the actual full-lattice weighted parity expansion in
each phase, including its fourth root. The particle powers remain integral. -/
theorem compact_global_particle (phase : Phase) {L : Set Coupling} (hL : IsCompact L)
    (hs : L⊆phaseDomain phase) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ k,0≤M k) ∧ ∀ k,∀ K∈L,‖globalParticle phase k K‖≤M k := by
  obtain ⟨V,_,hLV,B,hB,C,hC,κ,hκ,hb⟩ := compact_full_site hL (hs.trans (phase_in_complement phase))
  obtain ⟨P,hP⟩ := hL.exists_bound_of_continuousOn
    (show ContinuousOn p L from fun x _ => (Branches.product_analytic x).continuousAt.continuousWithinAt)
  obtain ⟨U,hU⟩ := hL.exists_bound_of_continuousOn
    ((Branches.prefix_analytic phase).continuousOn.mono hs)
  let P' := max P 1
  let U' := max U 0
  let D := P'*C
  have hp : 1≤P' := le_max_right _ _
  have hu : 0≤U' := le_max_right _ _
  have hD : 0<D := mul_pos (zero_lt_one.trans_le hp) hC
  let M := fun k => U'*B*(D^(particleIndex phase k)/((particleIndex phase k).factorial:ℝ))
  have hsM := ((Real.summable_pow_div_factorial D).comp_injective (index_injective phase)).mul_left (U'*B)
  refine ⟨M,hsM,fun k => by dsimp [M]; positivity,?_⟩
  intro k K hK
  let n := particleIndex phase k
  let j := match phase with | .high => k | .low => k+1
  have hj : j≤n := by cases phase <;> dsimp [j,n,particleIndex] <;> omega
  have hpow : ‖p K‖^j≤P'^n := (pow_le_pow_left₀ (norm_nonneg _) ((hP K hK).trans (le_max_left _ _)) _).trans
    (pow_le_pow_right₀ hp hj)
  have h₁ := hb K (hLV hK) n (index_positive phase k)
  have hdec : Real.exp (-κ*(n:ℝ)^2)≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (sq_nonneg _))
  have h₂ : ‖fullSiteSum K n‖ ≤ B*(C^n/(n.factorial:ℝ)) := h₁.trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hdec) hB)
  change ‖globalPrefix phase K * p K ^ j * fullSiteSum K n‖ ≤ M k
  rw [norm_mul,norm_mul,norm_pow]
  apply (mul_le_mul (mul_le_mul ((hU K hK).trans (le_max_left _ _)) hpow
    (pow_nonneg (norm_nonneg _) _) hu) h₂ (norm_nonneg _) (mul_nonneg hu (pow_nonneg (zero_le_one.trans hp) _))).trans_eq
  dsimp only [M,D,n]
  rw [mul_pow]
  ring

/-- The undifferentiated (a=b=0) member of the mixed-derivative convergence
statement, uniformly on every compact of the entire corresponding domain. -/
theorem physical_zero_jet (phase : Phase) {L : Set Coupling} (hL : IsCompact L) (hs : L⊆phaseDomain phase) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ k,0≤M k) ∧
      (∀ k,∀ K∈L,‖Targets.mixedDerivative 0 0 (globalParticle phase k) K‖≤M k) ∧
      ∀ K∈L,HasSum (fun k => Targets.mixedDerivative 0 0 (globalParticle phase k) K)
        (Targets.mixedDerivative 0 0 (susceptibility phase) K) := by
  obtain ⟨M,hM,h₀,hb⟩ := compact_global_particle phase hL hs
  simp only [Targets.mixedDerivative,iteratedDeriv_zero] 
  refine ⟨M,hM,h₀,hb,?_⟩
  intro K hK
  exact (Summable.of_norm_bounded hM (fun k => hb k K hK)).hasSum

end LinIsing.UISDC.InteriorSite
