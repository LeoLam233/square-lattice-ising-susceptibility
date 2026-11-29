import IsingCommon.ISOPairBound
import IsingCommon.ISOSlitRoot
import IsingCommon.ISOSiteMarginal

/-! Uniform real-angle bounds on every compact subset of the slit plane.
The first lattice coordinate has its physical root decay and the genuine
N-pair factor uses the common-contour estimate, ISO 198–204. -/
namespace LinIsing.ISO

noncomputable section
open MeasureTheory Set Metric
open scoped Topology BigOperators

theorem reciprocal_modulus_gap {z w : ℂ} {ρ : ℝ} (hz : ‖z‖≤ρ) (hw : ‖w‖≤ρ) :
    1-ρ^2 ≤ ‖1-z*w‖ := by
  calc
    _ ≤ ‖(1:ℂ)‖-‖z*w‖ := by
      rw [norm_one,norm_mul,pow_two]
      linarith [mul_le_mul hz hw (norm_nonneg _) ((norm_nonneg _).trans hz)]
    _ ≤ _ := norm_sub_norm_le _ _

theorem compact_slit_factors {L : Set ℂ} (hL : IsCompact L) (hslit : ∀ E∈L, E.im≠0 ∨ 2 < |E.re|) :
    ∃ ρ B C : ℝ, 0<ρ ∧ ρ<1 ∧ 0<B ∧ 0<C ∧ ∀ E∈L,
      (∀ t∈angleWindow, ‖angleRoot E (t:ℂ)‖≤ρ ∧ ‖oneBody (angleRoot E (t:ℂ))‖≤B) ∧
      ∀ (n : ℕ) (q : Fin n → ℝ), q∈angularCube n →
        ‖actualPairs (fun i => angleRoot E (q i)) (fun i => (q i:ℂ))‖ ≤ (C*(n:ℝ)^(3/4:ℝ))^n := by
  by_cases hne : L.Nonempty
  · let K := L ×ˢ (Complex.ofReal '' angleWindow)
    let U : Set (ℂ × ℂ) := {w | offSegment (w.1-Complex.cos w.2)}
    let u := fun w : ℂ × ℂ => angleRoot w.1 w.2
    have hcK : IsCompact K := hL.prod (isCompact_Icc.image Complex.continuous_ofReal)
    have hoU : IsOpen U := offSegment_open.preimage (by fun_prop : Continuous (fun w : ℂ × ℂ => w.1-Complex.cos w.2))
    have hKU : K⊆U := by
      rintro ⟨E,z⟩ ⟨hE,t,_,rfl⟩
      change offSegment (E-Complex.cos (t:ℂ))
      rw [←Complex.ofReal_cos]
      exact energy_angle_offSegment (hslit E hE) t
    have hu : ContinuousOn u U := fun w hw => (physical_root_joint_analytic hw).continuousAt.continuousWithinAt
    have hbd (w : ℂ × ℂ) (hw : w∈K) : ‖u w‖<1 := (diskRoot_spec (hKU hw)).2
    have hneK : K.Nonempty := by
      obtain ⟨E,hE⟩ := hne
      exact ⟨(E,((0:ℝ):ℂ)),hE,0,by constructor <;> linarith [Real.pi_pos],rfl⟩
    obtain ⟨v,hv,hmax⟩ := hcK.exists_isMaxOn hneK (hu.mono hKU).norm
    let ρ := (1+‖u v‖)/2
    have hρ : 0<ρ := by dsimp [ρ]; positivity
    have hρ1 : ρ<1 := by dsimp [ρ]; linarith [hbd v hv]
    have hb (w : ℂ × ℂ) (hw : w∈K) : ‖u w‖≤ρ := by
      have htop : ‖u w‖≤‖u v‖ := hmax hw
      dsimp [ρ]; linarith only [htop,hbd v hv]
    let d := 1-ρ^2
    have hd : 0<d := by dsimp [d]; nlinarith [mul_pos (sub_pos.mpr hρ1) (by linarith : 0<1+ρ)]
    have hpair (E z w : ℂ) (hz : (E,z)∈K) (hw : (E,w)∈K) : d≤‖1-angleRoot E z*angleRoot E w‖ :=
      reciprocal_modulus_gap (z:=angleRoot E z) (w:=angleRoot E w) (ρ:=ρ) (hb (E,z) hz) (hb (E,w) hw)
    obtain ⟨C,hC,hprod⟩ := physical_pair_bound ℂ inferInstance K U id angleRoot hcK hoU hKU hu
      (fun E z h => ⟨(diskRoot_analytic_offSegment h).comp (f:=fun w : ℂ => E-Complex.cos w) (analyticAt_const.sub Complex.analyticAt_cos),(diskRoot_spec h).1⟩)
      d hd hpair
    refine ⟨ρ,2*ρ/d,C,hρ,hρ1,by positivity,hC,?_⟩
    intro E hE
    have htK (t : ℝ) (ht : t∈angleWindow) : (E,(t:ℂ))∈K := ⟨hE,t,ht,rfl⟩
    refine ⟨?_,fun n q hq => hprod n E (fun i => (q i:ℂ)) (fun i => htK _ (mem_univ_pi.mp hq i))⟩
    intro t ht
    have ht' := htK t ht
    have hnorm := hb _ ht'
    refine ⟨hnorm,?_⟩
    unfold oneBody
    rw [norm_div,norm_mul,Complex.norm_ofNat]
    apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnorm (by norm_num)) hd
    simpa only [pow_two] using hpair E _ _ ht' ht'
  · exact ⟨1/2,1,1,by norm_num,by norm_num,zero_lt_one,zero_lt_one,fun E hE => (hne ⟨E,hE⟩).elim⟩

theorem angle_cube_real_volume (n : ℕ) : (volume : Measure (Fin n → ℝ)).real (angularCube n)=(2*Real.pi)^n := by
  rw [angularCube,pi_univ_Icc,Measure.real,Real.volume_Icc_pi_toReal (by intro i; dsimp; linarith [Real.pi_pos])]
  simp [two_mul]

theorem angular_param_character_unit (b : ℤ) (θ : ℝ) : ‖anglePoint θ ^ b‖=1 := by
  rw [norm_zpow]
  have h : ‖anglePoint θ‖=1 := by simp [anglePoint,Complex.norm_exp]
  rw [h,one_zpow]

theorem compact_site_first_bound {L : Set ℂ} (hL : IsCompact L) (hslit : ∀ E∈L, E.im≠0 ∨ 2 < |E.re|) :
    ∃ ρ C : ℝ, 0<ρ ∧ ρ<1 ∧ 0<C ∧ ∀ E∈L, ∀ (n A : ℕ) (b : ℤ),
      ‖siteCoefficient n A b E‖ ≤ (C*(n:ℝ)^(3/4:ℝ))^n*ρ^(n*A)/(n.factorial:ℝ) := by
  obtain ⟨ρ,B,C,hρ,h1,hB,hC,hall⟩ := compact_slit_factors hL hslit
  refine ⟨ρ,C*B,hρ,h1,mul_pos hC hB,?_⟩
  intro E hE n A b
  obtain ⟨hbody,hpairs⟩ := hall E hE
  let f := fun q : Fin n → ℝ => actualPairs (fun i => angleRoot E (q i)) (fun i => (q i:ℂ)) *
    ∏ i, angleRoot E (q i)^A * anglePoint (q i)^b * oneBody (angleRoot E (q i))
  let M := (C*(n:ℝ)^(3/4:ℝ))^n*(ρ^A*B)^n
  have hpt (q : Fin n → ℝ) (hq : q∈angularCube n) : ‖f q‖ ≤ M := by
    rw [show ‖f q‖=‖actualPairs (fun i => angleRoot E (q i)) (fun i => (q i:ℂ))‖ *
      ∏ i,‖angleRoot E (q i)^A*anglePoint (q i)^b*oneBody (angleRoot E (q i))‖ by simp only [f,norm_mul,norm_prod]]
    apply mul_le_mul (hpairs n q hq) _ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    rw [show (ρ^A*B)^n=∏ _i : Fin n,ρ^A*B by simp]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    obtain ⟨hu,hb⟩ := hbody _ (mem_univ_pi.mp hq i)
    rw [norm_mul,norm_mul,norm_pow,angular_param_character_unit,mul_one]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu _) hb (norm_nonneg _) (pow_nonneg hρ.le _)
  have hi := norm_setIntegral_le_of_norm_le_const (μ:=volume) (cube_compact n).measure_lt_top hpt
  rw [angle_cube_real_volume] at hi
  change ‖((n.factorial:ℂ)*(2*(Real.pi:ℂ))^n)⁻¹*(∫ q in angularCube n, f q)‖ ≤ _
  have hnorm : ‖((n.factorial:ℂ)*(2*(Real.pi:ℂ))^n)⁻¹‖=((n.factorial:ℝ)*(2*Real.pi)^n)⁻¹ := by
    rw [norm_inv,norm_mul,norm_pow,norm_mul,Complex.norm_natCast,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  rw [norm_mul,hnorm]
  apply (mul_le_mul_of_nonneg_left hi (by positivity)).trans
  apply le_of_eq
  dsimp [M]
  rw [pow_mul,mul_pow,mul_pow,mul_pow,mul_pow]
  have hf : (n.factorial:ℝ)≠0 := by exact_mod_cast n.factorial_ne_zero
  field_simp [hf,Real.pi_ne_zero]
  ring

end
end LinIsing.ISO
