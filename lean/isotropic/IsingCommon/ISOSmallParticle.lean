import IsingCommon.ISOSmallRoot

/-! Integrate the uniform near-zero bounds for the true N-particle
integral to obtain the exponent N² in ISO 221–223. -/
namespace LinIsing.ISO

noncomputable section
open Set MeasureTheory
open scoped Topology BigOperators

theorem small_bulk_density {n : ℕ} (hn : 0<n) (σ : Sign) {s : ℂ} (hs : s≠0) (ht : ‖s‖≤1/8) (q : Fin n → ℝ) :
    ‖bulkDensity σ (fun i => angleRoot (energy s) (q i)) (fun i => (q i:ℂ))‖ ≤ 3*(8*‖s‖)^(n*n) := by
  let t := ‖s‖
  let u := fun i => angleRoot (energy s) (q i)
  let z := fun i => anglePoint (q i:ℂ)
  let Z := signValue σ*∏ i,u i
  have hu (i) : ‖u i‖≤2*t := small_physical_root hs ht (q i)
  have hz (i) : ‖z i‖=1 := by simp [z,anglePoint,Complex.norm_exp]
  have hsign : ‖signValue σ‖=1 := by cases σ <;> simp [signValue]
  have ht0 : 0≤t := norm_nonneg _
  have hprod : ‖Z‖≤1/2 := by
    rw [show ‖Z‖=∏ i,‖u i‖ by simp [Z,hsign]]
    calc
      _ ≤ ∏ _i : Fin n,2*t := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hu i)
      _ = (2*t)^n := by simp
      _ ≤ (2*t)^1 := pow_le_pow_of_le_one (by positivity) (by dsimp [t]; linarith) hn
      _ ≤ _ := by simp; dsimp [t]; linarith
  have hquot : ‖(1+Z)/(1-Z)‖≤3 := by
    have hden := norm_sub_norm_le (1:ℂ) Z
    have hnum := norm_add_le (1:ℂ) Z
    rw [norm_one] at hden hnum
    rw [norm_div]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hpair (i j) := small_pairSquared ht (hu i) (hu j) (hz i) (hz j)
  have hp : ‖actualPairs u (fun i => (q i:ℂ))‖≤((8*t)^2)^(pairCount n) := by
    unfold actualPairs pairProduct
    simp only [norm_prod]
    have h := Finset.prod_le_prod₀ (s:=Finset.univ) (fun (j : Fin n) _ => Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      (fun (j : Fin n) _ => Finset.prod_le_prod₀ (s:=Finset.univ) (fun (_i : Fin j.val) _ => norm_nonneg _)
        (fun (i : Fin j.val) _ => hpair ⟨i.val,i.isLt.trans j.isLt⟩ j))
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_pow_eq_pow_sum,sum_finite_ranks] using h
  have hb : ‖∏ i,oneBody (u i)‖ ≤ (8*t)^n := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _i : Fin n,8*t := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => small_oneBody ht (hu i))
      _ = _ := by simp
  change ‖(1+Z)/(1-Z)*actualPairs u (fun i => (q i:ℂ))*(∏ i,oneBody (u i))‖≤_
  rw [norm_mul,norm_mul]
  have hbound := mul_le_mul (mul_le_mul hquot hp (norm_nonneg _) (by norm_num)) hb (norm_nonneg _) (by positivity)
  calc
    _ ≤ 3*((8*t)^2)^(pairCount n)*(8*t)^n := hbound
    _ = _ := by rw [←pow_mul,mul_assoc,←pow_add,twice_pairCount_add]

theorem small_particle_bound (n : ℕ) (hn : 0<n) (σ : Sign) {s : ℂ} (hs : s≠0) (ht : ‖s‖≤1/8) :
    ‖particleCoefficient σ n (energy s)‖≤3*(8*‖s‖)^(n*n)/(n.factorial:ℝ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let f := fun a : Fin m → ℝ => bulkDensity σ (fun i => angleRoot (energy s) (constrainedAngles σ a i))
    (fun i => (constrainedAngles σ a i:ℂ))
  have hb (a : Fin m → ℝ) (_ : a∈angularCube m) : ‖f a‖≤3*(8*‖s‖)^((m+1)*(m+1)) :=
    small_bulk_density hn σ hs ht (constrainedAngles σ a)
  have hI := norm_setIntegral_le_of_norm_le_const (μ:=volume) (cube_compact m).measure_lt_top hb
  rw [angle_cube_real_volume] at hI
  change ‖haarFactor (m+1)*(∫ a in angularCube m,f a)‖≤_
  have hH : ‖haarFactor (m+1)‖=(((m+1).factorial:ℝ)*(2*Real.pi)^m)⁻¹ := by
    simp [haarFactor,norm_pow,Complex.norm_real,abs_of_nonneg Real.pi_nonneg]
  rw [norm_mul,hH]
  apply (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq
  have hfac : ((m+1).factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp [hfac,Real.pi_ne_zero]

end
end LinIsing.ISO
