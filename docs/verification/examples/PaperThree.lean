import IsingCommon.ISOConstrainedPeriod

/-! Supplement to the independent examples: the signed three-particle
geometry of the long manuscript, lines 1891–1896. The quantities here
are the actual grid, phase, contour profile and dependent angular lift. -/

namespace LinIsing.ISO.ExampleThree
noncomputable section
open Complex Set
open scoped Real

theorem grid (q : ℝ) : onGrid .minus 3 q ↔ Real.cos (3*q)= -1 := by
  rw [onGrid_exp_iff, ←mul_assoc, ←ofReal_natCast, ←ofReal_mul]
  norm_num only [Nat.cast_ofNat]
  constructor
  · intro h
    simpa only [exp_ofReal_mul_I_re,signValue,neg_re,one_re] using congrArg Complex.re h
  · intro h
    have hs : Real.sin (3*q)=0 := by
      apply sq_eq_zero_iff.mp
      have he := Real.sin_sq_add_cos_sq (3*q)
      rw [h] at he
      linarith
    apply Complex.ext
    · rw [exp_ofReal_mul_I_re,h];simp [signValue]
    · rw [exp_ofReal_mul_I_im,hs];simp [signValue]

theorem grid_cosines (q : ℝ) : onGrid .minus 3 q ↔ Real.cos q= -1 ∨ Real.cos q=1/2 := by
  rw [grid,Real.cos_three_mul]
  constructor
  · intro h
    have e : (Real.cos q+1)*(2*Real.cos q-1)^2=0 := by linarith
    rcases mul_eq_zero.mp e with he|he
    · left; linarith
    · right;linarith [sq_eq_zero_iff.mp he]
  · rintro (h|h) <;> rw [h] <;> norm_num

theorem branch_values :
    {x : ℝ | ∃ q : ℝ, onGrid .minus 3 q ∧ x=1+Real.cos q} = {0,3/2} := by
  ext x
  simp only [mem_ofPred_eq,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨q,hq,rfl⟩
    rcases (grid_cosines q).mp hq with h|h <;> rw [h] <;> norm_num
  · rintro (rfl|rfl)
    · exact ⟨π,(grid_cosines _).mpr (Or.inl Real.cos_pi),by rw [Real.cos_pi];norm_num⟩
    · exact ⟨π/3,(grid_cosines _).mpr (Or.inr Real.cos_pi_div_three),
        by rw [Real.cos_pi_div_three];norm_num⟩

theorem endpoint : endpointAngle 1=π/2 := by
  rw [endpointAngle,sub_self,Real.arccos_zero]

theorem centers (q : ℝ) :
    isCollision .minus 1 3 q ↔ (q=π/3 ∨ q= -(π/3)) ∧ boundaryPhase 1 q=π/3 := by
  have hp := Real.pi_pos
  have phase (r : ℝ) (hr : Real.cos r=1/2) : boundaryPhase 1 r=π/3 := by
    rw [boundaryPhase,hr,show (1:ℝ)-1/2=Real.cos (π/3) by rw [Real.cos_pi_div_three];ring,
      Real.arccos_cos (by linarith) (by linarith)]
  constructor
  · intro h
    have hq := h.1
    rw [endpoint] at hq
    rcases (grid_cosines q).mp h.2.1 with he|he
    · have hpos := Real.cos_pos_of_mem_Ioo (x:=q) (abs_lt.mp hq)
      linarith
    refine ⟨?_,phase q he⟩
    have ha : |q|=π/3 := by
      rw [←Real.arccos_cos (abs_nonneg q) (by linarith),Real.cos_abs,he,
        ←Real.cos_pi_div_three,Real.arccos_cos (by linarith) (by linarith)]
    rcases le_or_gt 0 q with h|h
    · left;rwa [abs_of_nonneg h] at ha
    · right;rw [abs_of_neg h] at ha;linarith
  · rintro ⟨h,hg⟩
    rw [isCollision,endpoint,hg,grid_cosines,grid_cosines]
    rcases h with rfl|rfl <;> simp [abs_of_pos (by linarith : 0<π/3),
      Real.cos_pi_div_three,Real.cos_neg,show π/3<π/2 by linarith]

theorem phase_at_centers (q : ℝ) (hq : q=π/3 ∨ q= -(π/3)) :
    boundaryPhase 1 q=π/3 := by
  have h : Real.cos q=1/2 := by rcases hq with rfl|rfl <;> simp [Real.cos_pi_div_three]
  rw [boundaryPhase,h,show (1:ℝ)-1/2=Real.cos (π/3) by rw [Real.cos_pi_div_three];ring,
    Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

theorem centers_exact : {q : ℝ | isCollision .minus 1 3 q}={π/3,-(π/3)} := by
  ext q
  simp only [mem_ofPred_eq,centers,mem_insert_iff,mem_singleton_iff]
  exact ⟨And.left,fun h => ⟨h,phase_at_centers q h⟩⟩

/-- The interval convention is (−π,π], so the diagonal itself is represented by π. -/
theorem seam (r₁ r₂ : ℝ) (h₁ : -2*π ≤ r₁+r₂) (h₂ : r₁+r₂ < 2*π) :
    principalAngle (π-r₁-r₂)=(if r₁+r₂<0 then -π-r₁-r₂ else π-r₁-r₂) := by
  have hi (r : ℝ) (hr : -π<r) (hr' : r≤π) : principalAngle r=r :=
    (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hr, by linarith⟩
  split_ifs with h
  · have he := toIocMod_periodic Real.two_pi_pos (-π) (-π-r₁-r₂)
    change principalAngle (-π-r₁-r₂+2*π)=principalAngle (-π-r₁-r₂) at he
    rw [show -π-r₁-r₂+2*π=π-r₁-r₂ by ring,hi (-π-r₁-r₂) (by linarith) (by linarith)] at he
    exact he
  · exact hi _ (by linarith) (by linarith)

theorem seam_values :
    contourProfile 1 (-π)=0 ∧ contourProfile 1 π=0 ∧
    Continuous (periodicContourProfile 1) :=
  ⟨(contourProfile_circle_endpoints (by norm_num : 0<(1:ℝ)) (by norm_num)).1,
   (contourProfile_circle_endpoints (by norm_num : 0<(1:ℝ)) (by norm_num)).2,
   periodic_profile_continuous (by norm_num) (by norm_num)⟩

end
end LinIsing.ISO.ExampleThree
