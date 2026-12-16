import IsingCommon.ExactFiveGrid

/-! The order-five collision list, without quotienting the reflections. -/
namespace LinIsing.ISO.Sharp.Five
noncomputable section
open Complex Filter Set MeasureTheory Metric Asymptotics
open BoundaryJets.Appendix BoundaryJets.RadialContinuation
open IsingBulk.AnisoF002.NegativeHT.Angular
open LinIsing.UISDC.Radial.Chart
open scoped BigOperators Topology Real
variable {n m : ℕ} {x q : ℝ} {σ : Sign}
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false


theorem angle_bounds : 0<a ∧ a<b ∧ b<π := by
  unfold a b
  constructor
  · linarith [Real.pi_pos]
  constructor <;> linarith [Real.pi_pos]

theorem angle_sum : Real.cos a+Real.cos b=1/2 := by rw [cos_a,cos_b];ring

theorem angle_product : Real.cos a*Real.cos b= -1/4 := by
  rw [cos_a,cos_b]
  nlinarith [Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)]

theorem b_inside : b<endpointAngle (1/2) := by
  obtain ⟨ha,hab,hb⟩ := angle_bounds
  have h : 1/2-1<Real.cos b := by
    rw [cos_b]
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)]
  have e := Real.arccos_lt_arccos (by norm_num : (-1:ℝ)≤1/2-1) h (Real.cos_le_one _)
  rwa [Real.arccos_cos (ha.trans hab).le hb.le] at e

theorem grids : onGrid .minus 5 a ∧ onGrid .minus 5 b := by
  rw [grid_cos,grid_cos]
  norm_num only [Nat.cast_ofNat]
  rw [show 5*a=π by unfold a;ring,show 5*b=3*π by unfold b;ring,
    Real.cos_three_mul,Real.cos_pi]
  norm_num

theorem swapped : boundaryPhase (1/2) a=b ∧ boundaryPhase (1/2) b=a := by
  obtain ⟨ha,hab,hb⟩ := angle_bounds
  unfold boundaryPhase
  rw [show 1/2-Real.cos a=Real.cos b by linarith [angle_sum],
    show 1/2-Real.cos b=Real.cos a by linarith [angle_sum],
    Real.arccos_cos (ha.trans hab).le hb.le,Real.arccos_cos ha.le (hab.trans hb).le]
  exact ⟨rfl,rfl⟩

theorem direct : isCollision .minus (1/2) 5 a ∧ isCollision .minus (1/2) 5 b := by
  obtain ⟨ha,hab,_⟩ := angle_bounds
  exact ⟨⟨by rw [abs_of_pos ha];exact hab.trans b_inside,grids.1,by rw [swapped.1];exact grids.2⟩,
    ⟨by rw [abs_of_pos (ha.trans hab)];exact b_inside,grids.2,by rw [swapped.2];exact grids.1⟩⟩

theorem reflected (h : isCollision .minus (1/2) 5 q) : isCollision .minus (1/2) 5 (-q) := by
  unfold isCollision boundaryPhase
  rw [abs_neg,Real.cos_neg,grid_cos,mul_neg,Real.cos_neg,←grid_cos]
  exact h

theorem to_angle (hq : |q|<endpointAngle (1/2)) {r : ℝ}
    (hr : 0<r) (hr' : r<π) (e : Real.cos q=Real.cos r) : q=r ∨ q= -r := by
  have hq' : |q|≤π := hq.le.trans (Real.arccos_le_pi _)
  have ha : |q|=r := by
    rw [←Real.arccos_cos (abs_nonneg q) hq',Real.cos_abs,e,Real.arccos_cos hr.le hr'.le]
  rcases le_or_gt 0 q with h|h
  · left; rwa [abs_of_nonneg h] at ha
  · right;rw [abs_of_neg h] at ha;linarith

theorem centers_iff : isCollision .minus (1/2) 5 q ↔ q=a ∨ q= -a ∨ q=b ∨ q= -b := by
  obtain ⟨ha,hab,hb⟩ := angle_bounds
  constructor
  · intro h
    rcases cos5 h.2.1 with he|he|he
    · obtain ⟨_,_,hy⟩ := interior_phase (by norm_num : 0<(1/2:ℝ)) (by norm_num) h.1
      linarith [Real.cos_le_one (boundaryPhase (1/2) q)]
    · exact (to_angle h.1 ha (hab.trans hb) he).imp_right Or.inl
    · exact Or.inr (Or.inr (to_angle h.1 (ha.trans hab) hb he))
  · rintro (rfl|rfl|rfl|rfl)
    · exact direct.1
    · exact reflected direct.1
    · exact direct.2
    · exact reflected direct.2

theorem centers : collisionCenters .minus (1/2) 4={a,-a,b,-b} := by
  ext q
  simp only [collisionCenters_mem,show 4+1=5 by rfl,centers_iff,Finset.mem_insert,Finset.mem_singleton]

theorem base_all (h : isCollision .minus (1/2) 5 q) : base (1/2) q=5/8 := by
  have hn (r : ℝ) : base (1/2) (-r)=base (1/2) r := by simp only [base,boundaryPhase,Real.cos_neg]
  have ha : base (1/2) a=5/8 := by rw [base,swapped.1,angle_product];norm_num
  have hb : base (1/2) b=5/8 := by rw [base,swapped.2,mul_comm (Real.cos b),angle_product];norm_num
  rcases centers_iff.mp h with rfl|rfl|rfl|rfl
  · exact ha
  · exact (hn _).trans ha
  · exact hb
  · exact (hn _).trans hb

theorem first : leastResonantOrder .high .minus (1/2) 5 := by
  refine ⟨⟨⟨by decide,rfl⟩,a,direct.1⟩,?_⟩
  intro n hn
  obtain ⟨⟨hn,ho⟩,q,hq⟩ := hn
  change n%2=1 at ho
  by_contra! h
  have e : n=1 ∨ n=3 := by omega
  rcases e with rfl|rfl
  · exact collision_order_one_impossible (by norm_num : 0<(1/2:ℝ)) (by norm_num) hq
  · exact no_three q hq

end
end LinIsing.ISO.Sharp.Five

