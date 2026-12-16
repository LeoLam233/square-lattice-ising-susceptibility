import IsingCommon.UISDCLocalA4SharpJets

/-! Original-route support for the local collision period. The declaration-level source ranges and roles are recorded in a4-reuse-declarations.tsv. -/

namespace BoundaryJets.Appendix
noncomputable section
open Complex
open IsingBulk.AnisoF002.NegativeHT.Angular
set_option backward.isDefEq.respectTransparency false

def collisionOrder (dim : ℕ) : ℕ := ⌊radialShape dim⌋₊

def collisionNu (dim : ℕ) : ℝ := (collisionOrder dim : ℝ)+1-radialShape dim

def collisionSingularity (dim : ℕ) (w : ℂ) : ℂ :=
  if collisionNu dim=1 then
    (-1 : ℂ)^(collisionOrder dim)*w^(collisionOrder dim-1)*Complex.log w
  else ((Real.pi : ℂ)/(Real.sin (Real.pi*radialShape dim) : ℝ))*
    w^((radialShape dim : ℂ)-1)

theorem collisionOrder_half {dim k : ℕ} (hshape : radialShape dim=(k : ℝ)+1/2) :
    collisionOrder dim=k := by
  apply (Nat.floor_eq_iff (radialShape_pos dim).le).2
  rw [hshape]
  constructor <;> linarith

theorem collisionNu_half {dim k : ℕ} (hshape : radialShape dim=(k : ℝ)+1/2) :
    collisionNu dim=1/2 := by
  rw [collisionNu,collisionOrder_half hshape,hshape]
  ring

theorem collisionOrder_integer {dim j : ℕ} (hshape : radialShape dim=(j : ℝ)+1) :
    collisionOrder dim=j+1 := by
  unfold collisionOrder
  rw [hshape,← Nat.cast_add_one,Nat.floor_natCast]

theorem collisionNu_integer {dim j : ℕ} (hshape : radialShape dim=(j : ℝ)+1) :
    collisionNu dim=1 := by
  rw [collisionNu,collisionOrder_integer hshape,hshape]
  push_cast
  ring

theorem collisionSingularity_half {dim k : ℕ} (hshape : radialShape dim=(k : ℝ)+1/2) :
    collisionSingularity dim=halfCollisionSingularity k := by
  funext w
  simp only [collisionSingularity,collisionNu_half hshape,
    show (1/2 : ℝ)≠1 by norm_num,ite_false,hshape,halfCollisionSingularity]
  congr 2
  push_cast
  ring

theorem collisionSingularity_integer {dim j : ℕ} (hshape : radialShape dim=(j : ℝ)+1) :
    collisionSingularity dim=integerCollisionSingularity j := by
  funext w
  simp only [collisionSingularity,collisionNu_integer hshape,ite_true,
    collisionOrder_integer hshape,Nat.add_sub_cancel,integerCollisionSingularity]

theorem collision_shape_cases {dim : ℕ} (hdim : 0<dim) :
    (∃ k : ℕ,0<k ∧ radialShape dim=(k : ℝ)+1/2) ∨
      (∃ j : ℕ,radialShape dim=(j : ℝ)+1) := by
  obtain ⟨j,hj|hj⟩ := Nat.even_or_odd' (radialPower dim)
  · have hjpos : 0<j := by have := collision_radialPower_pos hdim;omega
    refine Or.inl ⟨j,hjpos,?_⟩
    unfold radialShape
    rw [hj]
    push_cast
    ring
  · refine Or.inr ⟨j,?_⟩
    unfold radialShape
    rw [hj]
    push_cast
    ring

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex Filter Set Metric MeasureTheory Asymptotics
open IsingBulk.AnisoF002.NegativeHT IsingBulk.AnisoF002.NegativeHT.Angular
open CommonHalfPlaneBeta
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

structure CollisionLocalPeriodResult (dim : ℕ)
    (A D : ℂ × zeroSumDisplacements (dim+1) → ℂ)
    (chi : constrainedPlane dim → ℂ) (d h tau : ℂ) where
  decomposition : CollisionPeriodDecomposition dim A D chi d h tau (collisionSingularity dim)
  top_sharp :
    (fun e : ℝ => iteratedDeriv (collisionOrder dim) (collisionCutoffIntegral dim A D chi)
      (tau*(e : ℂ))-collisionLeadingGamma dim (collisionOrder dim) (collisionNu dim)
        (A (0,0)) d h tau/(e^(collisionNu dim) : ℝ))
      =O[𝓝[>] 0] (fun e => if collisionNu dim=1 then 1+|Real.log e| else (1 : ℝ))
  lower_bound : ∀ j : ℕ,j<collisionOrder dim →
    (fun e : ℝ => iteratedDeriv j (collisionCutoffIntegral dim A D chi) (tau*(e : ℂ)))
      =O[𝓝[>] 0] (fun e => if collisionNu dim=1 ∧ j+1=collisionOrder dim
        then 1+|Real.log e| else (1 : ℝ))

/-- Original Lemma `lem:local-period`, with n=dim+1≥2, literal
independent-coordinate measure, exact analytic P+B decomposition,
compatible quotient branch, exact Gamma constant, sharp top remainder,
and every lower derivative bound. No local-period conclusion is an input. -/
theorem local_period {dim : ℕ} (hdim : 0<dim)
    {A D : ℂ × zeroSumDisplacements (dim+1) → ℂ} {d h tau : ℂ}
    (hA : AnalyticAt ℂ A (0,0)) (hD : AnalyticAt ℂ D (0,0)) (hd : d≠0) (hh : h≠0)
    (herr : (fun p => D p-d*p.1-h*planeCollisionQuadratic dim p.2)=O[𝓝 0] collisionRemainderWeight)
    (hplane : InCommonOpenHalfPlane (d*tau) h) :
    ∃ R : ℝ,0<R ∧ ∀ chi : constrainedPlane dim → ℂ,Measurable chi →
      (∃ M : ℝ,∀ v,‖chi v‖≤M) → (∀ᶠ v in 𝓝 (0 : constrainedPlane dim),chi v=1) →
      (∀ v∉closedBall (0 : constrainedPlane dim) R,chi v=0) →
      Nonempty (CollisionLocalPeriodResult dim A D chi d h tau) := by
  rcases collision_shape_cases hdim with ⟨k,hk,hshape⟩|⟨j,hshape⟩
  · obtain ⟨R,hR,hperiod⟩ := local_collision_half_decomposition hdim hA hD hd hh herr hplane k hk hshape
    refine ⟨R,hR,?_⟩
    intro chi hchi hbound hone hsupp
    obtain ⟨p⟩ := hperiod chi hchi hbound hone hsupp
    have hs := p.half_sharp hd hh hshape
    have horder := collisionOrder_half hshape
    have hnu := collisionNu_half hshape
    have hn : (1/2 : ℝ)≠1 := by norm_num
    refine ⟨{ decomposition := ?_,top_sharp := ?_,lower_bound := ?_ }⟩
    · simpa only [collisionSingularity_half hshape] using p
    · simpa only [horder,hnu,hn,ite_false,Real.sqrt_eq_rpow] using hs.2.1
    · intro i hi
      have hit : i<k := by simpa only [horder] using hi
      have hb := (hs.2.2 i hit).isBigO_one ℝ
      simpa only [hnu,hn,false_and,ite_false] using hb
  · obtain ⟨R,hR,hperiod⟩ := local_collision_integer_decomposition hdim hA hD hd hh herr hplane j hshape
    refine ⟨R,hR,?_⟩
    intro chi hchi hbound hone hsupp
    obtain ⟨p⟩ := hperiod chi hchi hbound hone hsupp
    have hs := p.integer_sharp hd hh hshape
    have horder := collisionOrder_integer hshape
    have hnu := collisionNu_integer hshape
    refine ⟨{ decomposition := ?_,top_sharp := ?_,lower_bound := ?_ }⟩
    · simpa only [collisionSingularity_integer hshape] using p
    · simpa only [horder,hnu,ite_true,Real.rpow_one] using hs.1
    · intro i hi
      have hit : i<j+1 := by simpa only [horder] using hi
      by_cases hij : i=j
      · subst i
        simpa only [horder,hnu,and_self,ite_true] using hs.2.2
      · have hijlt : i<j := by omega
        have hneq : i+1≠j+1 := by omega
        have hb := (hs.2.1 i hijlt).isBigO_one ℝ
        simpa only [horder,hnu,true_and,hneq,ite_false] using hb

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open MeasureTheory Set
open IsingBulk.AnisoF002.NegativeHT.Angular
open CommonHalfPlaneBeta
open scoped BigOperators

/-- A concrete pair of logarithms realizing the original argument
difference condition and exactly the branch in the period formula. -/
theorem betaBranchPower_compatible_logs (α : ℝ) (p : ℕ) {A B : ℂ}
    (hplane : InCommonOpenHalfPlane A B) :
    ∃ LA LB : ℂ, Complex.exp LA = A ∧ Complex.exp LB = B ∧
      -Real.pi < (LA - LB).im ∧ (LA - LB).im < Real.pi ∧
      betaBranchPower α p A B =
        Complex.exp (-(α : ℂ) * LB + ((α : ℂ) - p) * LA) := by
  exact LinIsing.UISDC.Periods.betaBranchPower_compatible_logs α p hplane

end
end BoundaryJets.Appendix


namespace BoundaryJets.Appendix
noncomputable section
open Complex
open IsingBulk.AnisoF002.NegativeHT.Angular
open CommonHalfPlaneBeta
set_option backward.isDefEq.respectTransparency false

theorem collision_leading_compatible_logs (dim : ℕ) (A0 : ℂ) {d h tau : ℂ}
    (hd : d≠0) (hplane : InCommonOpenHalfPlane (d*tau) h) :
    ∃ Lt Lh : ℂ,Complex.exp Lt=d*tau ∧ Complex.exp Lh=h ∧
      (Lt-Lh).im=(tau/(h/d)).arg ∧
      -Real.pi<(Lt-Lh).im ∧ (Lt-Lh).im<Real.pi ∧
      collisionLeadingGamma dim (collisionOrder dim) (collisionNu dim) A0 d h tau=
        (-1 : ℂ)^(collisionOrder dim)*A0*d^(collisionOrder dim)*
          (constrainedGaussianIntegral dim : ℂ)*(Real.Gamma (collisionNu dim) : ℂ)*
          Complex.exp (-(radialShape dim : ℂ)*Lh-(collisionNu dim : ℂ)*Lt) := by
  obtain ⟨Lt,Lh,hLt,hLh,hneg,hpos,hbeta⟩ :=
    betaBranchPower_compatible_logs (radialShape dim) (collisionOrder dim+1) hplane
  have he : Complex.exp (Lt-Lh)=(d*tau)/h := by rw [Complex.exp_sub,hLt,hLh]
  have hlog : Complex.log ((d*tau)/h)=Lt-Lh := by
    rw [← he]
    exact Complex.log_exp hneg hpos.le
  have harg : (Lt-Lh).im=(tau/(h/d)).arg := by
    rw [← hlog,Complex.log_im]
    congr 1
    field_simp
  refine ⟨Lt,Lh,hLt,hLh,harg,hneg,hpos,?_⟩
  unfold collisionLeadingGamma
  rw [hbeta]
  congr 2
  have hexponent : (radialShape dim : ℂ)-((collisionOrder dim+1 : ℕ) : ℂ)=
      -(collisionNu dim : ℂ) := by
    unfold collisionNu
    push_cast
    ring
  rw [hexponent]
  ring

end
end BoundaryJets.Appendix

