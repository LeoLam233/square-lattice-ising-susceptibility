import IsingCommon.UISDCEqualProofSigned
import IsingCommon.ISOSmallerOrders
import IsingCommon.ISOMesh
import IsingCommon.UISDCLocalCollarTargets

/-! UISDC 1580–1613, 1629–1655. The finite exceptional values use the same
momentum character in each of the two grid indices. The real-centred disk
below extends the true signed angular integral and all of its finite jets. -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def signedGridAngle (neg : Bool) (N : ℕ) (l : Fin N) : ℝ :=
  (2*Real.pi*(l.val:ℝ)+Angular.momentAngle neg)/N

def signedExceptions (neg : Bool) (N : ℕ) : Finset ℝ :=
  let f := fun i : Fin N => Real.cos (signedGridAngle neg N i)
  Finset.univ.image (fun i => 1+f i) ∪
    (Finset.univ : Finset (Fin N × Fin N)).image (fun p => f p.1+f p.2)

theorem signed_grid_parametrization {N : ℕ} (hN : 0<N) (neg : Bool) (q : ℝ) :
    ISO.onGrid (momentumCharacter neg) N q →
    ∃ l : Fin N, ∃ k : ℤ,q=signedGridAngle neg N l+(k:ℝ)*(2*Real.pi) := by
  intro hq
  obtain ⟨m,rfl⟩ : ∃ m,N=m+1 := ⟨N-1,by omega⟩
  obtain ⟨t,ht⟩ := ISO.constrained_grid_winding hq
  let n := (m+1:ℤ)
  let j := -t
  have hn : 0<n := by dsimp [n];omega
  let v := j%n
  have hv : 0≤v := Int.emod_nonneg j hn.ne'
  have hv' : v<n := Int.emod_lt_of_pos j hn
  let i : Fin (m+1) := ⟨v.toNat,by omega⟩
  have hcast : (i.val:ℤ)=v := Int.toNat_of_nonneg hv
  have hd : ((i.val:ℕ):ℤ)+(j/n)*n=j := by rw [hcast];exact Int.emod_add_ediv_mul j n
  have hd' : (i.val:ℝ)+((j/n:ℤ):ℝ)*((m+1:ℕ):ℝ)= -(t:ℝ) := by
    exact_mod_cast hd
  refine ⟨i,j/n,?_⟩
  have hnr : ((m+1:ℕ):ℝ)≠0 := by positivity
  rw [signedGridAngle,←momentumCharacter_angle]
  field_simp [hnr]
  linear_combination -ht-2*Real.pi*hd'

theorem signed_grid_angle_on {N : ℕ} (hN : 0<N) (neg : Bool) (i : Fin N) :
    ISO.onGrid (momentumCharacter neg) N (signedGridAngle neg N i) := by
  apply ISO.onGrid_of_integer_angle _ _ (i.val:ℤ)
  rw [signedGridAngle,momentumCharacter_angle]
  push_cast
  field_simp [(by exact_mod_cast hN.ne' : (N:ℝ)≠0)]

theorem signed_exceptions_eq {N : ℕ} (hN : 0<N) (neg : Bool) (x : ℝ) :
    x∈signedExceptions neg N ↔
      (∃ q,ISO.onGrid (momentumCharacter neg) N q ∧ x=1+Real.cos q) ∨
      ∃ q t,ISO.onGrid (momentumCharacter neg) N q ∧ ISO.onGrid (momentumCharacter neg) N t ∧
        x=Real.cos q+Real.cos t := by
  classical
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact Or.inl ⟨_,signed_grid_angle_on hN neg i,rfl⟩
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
      exact Or.inr ⟨_,_,signed_grid_angle_on hN neg p.1,signed_grid_angle_on hN neg p.2,rfl⟩
  · rintro (⟨q,hq,rfl⟩|⟨q,t,hq,ht,rfl⟩)
    · obtain ⟨i,k,h⟩:=signed_grid_parametrization hN neg q hq
      rw [h,Real.cos_add_int_mul_two_pi]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    · obtain ⟨i,k,hi⟩:=signed_grid_parametrization hN neg q hq
      obtain ⟨j,l,hj⟩:=signed_grid_parametrization hN neg t ht
      rw [hi,hj,Real.cos_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)

theorem signed_one_particle {z : ℂ} (hz : z∈ISO.slitEnergySet) (neg : Bool) :
    Angular.signedIsotropicCoefficient 1 neg z=(z-2*Angular.kernelSign neg)⁻¹ := by
  rw [signed_common_coefficient hz,ISO.one_particle_exact hz,momentumCharacter_value]

theorem signed_regular_coefficient {N : ℕ} (neg : Bool) {x : ℝ} (hx : 0<x) (hx' : x<2)
    (he : x∉signedExceptions neg N) :
    ∃ g : ℂ → ℂ,∃ R>0,AnalyticOnNhd ℂ g (ball (x:ℂ) R) ∧
      EqOn g (Angular.signedIsotropicCoefficient N neg) (ball (x:ℂ) R∩ISO.openUpper) := by
  by_cases hN : 0<N
  · have noend (q : ℝ) (hq : ISO.onGrid (momentumCharacter neg) N q) (hh : x=1+Real.cos q) : False :=
      he ((signed_exceptions_eq hN neg x).mpr (Or.inl ⟨q,hq,hh⟩))
    have nocoll (q : ℝ) (hc : ISO.isCollision (momentumCharacter neg) x N q) : False := by
      obtain ⟨_,_,hcos⟩:=ISO.interior_phase hx hx' hc.1
      exact he ((signed_exceptions_eq hN neg x).mpr (Or.inr ⟨q,_,hc.2.1,hc.2.2,by linarith⟩))
    obtain ⟨g,R,hR,hg,hEq⟩:=ISO.order_without_collision_extension hN (momentumCharacter neg) hx hx' noend nocoll
    obtain ⟨s,hs,hS⟩:=Metric.mem_nhds_iff.mp hg.eventually_analyticAt
    refine ⟨g,min R s,lt_min hR hs,fun _ h => hS (ball_subset_ball (min_le_right _ _) h),?_⟩
    intro z hz
    rw [signed_common_coefficient (Or.inl (show 0<z.im from hz.2).ne')]
    exact hEq ⟨ball_subset_ball (min_le_left _ _) hz.1,hz.2⟩
  · have hn : N=0 := by omega
    subst N
    exact ⟨0,1,zero_lt_one,fun _ _ => analyticAt_const,fun _ _ => rfl⟩

def finiteParityHead (neg : Bool) (m : ℕ) (z : ℂ) : ℂ :=
  ∑ N∈(Finset.range (m+1)).filter (fun N => N%2=m%2),Angular.signedIsotropicCoefficient N neg z

theorem finite_head_disk (neg : Bool) {m : ℕ} {x : ℝ} (hx : 0<x) (hx' : x<2)
    (he : ∀ N≤m,N%2=m%2 → x∉signedExceptions neg N) :
    ∃ g : ℂ → ℂ,∃ R>0,AnalyticOnNhd ℂ g (ball (x:ℂ) R) ∧
      ∀ j : ℕ, EqOn (iteratedDeriv j g) (iteratedDeriv j (finiteParityHead neg m)) (ball (x:ℂ) R∩ISO.openUpper) := by
  classical
  let S:=(Finset.range (m+1)).filter (fun N => N%2=m%2)
  have hloc (N : ℕ) : ∃ f : ℂ → ℂ,N∈S →
      AnalyticAt ℂ f (x:ℂ) ∧ f=ᶠ[𝓝[ISO.openUpper] (x:ℂ)] Angular.signedIsotropicCoefficient N neg := by
    by_cases h : N∈S
    · obtain ⟨hm,hp⟩:=Finset.mem_filter.mp h
      obtain ⟨f,R,hR,hA,hF⟩:=signed_regular_coefficient neg hx hx'
        (he N (by have := Finset.mem_range.mp hm;omega) hp)
      exact ⟨f,fun _ => ⟨hA _ (mem_ball_self hR),Filter.eventually_of_mem
        (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hR)) self_mem_nhdsWithin) (fun _ hh => hF hh)⟩⟩
    · exact ⟨0,fun hh => False.elim (h hh)⟩
  choose f hf using hloc
  let G:=fun z : ℂ => ∑ N∈S,f N z
  have hG : AnalyticAt ℂ G (x:ℂ) := Finset.analyticAt_fun_sum _ (fun N hN => (hf N hN).1)
  have heq : G=ᶠ[𝓝[ISO.openUpper] (x:ℂ)] finiteParityHead neg m := by
    filter_upwards [(Filter.eventually_all_finset S).mpr fun N hN => (hf N hN).2] with z hz
    exact Finset.sum_congr rfl hz
  obtain ⟨s,hs,hS⟩:=Metric.mem_nhds_iff.mp hG.eventually_analyticAt
  obtain ⟨R,hR,hE⟩:=Metric.mem_nhdsWithin_iff.mp heq
  let U := ball (x:ℂ) (min s R)∩ISO.openUpper
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  refine ⟨G,min s R,lt_min hs hR,fun _ h => hS (ball_subset_ball (min_le_left _ _) h),?_⟩
  intro j z hz
  have hGz : G=ᶠ[𝓝 z] finiteParityHead neg m := Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw =>
    hE ⟨ball_subset_ball (min_le_right _ _) hw.1,hw.2⟩
  exact hGz.iteratedDeriv_eq j

end
end LinIsing.UISDC.EqualRatio
