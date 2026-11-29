import IsingCommon.UISDCManuscriptCollarJets

/-! The angular-power derivative and its adjacent order use the same
particle weight, before an auxiliary parameter is chosen. At the endpoint
this uniformity supplies a common two-point estimate for the whole family.
The first frequency also carries the physical zero mode. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Complex Filter Metric BoundaryJets.Tails
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

def foldedTerm {d : ℕ} (F : Collar.Family d) (n N l j : ℕ)
    (η : Fin d→ℂ) (z : ℂ) : ℂ :=
  if Collar.keep (Collar.physicalParity n) n N then
    (if l=0 then fullPowerJet F (N-1) 0 [] j (z,η) else 0) +
      2*fullPowerJet F (N-1) (l+1) [] j (z,η)
  else 0

theorem fold_positive_modes {f : ℕ→ℂ} (hf : Summable (fun l : ℕ=>f (l+1))) :
    (∑' t : ℤ,f t.natAbs)=∑' l : ℕ,((if l=0 then f 0 else 0)+2*f (l+1)) := by
  have hpos : Summable f := (summable_nat_add_iff 1).mp hf
  have h : Summable (fun t : ℤ=>f t.natAbs) := Summable.of_nat_of_neg_add_one
    (by simpa using hpos)
    (by simpa only [Int.natAbs_neg,←Nat.cast_succ,Int.natAbs_natCast] using hf)
  have hs : HasSum (fun l : ℕ=>if l=0 then f 0 else 0) (f 0) := hasSum_ite_eq 0 (f 0)
  rw [(bilateral_sum_fold h.hasSum).2,(hs.summable.tsum_add (hf.mul_left 2)),hs.tsum_eq,tsum_mul_left]

theorem folded_term_deriv {d : ℕ} (F : Collar.Family d) (n N l j : ℕ) (η : Fin d→ℂ)
    {z : ℂ} (h : ∀ L : ℕ,AnalyticAt ℂ (fun u=>familyPower F (N-1) L (u,η)) z) :
    HasDerivAt (foldedTerm F n N l j η) (foldedTerm F n N l (j+1) η z) z := by
  have each (L : ℕ) : HasDerivAt (fun u=>fullPowerJet F (N-1) L [] j (u,η))
      (fullPowerJet F (N-1) L [] (j+1) (z,η)) z := by
    have hd : DifferentiableAt ℂ (iteratedDeriv j (fun u=>familyPower F (N-1) L (u,η))) z := by
      simpa only [iteratedDeriv_eq_iterate] using ((h L).iterated_deriv j).differentiableAt
    simpa only [fullPowerJet,Collar.mixedDerivative,Collar.parameterDerivative,iteratedDeriv_succ] using hd.hasDerivAt
  change HasDerivAt (fun x=>foldedTerm F n N l j η x) _ z
  by_cases use : Collar.keep (Collar.physicalParity n) n N=true
  · by_cases first : l=0
    · simpa only [foldedTerm,ite_eq_left use,ite_eq_left first] using (each 0).fun_add ((each (l+1)).const_mul 2)
    · simpa only [foldedTerm,ite_eq_left use,ite_eq_right first,zero_add] using (each (l+1)).const_mul 2
  · simp only [foldedTerm,ite_eq_right use]
    exact hasDerivAt_const z (0:ℂ)

theorem folded_jet_majorant {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    {K : Set (Fin d→ℂ)} (hK : IsCompact K) (hKP : K⊆Collar.parameterSet F) :
    ∃ y>0,∀ m : ℕ,1≤m → ∀ j : ℕ,
      let n:=m+1
      let a:=transferExponent m n-(j:ℝ)
      ∃ W : ℕ→ℝ,Summable W ∧ (∀ N,0≤W N) ∧
      ∀ η∈K,∀ z∈Collar.strip F.a F.b y,
        (∀ N l : ℕ, HasDerivAt (foldedTerm F n N l j η) (foldedTerm F n N l (j+1) η z) z) ∧
        (∀ N l : ℕ, ‖foldedTerm F n N l j η z‖≤W N*((l+1:ℕ):ℝ)^(-a)) ∧
        (∀ N l : ℕ, ‖foldedTerm F n N l (j+1) η z‖≤W N*((l+1:ℕ):ℝ)^(1-a)) ∧
        (1<a → retainedTrace F n [] j (z,η)=∑' N,∑' l,foldedTerm F n N l j η z) := by
  obtain ⟨U,hU,_,y,hy,c,hc,κ,hκ,ρ,hρ,H⟩:=collar_mixed_physical_powers F hF hK hKP
  refine ⟨y,hy,?_⟩
  intro m hm j
  let n:=m+1
  let α:=transferExponent m n
  have single (k : ℕ) : ∃ V : ℕ→ℝ,Summable V ∧ (∀ N,0≤V N) ∧
      ∀ η∈K,∀ z∈Collar.strip F.a F.b y,∀ N≥n,
        (∀ L,AnalyticAt ℂ (fun u=>familyPower F (N-1) L (u,η)) z) ∧
        ‖fullPowerJet F (N-1) 0 [] k (z,η)‖≤V N ∧
        ∀ l : ℕ,‖fullPowerJet F (N-1) (l+1) [] k (z,η)‖≤V N*((l+1:ℕ):ℝ)^((k:ℝ)-α) := by
    obtain ⟨D,hD,hol,ball,bd⟩:=H m hm k
    let c₀:=cauchyCost (mixedDirections k ([] : List (Fin d))).length ρ
    let c₁:=cauchyCost 0 ρ
    let V:=fun N=> (c₀+c₁)*powerWeight D κ N
    have hc₀ : 0<c₀:=cauchyCost_pos _ hρ
    have hc₁ : 0<c₁:=cauchyCost_pos _ hρ
    have pos (N) : 0≤powerWeight D κ N := by unfold powerWeight;positivity
    refine ⟨V,(summable_power_weight hD.le hκ.le).mul_left _,fun N=>mul_nonneg (add_nonneg hc₀.le hc₁.le) (pos N),?_⟩
    intro η hη z hz N hn
    let r:=N-n
    have hd : m+r=N-1 := by dsimp [r,n] at *;omega
    have hN : m+r+1=N := by dsimp [r,n] at *;omega
    have hp : (z,η)∈U := ball (z,η) ⟨hz,hη⟩ (mem_closedBall_self hρ.le)
    refine ⟨?_,?_,?_⟩
    · intro L
      rw [←hd]
      let u : ℂ→ParameterPoint d:=fun w=>(w,η)
      have hu : Differentiable ℂ u:=differentiable_id.prodMk (differentiable_const η)
      have hv : IsOpen (u ⁻¹' U):=hU.preimage hu.continuous
      have hres : DifferentiableOn ℂ (fun w=>familyPower F (m+r) L (w,η)) (u ⁻¹' U):=
        (hol r L).comp hu.differentiableOn (fun _ h=>h)
      exact hres.analyticOnNhd hv z hp
    · rw [←hd]
      have b:=(bd [] r).1 (z,η) ⟨hz,hη⟩
      rw [hN] at b
      exact b.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc₁.le) (pos N))
    · intro l
      rw [←hd]
      have b:=(bd [] r).2 (l+1) (by omega) (z,η) ⟨hz,hη⟩
      have hr:=rate_upper hc.le (m:=m) (r:=r) (j:=k) (L:=l+1) (by omega)
        (baseAngle F.negativeEndpoint) z hz.2.1
      rw [hN] at b
      exact b.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc₀.le) (pos N))
        hr (by unfold powerRate;positivity) (mul_nonneg (add_nonneg hc₀.le hc₁.le) (pos N)))
  obtain ⟨V,hV,hV₀,hj⟩:=single j
  obtain ⟨V',hV',hV'₀,hs⟩:=single (j+1)
  let W:=fun N=>3*(V N+V' N)
  have hW (N) : 0≤W N := mul_nonneg (by norm_num) (add_nonneg (hV₀ N) (hV'₀ N))
  refine ⟨W,(hV.add hV').mul_left 3,hW,?_⟩
  intro η hη z hz
  have low {N : ℕ} (h : Collar.keep (Collar.physicalParity n) n N=true) : n≤N := by
    by_contra! hp
    simp [Collar.keep,Nat.not_le_of_gt hp] at h
  have bound {k : ℕ} {V₁ : ℕ→ℝ} (hV₁ : ∀ N,3*V₁ N≤W N)
      (hh : ∀ N≥n,‖fullPowerJet F (N-1) 0 [] k (z,η)‖≤V₁ N ∧
        ∀ l : ℕ,‖fullPowerJet F (N-1) (l+1) [] k (z,η)‖≤V₁ N*((l+1:ℕ):ℝ)^((k:ℝ)-α))
      (N l : ℕ) : ‖foldedTerm F n N l k η z‖≤W N*((l+1:ℕ):ℝ)^((k:ℝ)-α) := by
    by_cases h : Collar.keep (Collar.physicalParity n) n N=true
    · obtain ⟨h₀,H⟩:=hh N (low h)
      have h₁:=(norm_add_le (if l=0 then fullPowerJet F (N-1) 0 [] k (z,η) else 0)
        (2*fullPowerJet F (N-1) (l+1) [] k (z,η)))
      have hpos : 0≤V₁ N := (norm_nonneg _).trans h₀
      simp only [foldedTerm,ite_eq_left h]
      apply h₁.trans
      rw [norm_mul,Complex.norm_ofNat]
      by_cases hfirst : l=0
      · subst l
        have hz₁:=H 0
        simp only [Nat.zero_add,Nat.cast_one,Real.one_rpow,mul_one] at hz₁
        simp only [ite_true,Nat.zero_add,Nat.cast_one,Real.one_rpow,mul_one]
        linarith only [hz₁,h₀,hV₁ N]
      · have P : 0≤((l+1:ℕ):ℝ)^((k:ℝ)-α) := Real.rpow_nonneg (by positivity) _
        simp only [ite_eq_right hfirst,norm_zero,zero_add]
        exact (mul_le_mul_of_nonneg_left (H l) (by norm_num : (0:ℝ)≤2)).trans
          ((by ring : 2*(V₁ N*((l+1:ℕ):ℝ)^((k:ℝ)-α))=(2*V₁ N)*_).le.trans
            (mul_le_mul_of_nonneg_right (by linarith only [hpos,hV₁ N]) P))
    · simp only [foldedTerm,ite_eq_right h,norm_zero]
      exact mul_nonneg (hW N) (Real.rpow_nonneg (by positivity) _)
  have eq0 : (j:ℝ)-α= -(α-(j:ℝ)) := by ring
  have eq1 : ((j+1:ℕ):ℝ)-α=1-(α-(j:ℝ)) := by push_cast;ring
  refine ⟨?_,?_,?_,?_⟩
  · intro N l
    change HasDerivAt (fun z=>foldedTerm F n N l j η z) (foldedTerm F n N l (j+1) η z) z
    by_cases h : Collar.keep (Collar.physicalParity n) n N=true
    · exact folded_term_deriv F n N l j η ((hj η hη z hz N (low h)).1)
    · simp only [foldedTerm,ite_eq_right h];exact hasDerivAt_const z (0:ℂ)
  · intro N l
    rw [←eq0]
    exact bound (fun i=>by dsimp only [W];linarith only [hV'₀ i])
      (fun i hi=>(hj η hη z hz i hi).2) N l
  · intro N l
    rw [←eq1]
    exact bound (fun i=>by dsimp only [W];linarith only [hV₀ i])
      (fun i hi=>(hs η hη z hz i hi).2) N l
  · intro ha
    change retainedTrace F n [] j (z,η)=∑' N,∑' l,foldedTerm F n N l j η z
    unfold retainedTrace
    apply tsum_congr
    intro N
    by_cases h : Collar.keep (Collar.physicalParity n) n N=true
    · have hn:=low h
      obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show N≠0 by dsimp [n] at hn;omega)
      simp only [foldedTerm,ite_eq_left h,particleTrace,Nat.succ_sub_one]
      apply fold_positive_modes (f:=fun l=>fullPowerJet F s l [] j (z,η))
      apply ((transfer_pseries_summable ha).mul_left (V (s+1))).of_norm_bounded
      intro l
      simpa only [Nat.add_sub_cancel_right,eq0,α,n] using (hj η hη z hz (s+1) hn).2.2 l
    · simp only [ite_eq_right h,foldedTerm,tsum_zero]

end
end LinIsing.UISDC.Noncollinear
