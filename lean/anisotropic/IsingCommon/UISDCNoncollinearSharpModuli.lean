import IsingCommon.UISDCNoncollinearModulus

/-! Uniform physical moduli from the frequency split at the inverse distance
between the two thermal points. The zero mode is folded into the first
positive frequency. Both adjacent jets are bounded using the same weight,
chosen independently of the auxiliary point. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Complex Filter Metric BoundaryJets.Tails
open scoped Topology BigOperators

theorem physical_shorter_moduli {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    {K : Set (Fin d→ℂ)} (hK : IsCompact K) (hKP : K⊆Collar.parameterSet F) :
    ∃ y>0,∀ m : ℕ,1≤m →
      let n:=m+1
      let j:=maxTailOrder n
      Collar.modulusOn (fun z η=>retainedTrace F n [] j (z,η)) (Collar.strip F.a F.b y) K (Collar.edgeModulus n) ∧
      ∀ i<j,Collar.modulusOn (fun z η=>retainedTrace F n [] i (z,η)) (Collar.strip F.a F.b y) K id := by
  obtain ⟨y,hy,H⟩:=folded_jet_majorant F hF hK hKP
  have hS : Convex ℝ (Collar.strip F.a F.b y):=Transfer.convex_closedRectangle F.a F.b y
  refine ⟨y,hy,?_⟩
  intro m hm
  let n:=m+1
  let j:=maxTailOrder n
  have hn : 2≤n := by dsimp only [n];omega
  change Collar.modulusOn _ _ K (Collar.edgeModulus n) ∧ _
  constructor
  · obtain ⟨W,hW,h₀,G⟩:=H m hm j
    by_cases he : Even n
    · have ha : transferExponent m n-(j:ℝ)=3/2 := by
        have hh:=even_max_exponent hn he
        rw [transferExponent_minimum]
        dsimp only [j];linarith
      change transferExponent m (m+1)-(j:ℝ)=3/2 at ha
      have hc : 0≤6*(∑' N,W N):=mul_nonneg (by norm_num) (tsum_nonneg h₀)
      refine ⟨6*(∑' N,W N)+1,by linarith,1,zero_lt_one,?_⟩
      intro η hη z hz z' hz' hne hdist
      let f:=fun N l=>foldedTerm F n N l j η
      have g (u : ℂ) (hu : u∈Collar.strip F.a F.b y):=G η hη u hu
      have hg : 1<transferExponent m n-j := by rw [ha];norm_num
      change ‖retainedTrace F (m+1) [] j (z,η)-retainedTrace F (m+1) [] j (z',η)‖ ≤ _
      rw [(g z hz).2.2.2 hg,(g z' hz').2.2.2 hg]
      have b:=transfer_double_sqrt_modulus (F:=f) hW h₀ hS
        (fun N l u hu=>((g u hu).1 N l).differentiableAt)
        (fun N l u hu=>by simpa only [ha] using (g u hu).2.1 N l)
        (fun N l u hu=>by
          change ‖deriv (foldedTerm F n N l j η) u‖≤_
          rw [((g u hu).1 N l).deriv]
          simpa only [ha] using (g u hu).2.2.1 N l)
        hz' hz (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (le_of_lt (dist_eq_norm z z' ▸ hdist))
      rw [Collar.edgeModulus,ite_eq_left he,dist_eq_norm]
      exact b.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _))
    · have ha : transferExponent m n-(j:ℝ)=2 := by
        have hh:=odd_max_exponent hn (Nat.not_even_iff_odd.mp he)
        rw [transferExponent_minimum]
        dsimp only [j];linarith
      change transferExponent m (m+1)-(j:ℝ)=2 at ha
      have hc : 0≤3*(∑' N,W N):=mul_nonneg (by norm_num) (tsum_nonneg h₀)
      refine ⟨3*(∑' N,W N)+1,by linarith,1,zero_lt_one,?_⟩
      intro η hη z hz z' hz' hne hdist
      let f:=fun N l=>foldedTerm F n N l j η
      have g (u : ℂ) (hu : u∈Collar.strip F.a F.b y):=G η hη u hu
      have hg : 1<transferExponent m n-j := by rw [ha];norm_num
      change ‖retainedTrace F (m+1) [] j (z,η)-retainedTrace F (m+1) [] j (z',η)‖ ≤ _
      rw [(g z hz).2.2.2 hg,(g z' hz').2.2.2 hg]
      have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hle : ‖z-z'‖≤1:=(le_of_lt (dist_eq_norm z z' ▸ hdist))
      have b:=transfer_double_log_modulus (F:=f) hW h₀ hS
        (fun N l u hu=>((g u hu).1 N l).differentiableAt)
        (fun N l u hu=>by simpa only [ha] using (g u hu).2.1 N l)
        (fun N l u hu=>by
          change ‖deriv (foldedTerm F n N l j η) u‖≤_
          rw [((g u hu).1 N l).deriv]
          simpa only [ha] using (g u hu).2.2.1 N l)
        hz' hz hpos hle
      have hlog : 0≤Real.log (Real.exp 1/‖z-z'‖) :=
        Real.log_nonneg ((one_le_div hpos).mpr (hle.trans (Real.one_le_exp zero_le_one)))
      rw [Collar.edgeModulus,ite_eq_right he,dist_eq_norm]
      rw [mul_assoc] at b
      exact b.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (mul_nonneg hpos.le hlog))
  · intro i hi
    let p:=transferExponent m n-(i:ℝ)
    have hp : 2<p := by
      have hbudget : 2*(i+1)<n^2-3 := (strict_budget_iff hn).mpr (by change i<j at hi;omega)
      have h:=transfer_exponent_lt_neg_one hn le_rfl hbudget
      rw [←transferExponent_minimum m] at h
      push_cast at h
      dsimp only [p];linarith
    obtain ⟨W,hW,h₀,G⟩:=H m hm i
    let C:=(∑' N,W N)*(∑' l : ℕ,((l+1:ℕ):ℝ)^(1-p))
    have hC : 0≤C:=mul_nonneg (tsum_nonneg h₀)
      (tsum_nonneg fun l=>Real.rpow_nonneg (by positivity) _)
    refine ⟨C+1,by linarith,1,zero_lt_one,?_⟩
    intro η hη z hz z' hz' _ _
    let f:=fun N l=>foldedTerm F n N l i η
    have g (u : ℂ) (hu : u∈Collar.strip F.a F.b y):=G η hη u hu
    have hg : 1<p:=by linarith
    change ‖retainedTrace F (m+1) [] i (z,η)-retainedTrace F (m+1) [] i (z',η)‖ ≤ _
    rw [(g z hz).2.2.2 hg,(g z' hz').2.2.2 hg]
    have b:=transfer_double_lipschitz (F:=f) hp hW h₀ hS
      (fun N l u hu=>((g u hu).1 N l).differentiableAt)
      (fun N l u hu=>(g u hu).2.1 N l)
      (fun N l u hu=>by
        change ‖deriv (foldedTerm F n N l i η) u‖≤_
        rw [((g u hu).1 N l).deriv]
        exact (g u hu).2.2.1 N l) hz' hz
    rw [dist_eq_norm]
    exact b.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

end
end LinIsing.UISDC.Noncollinear
