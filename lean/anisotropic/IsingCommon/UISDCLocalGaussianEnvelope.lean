import IsingCommon.UISDCLocalGaussianWeight
import IsingCommon.UISDCLocalInwardDamping

/-! Uniform Gaussian suppression of the actual, correctly normalized
negative-edge density, on a common complex temperature disk. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric PhysicalResidues Cluster IsingBulk.AnisoF002.Isotropic
open scoped Topology BigOperators

theorem sinh_half_nonzero_of_gap {g h : ℂ} (hd : 1-exp (-g)*exp (-h)≠0) : sinh ((g+h)/2)≠0 := by
  intro hz
  have he := ISO.sinh_half_sum g h
  rw [hz,zero_pow (by decide : 2≠0),mul_zero] at he
  exact (div_ne_zero (pow_ne_zero 2 hd) (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))) he.symm

theorem weight_analytic_from_branch {n : ℕ} (φ : ℝ) (B l : ℂ→ℂ) (q : Fin n→ℝ) (t : ℂ)
    (hB : AnalyticAt ℂ B t) (hl : AnalyticAt ℂ l t)
    (hg : ∀ i,AnalyticAt ℂ arcoshLift (edgeSpectral φ B t (q i:ℂ)))
    (hd : ∀ i j,1-negativeAngularRoot φ t (B t) (q i)*negativeAngularRoot φ t (B t) (q j)≠0) :
    AnalyticAt ℂ (fun z => edgeWeight φ B (l z) z (fun i => (q i:ℂ))) t := by
  let g := fun i z => edgeDispersion φ B z (q i:ℂ)
  have ha (i) : AnalyticAt ℂ (g i) t := by
    have hs : AnalyticAt ℂ (fun z : ℂ => edgeSpectral φ B z (q i:ℂ)) t :=
      analyticAt_const.add (hB.mul ((analyticAt_id.sub analyticAt_const).add analyticAt_const))
    exact (hg i).comp_of_eq hs rfl
  have he (i) : exp (-(g i t))=negativeAngularRoot φ t (B t) (q i) := exp_neg_arcoshLift _
  have hne (i j) : sinh ((g i t+g j t)/2)≠0 := sinh_half_nonzero_of_gap (by rw [he,he];exact hd i j)
  have hs (i) : sinh (g i t)≠0 := by simpa only [show (g i t+g i t)/2=g i t by ring] using hne i i
  have hnorm : AnalyticAt ℂ (fun z => particleNormalization n (l z)) t :=
    ((analyticAt_const.mul hl).div_const).cexp.div_const
  apply AnalyticAt.mul (hnorm.mul (Finset.analyticAt_fun_prod Finset.univ (fun i _ => (Complex.analyticAt_sinh.comp (ha i)).inv (hs i))))
  exact Finset.analyticAt_fun_prod (indexPairs n) (fun e _ => analyticAt_const.div ((Complex.analyticAt_sinh.comp (((ha e.1).add (ha e.2)).div_const)).pow 2) (pow_ne_zero 2 (hne e.1 e.2)))

theorem gaussian_on_coefficient_range {φ b M : ℝ} (h₀ : 0<φ) (hπ : φ<Real.pi) (hb : 0<b) :
    ∃ r>0,∃ A>0,∃ κ>0,∀ n : ℕ,∀ q : Fin n→ℝ,(∀ i,|q i|≤Real.pi) →
      ∀ t∈closedBall (0:ℂ) r, ∀ B : ℂ,‖B‖≤M → B.im≤ -b →
      (∀ i,AnalyticAt ℂ arcoshLift (edgeSpectral φ (fun _ => B) t (q i:ℂ))) ∧
      (∀ i j,1-negativeAngularRoot φ t B (q i)*negativeAngularRoot φ t B (q j)≠0) ∧
      ∀ l : ℂ,exp l=B → ‖edgeWeight φ (fun _ => B) l t (fun i => (q i:ℂ))‖≤A^n*Real.exp (-κ*(n:ℝ)^2) := by
  obtain ⟨r,hr,d,hd,C,hC,h⟩ := compact_angular_branch h₀ hπ hb M
  let δ := d^2
  let P := M*(4*C*C/δ^2)
  let U := max C P
  let O := 2*C/δ
  have hδ : 0<δ := sq_pos_of_pos hd
  have hU : 0<U := hC.trans_le (le_max_left _ _)
  have hO : 0<O := by dsimp only [O];positivity
  obtain ⟨A,hA,κ,hκ,hwhole,_⟩ := physical_pair_estimate hU.le hδ
  let N := max 1 M
  have hN : 0<N := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨r,hr,N*O*A,mul_pos (mul_pos hN hO) hA,κ,hκ,?_⟩
  intro n q hq t ht B hB hi
  let u := fun i => negativeAngularRoot φ t B (q i)
  let pairs := fun i j => negativeFermionPair φ t B (q i) (q j)
  have hx (i : Fin n) : (B,q i)∈coefficientAngleSet b M := ⟨⟨by simpa only [mem_closedBall,dist_zero_right] using hB,hi⟩,abs_le.mp (hq i)⟩
  have hu (i : Fin n) := h t B (q i) ht (hx i)
  have hg (i j : Fin n) : δ≤‖1-u i*u j‖ := reciprocal_lower_gap hd (hu i).2.1 (hu j).2.1
  have hne (i j : Fin n) : 1-u i*u j≠0 := norm_pos_iff.mp (hδ.trans_le (hg i j))
  have hp (i j : Fin n) : ‖pairs i j‖≤P := gaussian_pair_bound hδ hB (hu i).2.2 (hu j).2.2 (hg i j)
  have hlim : isPairLimit U δ pairs := physical_angular_pair_limit φ t B q hδ
    (fun i => (hu i).2.2.trans (le_max_left _ _)) hg (fun i j _ => (hp i j).trans (le_max_right _ _))
    (fun i => (angular_curve_analytic (hu i).1).continuousAt)
  refine ⟨fun i => (hu i).1,hne,?_⟩
  intro l hl
  have hone (i) : ‖ISO.oneBody (u i)‖≤O := gaussian_one_bound hδ (hu i).2.2 (hg i i)
  have hb₁ : ‖∏ i,ISO.oneBody (u i)‖≤O^n := by
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hone i)).trans_eq (by simp)
  have h₂ := hwhole n pairs hlim
  have h₀ := gaussian_normalization hB hl n
  rw [actual_weight_pair_split φ t B l hl q hne,norm_mul,norm_mul]
  calc _≤(N^n*O^n)*(A^n*Real.exp (-κ*(n:ℝ)^2)) :=
          mul_le_mul (mul_le_mul h₀ hb₁ (norm_nonneg _) (pow_nonneg hN.le n)) h₂ (norm_nonneg _) (mul_nonneg (pow_nonneg hN.le n) (pow_nonneg hO.le n))
       _=_ := by rw [mul_pow,mul_pow];ring

theorem physical_negative_gaussian {s : ℕ} {F : Family s} (hF : Admissible F)
    {K : Set (Fin s→ℂ)} (hK : IsCompact K) (hsub : K⊆parameterSet F) :
    ∃ r>0,∃ A>0,∃ κ>0,∀ η∈K,∀ n : ℕ,∀ q : Fin n→ℝ,(∀ i,|q i|≤Real.pi) →
      let B := fun z : ℂ => F.chart z η
      let H := fun z : ℂ => edgeWeight (phase F) B (chosenLog F.logSheet (B z)) z (fun i => (q i:ℂ))
      AnalyticOnNhd ℂ H (closedBall 0 r) ∧ ∀ t∈closedBall 0 r,‖H t‖≤A^n*Real.exp (-κ*(n:ℝ)^2) := by
  obtain ⟨b,hb,r₀,hr₀,hm⟩ := compact_chart_imaginary_margin hF hK hsub
  have hData := hF
  obtain ⟨_,_,_,_,_,hr,_,_,⟨M,hM⟩,_⟩ := hData
  obtain ⟨r₁,hr₁,A,hA,κ,hκ,hg⟩ := gaussian_on_coefficient_range (M:=M) (admissible_phase_bounds hF).1 (admissible_phase_bounds hF).2 hb
  let r := min r₁ (min (r₀/2) (F.radius/2))
  have hr' : 0<r := lt_min hr₁ (lt_min (half_pos hr₀) (half_pos hr))
  refine ⟨r,hr',A,hA,κ,hκ,?_⟩
  intro η hη n q hq
  let B := fun t : ℂ => F.chart t η
  have ht₁ {t : ℂ} (ht : t∈closedBall 0 r) : t∈closedBall 0 r₁ := closedBall_subset_closedBall (min_le_left _ _) ht
  have ht₂ {t : ℂ} (ht : t∈closedBall 0 r) : t∈ball 0 r₀ ∧ t∈ball 0 F.radius := by
    have h := min_le_right r₁ (min (r₀/2) (F.radius/2))
    exact ⟨closedBall_subset_ball (((h.trans (min_le_left _ _)).trans_lt (half_lt_self hr₀))) ht,
      closedBall_subset_ball (((h.trans (min_le_right _ _)).trans_lt (half_lt_self hr))) ht⟩
  have hB (t : ℂ) (ht : t∈ball 0 F.radius) : AnalyticAt ℂ B t := by
    apply DifferentiableOn.analyticOnNhd (s:=ball (0:ℂ) F.radius) _ isOpen_ball t ht
    exact fun z hz => (chart_slice_differentiable hF (hsub hη) hz).differentiableWithinAt
  have hres (t : ℂ) (ht : t∈closedBall 0 r) := hg n q hq t (ht₁ ht) (B t) (hM t (ht₂ ht).2 η (hsub hη)) (hm η hη t (ht₂ ht).1)
  have hslit (t : ℂ) (ht : t∈closedBall 0 r) : B t∈slitPlane := Or.inr ((hm η hη t (ht₂ ht).1).trans_lt (neg_lt_zero.mpr hb)).ne
  constructor
  · intro t ht
    have hc := hB t (ht₂ ht).2
    have h := hres t ht
    exact weight_analytic_from_branch _ B _ q t hc ((hc.clog (hslit t ht)).add analyticAt_const) h.1 h.2.1
  · intro t ht
    exact (hres t ht).2.2 _ (exp_chosenLog _ (slitPlane_ne_zero (hslit t ht)))

end
end LinIsing.UISDC.Negative
