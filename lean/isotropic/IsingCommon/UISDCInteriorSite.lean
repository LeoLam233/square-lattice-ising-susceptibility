import IsingCommon.UISDCPairLimits
import IsingCommon.UISDCSiteAnnulus

/-! The two independent contours of the physical site integral. On each
circle the root and angular entries satisfy Appendix A.1 uniformly in N. -/
noncomputable section
namespace LinIsing.UISDC.InteriorSite
open Set MeasureTheory
open scoped Topology BigOperators

theorem pair_order {n : ℕ} (P : Fin n → Fin n → ℂ) :
    (∏ i, ∏ j∈Finset.univ.filter (i<·),P i j)=ManuscriptCauchy.unordered P := by
  simp only [Finset.prod_filter]
  induction n with
  | zero => simp [ManuscriptCauchy.unordered]
  | succ n ih =>
    rw [ManuscriptCauchy.unordered_last,Fin.prod_univ_castSucc]
    have hn (j : Fin (n+1)) : ¬Fin.last n<j := not_lt.mpr (Fin.le_last j)
    simp only [hn,ite_false,Finset.prod_const_one,mul_one]
    simp_rw [Fin.prod_univ_castSucc (fun j : Fin (n+1) => if _ < j then _ else _)]
    simp only [Fin.castSucc_lt_castSucc_iff,Fin.castSucc_lt_last,ite_true]
    rw [Finset.prod_mul_distrib]
    congr 1
    exact ih (fun i j => P i.castSucc j.castSucc)

theorem circle_norm {r : ℝ} (hr : 0≤r) (x : ℝ) : ‖circleValue r x‖=r := by
  simp [circleValue,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,Complex.norm_exp]

private theorem reciprocal_gap {r : ℝ} {v w : ℂ} (hv : ‖v‖=r) (hw : ‖w‖=r) :
    1-r^2≤‖1-v*w‖ := by
  have h := norm_sub_norm_le (1:ℂ) (v*w)
  simpa only [norm_one,norm_mul,hv,hw,pow_two] using h

/-- C and κ depend only on the common contour radius. The N-independent
denominator gap c also controls the site one-body factors. -/
theorem site_weight_bound {r : ℝ} (hr : 0<r) (hr' : r<1) :
    ∃ A>0,∃ κ>0,∀ {c : ℝ},0<c → ∀ K : Coupling,∀ n a b : ℕ,∀ v w : Fin n → ℂ,
      (∀ i, ‖v i‖=r) → (∀ i,‖w i‖=r) → (∀ i,c≤‖dispersion K (v i) (w i)‖) →
      ‖siteWeight K n a b v w‖≤ (A/c)^n*Real.exp (-κ*(n:ℝ)^2)*r^(n*(a+b)) := by
  let δ := 1-r^2
  have hδ : 0<δ := by dsimp [δ]; nlinarith [sq_nonneg (1-r),mul_pos (sub_pos.mpr hr') (show 0<1+r by linarith)]
  let T := 2*r/δ
  let M := max r (T*T)
  obtain ⟨A,hA,κ,hκ,hpair,_⟩ := Cluster.physical_pair_estimate (hr.le.trans (le_max_left _ _)) hδ
  refine ⟨A,hA,κ,hκ,?_⟩
  intro c hc K n a b v w hv hw hd
  let P : Cluster.Pairs n := fun i j => pairH (v i) (v j)*pairH (w i) (w j)
  have single {x y : ℂ} (hx : ‖x‖=r) (hy : ‖y‖=r) : ‖pairH x y‖≤T :=
    Cluster.rootKernel_norm_bound hr.le hδ hx.le hy.le (reciprocal_gap hx hy)
  have ho : P∈Cluster.ordinaryArray n M δ := by
    refine ⟨v,w,fun i => (hw i).le.trans (le_max_left _ _),fun i j => reciprocal_gap (hw i) (hw j),
        fun i j => norm_pos_iff.mp (hδ.trans_le (reciprocal_gap (hv i) (hv j))),?_,fun _ _ _ =>rfl⟩
    intro i j _
    change ‖pairH (v i) (v j)*pairH (w i) (w j)‖≤M
    rw [norm_mul]
    exact (mul_le_mul (single (hv i) (hv j)) (single (hw i) (hw j)) (norm_nonneg _) (by dsimp [T]; positivity)).trans (le_max_right _ _)
  have hp := hpair n P (Cluster.ordinary_is_pair_limit ho)
  have hdet : ‖∏ i, ∏ j∈Finset.univ.filter (i<·),P i j‖≤A^n*Real.exp (-κ*(n:ℝ)^2) := by rwa [pair_order]
  have hone (i : Fin n) : ‖v i^a*w i^b/dispersion K (v i) (w i)‖≤r^(a+b)/c := by
    rw [norm_div,norm_mul,norm_pow,norm_pow,hv,hw,←pow_add]
    exact div_le_div_of_nonneg_left (pow_nonneg hr.le _) hc (hd i)
  have hprod := Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => norm_nonneg _) (fun i _ => hone i)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hprod
  unfold siteWeight
  rw [norm_mul]
  rw [norm_prod (f:=fun i => v i^a*w i^b/dispersion K (v i) (w i))]
  apply (mul_le_mul hdet hprod (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)).trans_eq
  rw [div_pow,div_pow,←pow_mul,Nat.mul_comm]
  ring

theorem cube_measure (n : ℕ) :
    (volume : Measure (Fin n→ℝ)) (angularCube n)=(ENNReal.ofReal (2*Real.pi))^n := by
  rw [angularCube,volume_pi_pi]
  simp only [Real.volume_Ioc,sub_neg_eq_add,←two_mul,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem cube_measure_real (n : ℕ) : (volume : Measure (Fin n→ℝ)).real (angularCube n)=(2*Real.pi)^n := by
  simp only [Measure.real,cube_measure,ENNReal.toReal_pow,ENNReal.toReal_ofReal Real.two_pi_pos.le]

/-- Fixed radius form, for any positive lower bound on the actual dispersion of the two circles. -/
theorem fixed_double_site {r : ℝ} (hr : 0<r) (hr' : r<1) :
    ∃ A>0,∃ κ>0,∀ K : Coupling,∀ c>0,
      (∀ v w' : ℂ, ‖v‖=r → ‖w'‖=r → c≤‖dispersion K v w'‖) →
      ∀ n a b : ℕ,‖doubleSiteAt K r n a b‖≤
        (A/c)^n/(n.factorial:ℝ)*Real.exp (-κ*(n:ℝ)^2)*r^(n*(a+b)) := by
  obtain ⟨A,hA,κ,hκ,hw⟩ := site_weight_bound hr hr'
  refine ⟨A,hA,κ,hκ,?_⟩
  intro K c hc hd n a b
  let D := (A/c)^n*Real.exp (-κ*(n:ℝ)^2)*r^(n*(a+b))
  have hconst (x y : Fin n → ℝ) :
      ‖siteWeight K n a b (circleValue r ∘ x) (circleValue r ∘ y)‖≤D :=
    hw hc K n a b _ _ (fun i => circle_norm hr.le _) (fun i => circle_norm hr.le _)
      (fun i => hd _ _ (circle_norm hr.le _) (circle_norm hr.le _))
  have hfinite : (volume : Measure (Fin n → ℝ)) (angularCube n)<⊤ := by
    rw [cube_measure];finiteness
  have hinner (x : Fin n→ℝ) := norm_setIntegral_le_of_norm_le_const hfinite
    (fun y _ => hconst x y)
  have houter := norm_setIntegral_le_of_norm_le_const hfinite (fun x _ => hinner x)
  rw [cube_measure_real] at houter
  unfold doubleSiteAt
  rw [norm_div,norm_mul,norm_pow,Complex.norm_natCast,
    show ‖2*(Real.pi:ℂ)‖=2*Real.pi from by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]]
  apply (div_le_iff₀ (mul_pos (by positivity) (pow_pos Real.two_pi_pos _))).mpr
  apply houter.trans_eq
  dsimp only [D]
  rw [two_mul n,pow_add]
  field_simp

/-- Original compact-family estimate 1039–1045 for the actual
normalized N-particle double circle, including N=0. -/
theorem compact_double_site {L : Set Coupling} (hL : IsCompact L) (hLS : L⊆spectrumᶜ) :
    ∃ V : Set Coupling, IsOpen V ∧ L⊆V ∧ ∃ r>0,r<1 ∧ ∃ C>0,∃ κ>0,
      ∀ K∈V,∀ n a b : ℕ,‖doubleSiteAt K r n a b‖≤
        C^n/(n.factorial:ℝ)*Real.exp (-κ*(n:ℝ)^2)*r^(n*(a+b)) := by
  obtain ⟨V,hV,hLV,r,hr,hr',c,hc,hd⟩ := SiteAnnulus.common_annular_gap hL hLS
  obtain ⟨A,hA,κ,hκ,h⟩ := fixed_double_site hr hr'
  refine ⟨V,hV,hLV,r,hr,hr',A/c,div_pos hA hc,κ,hκ,?_⟩
  intro K hK
  exact h K c hc (fun v w' hv hw => hd K hK v w' hv.ge (hv.le.trans hr'.le) hw.ge (hw.le.trans hr'.le))

end LinIsing.UISDC.InteriorSite
