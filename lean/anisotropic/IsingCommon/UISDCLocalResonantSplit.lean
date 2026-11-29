import IsingCommon.UISDCLocalBoundedPoleDivision
import IsingCommon.UISDCLocalCanonicalPole
import IsingCommon.UISDCLocalNonresonantDisk

/-! For the very same moving Rouché zero as in the radial estimates,
the true normalized physical kernel is a simple pole plus a uniformly
Gaussian, holomorphic remainder on the larger c/n disk. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem physical_resonant_kernel_split {s : ℕ} {F : Family s} (hF : Admissible F) {η : Fin s→ℂ} (hη : η∈parameterSet F) :
    ∃ σ₀>0,∃ a>0,∃ r>0,∃ K>0,∃ A>0,∃ κ>0,∃ C>0,
      ∀ σ∈Ioc (0:ℝ) σ₀,∀ k : ℕ,let n := resonantParticle F.denominator k
      ∀ q : Fin n→ℝ,(∀ i,|q i|≤Real.pi) →
        let S := ∑ i,q i^2
        let B := fun z => F.chart z η
        let G := fun z => edgeGamma (phase F) B z (fun i => (q i:ℂ))
        let H := fun z => edgeWeight (phase F) B (chosenLog F.logSheet (B z)) z (fun i => (q i:ℂ))
        let b := (n:ℂ)*((phase F:ℂ)*I)
        0<S → S<σ → ∃ T∈ball (0:ℂ) r,G T=b ∧ T≠0 ∧ deriv G T≠0 ∧
          (1-K*σ)*S/(2*(n:ℝ))≤‖T‖ ∧ ‖T‖≤K*S/(n:ℝ) ∧ (∀ z∈closedBall 0 r,G z=b → z=T) ∧
          ∃ Hrem : ℂ→ℂ,AnalyticOnNhd ℂ Hrem (closedBall 0 (a/(n:ℝ))) ∧
            (∀ z∈closedBall 0 (a/(n:ℝ)),‖Hrem z‖≤C*(A^n*Real.exp (-κ*(n:ℝ)^2))) ∧
            ∀ z∈closedBall 0 (a/(n:ℝ)),z≠T →
              cothWeight G H z=(2*H T/deriv G T)/(z-T)+Hrem z := by
  obtain ⟨r₁,hr₁,σ₁,hσ₁,K,hK,c,hc,hpole⟩ := canonical_rough_pole hF hη
  obtain ⟨r₂,hr₂,A,hA,κ,hκ,hH⟩ := physical_negative_gaussian hF (K:={η}) isCompact_singleton (singleton_subset_iff.mpr hη)
  obtain ⟨d,hd,M,hM,hR,hMb,hcoth⟩ := at_prescribed_coth hF
  obtain ⟨a₀,ha₀,σ₂,hσ₂,hF₀⟩ := small_field_uniform_disk hF hη hd
  let r := min r₁ r₂/2
  have hr : 0<r := half_pos (lt_min hr₁ hr₂)
  have hrA : r<r₁ := (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left _ _)
  have hrH : r≤r₂ := (half_le_self (lt_min hr₁ hr₂).le).trans (min_le_right _ _)
  let σ₀ := min σ₁ (min σ₂ (r/(4*K)))
  let a := min a₀ (r/4)
  let C := M+(2/c)/(r/2)
  have hσ₀ : 0<σ₀ := lt_min hσ₁ (lt_min hσ₂ (by positivity))
  have ha : 0<a := lt_min ha₀ (by positivity)
  have hC : 0<C := by dsimp only [C];positivity
  refine ⟨σ₀,hσ₀,a,ha,r₁,hr₁,K,hK,A,hA,κ,hκ,C,hC,?_⟩
  intro σ hσ k
  let n := resonantParticle F.denominator k
  have hden := hF.1
  have hn : 0<n := by dsimp [n,resonantParticle];exact Nat.mul_pos (by omega) (by omega)
  have hN : 1≤(n:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hN
  have hN' : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  dsimp only
  intro q hq
  let S := ∑ i,q i^2
  let B := fun z => F.chart z η
  let G := fun z => edgeGamma (phase F) B z (fun i => (q i:ℂ))
  let H := fun z => edgeWeight (phase F) B (chosenLog F.logSheet (B z)) z (fun i => (q i:ℂ))
  let b := (n:ℂ)*((phase F:ℂ)*I)
  let D := fun z => G z-b
  let E := A^n*Real.exp (-κ*(n:ℝ)^2)
  have hE : 0≤E := by dsimp only [E];positivity
  intro hS hs
  obtain ⟨T,hT,hG₀,hT',hlo,hhi,huniq,P,hP,hPb,hfac,hder⟩ := hpole σ (hσ.2.trans (min_le_left _ _)) n hn q hS hs
  have hsmall : K*S<r/4 := by
    have H := (lt_div_iff₀ (show 0<4*K by positivity)).mp (hs.trans_le (hσ.2.trans ((min_le_right _ _).trans (min_le_right _ _))))
    linarith only [H]
  have hT₂ : T∈ball (0:ℂ) (r/2) := by
    rw [mem_ball,dist_zero_right]
    exact hhi.trans_lt (((div_le_self (mul_nonneg hK.le hS.le) hN).trans_lt hsmall).trans (by linarith only [hr]))
  have hi : closedBall (0:ℂ) r⊆ball 0 r₁ := closedBall_subset_ball hrA
  have hPc : AnalyticOnNhd ℂ P (closedBall (0:ℂ) r) := hP.mono hi
  have hPl (z : ℂ) (hz : z∈closedBall 0 r) := hPb z (ball_subset_closedBall (hi hz))
  obtain ⟨hHol,hBound⟩ := hH η (mem_singleton _) n q hq
  have hHc : AnalyticOnNhd ℂ H (closedBall (0:ℂ) r) := hHol.mono (closedBall_subset_closedBall hrH)
  have hHcos (z : ℂ) (hz : z∈closedBall 0 r) : ‖H z‖≤E := hBound z (closedBall_subset_closedBall hrH hz)
  let J := fun z=>H z/P z
  obtain ⟨_,hJd,hJb⟩ := uniform_quotient_difference hr hc hE hHc hPc hHcos hPl hT₂
  have hT₁ : T∈ball (0:ℂ) r := ball_subset_ball (half_le_self hr.le) hT₂
  obtain ⟨_,_,hdiv⟩ := split_moving_pole hn hT₁ (hHc.mono ball_subset_closedBall) (hPc.mono ball_subset_closedBall)
    (fun z hz => norm_pos_iff.mp (hc.trans_le (hPl z (ball_subset_closedBall hz)))) hfac hder
  have hDf : deriv G T≠0 := hder ▸ mul_ne_zero hN' (norm_pos_iff.mp (hc.trans_le (hPb T (ball_subset_closedBall hT))))
  obtain ⟨hG,hDb⟩ := hF₀ n hn q (hs.trans_le (hσ.2.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hD₁ : closedBall (0:ℂ) (a/(n:ℝ))⊆closedBall 0 (a₀/(n:ℝ)) := closedBall_subset_closedBall (div_le_div_of_nonneg_right (min_le_left _ _) hp.le)
  have hD₂ : closedBall (0:ℂ) (a/(n:ℝ))⊆ball 0 (r/2) := closedBall_subset_ball
    (((div_le_self ha.le hN).trans (min_le_right _ _)).trans_lt (by linarith only [hr]))
  have hDom {z : ℂ} (hz : z∈closedBall 0 (a/(n:ℝ))) : z∈ball 0 r := ball_subset_ball (half_le_self hr.le) (hD₂ hz)
  have hbd {z : ℂ} (hz : z∈closedBall 0 (a/(n:ℝ))) : D z∈closedBall 0 d :=
    mem_closedBall_iff_norm.mpr (by rw [sub_zero];exact hDb z (hD₁ hz))
  let V := fun z : ℂ => regularCoth (D z)*H z+(2/(n:ℂ))*dslope J T z
  refine ⟨T,hT,hG₀,hT',hDf,hlo,hhi,huniq,V,?_,?_,?_⟩
  · intro z hz
    have hda : AnalyticAt ℂ D z := (hG z (hD₁ hz)).sub analyticAt_const
    exact (((hR _ (hbd hz)).comp_of_eq hda rfl).mul (hHc z (ball_subset_closedBall (hDom hz)))).add
      (analyticAt_const.mul (hJd z (hD₂ hz)))
  · intro z hz
    have hb₁ := hMb _ (hbd hz)
    have hb₂ := hHcos z (ball_subset_closedBall (hDom hz))
    have hb₃ := hJb z (ball_subset_closedBall (hD₂ hz))
    have htwo : ‖2/(n:ℂ)‖≤2 := by rw [norm_div,Complex.norm_two,Complex.norm_natCast];exact div_le_self (by norm_num) hN
    change ‖regularCoth (D z)*H z+2/(n:ℂ)*dslope J T z‖≤C*E
    calc _≤‖regularCoth (D z)*H z‖+‖2/(n:ℂ)*dslope J T z‖ := norm_add_le _ _
         _≤M*E+2*((E/c)/(r/2)) := by rw [norm_mul,norm_mul];exact add_le_add (mul_le_mul hb₁ hb₂ (norm_nonneg _) hM.le) (mul_le_mul htwo hb₃ (norm_nonneg _) (by norm_num))
         _=_ := by dsimp only [C];ring
  · intro z hz hne
    have hdz : D z≠0 := by rw [show D z=(n:ℂ)*(z-T)*P z from hfac z];exact mul_ne_zero (mul_ne_zero hN' (sub_ne_zero.mpr hne)) (norm_pos_iff.mp (hc.trans_le (hPl z (ball_subset_closedBall (hDom hz)))))
    have h₁ := hcoth k (G z) (hbd hz) hdz
    have h₂ := hdiv z (hDom hz) hne
    change (1+exp (-G z))/(1-exp (-G z))*H z=(2*H T/deriv G T)/(z-T)+V z
    rw [h₁]
    change (2/D z+regularCoth (D z))*H z=(2*H T/deriv G T)/(z-T)+(regularCoth (D z)*H z+2/(n:ℂ)*dslope J T z)
    change 2*H z/D z=(2*H T/deriv G T)/(z-T)+2/(n:ℂ)*dslope J T z at h₂
    linear_combination h₂

end
end LinIsing.UISDC.Negative
