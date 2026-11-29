import IsingCommon.UISDCLocalUniformSharpScalar

/-! The even physical angular phase bounds its cubic jet by the actual
winding angle and controls its fourth jet on one common complex box. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem common_even_angular_jets {s : ℕ} {F : Family s} (hF : Admissible F) :
    ∃ r>0,∃ M>0,∀ η∈parameterSet F,
      let g := physicalScalar F η
      AnalyticOnNhd ℂ g (ball 0 r) ∧ (∀ p∈ball (0:ℂ × ℂ) r,‖angularJet 4 g p‖≤M) ∧
      (∀ τ d t : ℂ,(τ,d)∈ball (0:ℂ × ℂ) r → (t,d)∈ball (0:ℂ × ℂ) r →
        ‖angularJet 2 g (t,d)-angularJet 2 g (τ,d)‖≤M*‖t-τ‖) ∧
      ∀ t d : ℂ,(t,d)∈ball (0:ℂ × ℂ) r → ‖angularJet 3 g (t,d)‖≤M*‖d‖ := by
  obtain ⟨S,hS,B,hB,_,_,H⟩ := scalar_family_angular_box hF
  let r := S/4
  have hr : 0<r := by dsimp only [r];positivity
  have h₂ : 0<2*r := mul_pos (by norm_num) hr
  let D := fun k : ℕ=>(k.factorial:ℝ)*B/(2*r)^k
  let M := D 4+2*D 2/r+2*D 3/r
  have hD (k : ℕ) : 0<D k := by dsimp only [D];positivity
  have hM : 0<M := add_pos (add_pos (hD 4) (div_pos (mul_pos (by norm_num) (hD 2)) hr))
    (div_pos (mul_pos (by norm_num) (hD 3)) hr)
  refine ⟨r,hr,M,hM,?_⟩
  intro η hη
  let g := physicalScalar F η
  have hfour : 2*(2*r)=S := by dsimp only [r];ring
  obtain ⟨hol,bnd,_⟩ := H η hη
  have ha : AnalyticOnNhd ℂ g (ball 0 (2*(2*r))) := by rw [hfour];exact hol
  have hb : ∀ w∈ball (0:ℂ × ℂ) (2*(2*r)),‖g w‖≤B := by rw [hfour];exact bnd
  have incl : ball (0:ℂ × ℂ) r⊆ball 0 (2*r) := ball_subset_ball (by linarith only [hr])
  have hin : ball (0:ℂ × ℂ) (2*r)⊆ball 0 (2*(2*r)) := ball_subset_ball (by linarith only [hr])
  have bound (k : ℕ) (w : ℂ × ℂ) (hw : w∈ball 0 (2*r)) := angular_jet_disk_estimate h₂ ha hb k w hw
  have diff (k : ℕ) : ∀ w∈ball (0:ℂ × ℂ) r,‖fderiv ℂ (angularJet k g) w‖≤2*D k/r :=
    schwarz_inner_derivative hr (fun z hz=>angularJet_analyticAt (ha z (hin hz)) k) (bound k)
  have dh (k : ℕ) (x y : ℂ × ℂ) (hx : x∈ball 0 r) (hy : y∈ball 0 r) :
      ‖angularJet k g y-angularJet k g x‖≤2*D k/r*‖y-x‖ :=
    (convex_ball (0:ℂ × ℂ) r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz=>(angularJet_analyticAt (ha z (hin (incl hz))) k).differentiableAt) (diff k) hx hy
  have hd₂ := div_pos (mul_pos (by norm_num : (0:ℝ)<2) (hD 2)) hr
  have hd₃ := div_pos (mul_pos (by norm_num : (0:ℝ)<2) (hD 3)) hr
  have hM₄ : D 4≤M := by dsimp only [M];linarith only [hd₂,hd₃]
  have hM₂ : 2*D 2/r≤M := by dsimp only [M];linarith only [hD 4,hd₃]
  have hM₃ : 2*D 3/r≤M := by dsimp only [M];linarith only [hD 4,hd₂]
  refine ⟨fun w hw=>ha w (hin (incl hw)),fun w hw=>(bound 4 w (incl hw)).trans hM₄,?_,?_⟩
  · intro τ d t hτ ht
    have hdif : ‖angularJet 2 g (t,d)-angularJet 2 g (τ,d)‖≤(2*D 2/r)*‖t-τ‖ := by
      simpa [Prod.norm_def] using dh 2 (τ,d) (t,d) hτ ht
    exact hdif.trans (mul_le_mul_of_nonneg_right hM₂ (norm_nonneg _))
  · intro t d ht
    have hparts : ‖t‖<r ∧ ‖d‖<r := by
      simpa [Metric.mem_ball,dist_eq_norm,Prod.norm_def] using ht
    have ht₀ : (t,(0:ℂ))∈ball (0:ℂ × ℂ) r := by
      simpa [Metric.mem_ball,dist_eq_norm,Prod.norm_def] using hparts.1
    have heven (z w : ℂ) : g (z,-w)=g (z,w) := edge_dispersion_even _ _ _ _
    have hdif : ‖angularJet 3 g (t,d)‖≤(2*D 3/r)*‖d‖ := by
      simpa [angularJet_three_zero heven t,Prod.norm_def] using dh 3 (t,0) (t,d) ht₀ ht
    exact hdif.trans (mul_le_mul_of_nonneg_right hM₃ (norm_nonneg _))

end
end LinIsing.UISDC.Negative
