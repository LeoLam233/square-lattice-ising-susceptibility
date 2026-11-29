import IsingCommon.UISDCCompactPhysicalPeriods
import IsingCommon.UISDCLocalParameterCauchy

/-! Uniform estimates for every prescribed auxiliary derivative of the
physical rescaled transverse jet, on a single positive-height interval.
The larger parameter neighborhood and radius are chosen before the
differentiation order or the parameter value. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Metric Complex Negative
open scoped Topology

theorem physical_scaled_mixed_bound {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    {K : Set (Fin d→ℂ)} (hK : IsCompact K) (hKP : K⊆Collar.parameterSet F)
    {b : ℝ} (hb : b∈Icc F.a F.b) (m : ℕ) (hm : 0<m) :
    let k:=⌊alpha (m+1)⌋₊
    let v:=(k:ℝ)+1-alpha (m+1)
    ∃ δ>0,∃ ρ>0,∃ M>0,∀ j : List (Fin d),∀ η∈K,∀ ε∈Ioo (0:ℝ) δ,
      ‖Collar.parameterDerivative j (fun ξ=>((ε:ℂ)*I)^(v:ℂ)*
        iteratedDeriv k (fun h=>Collar.coeff F (m+1) h ξ) ((b:ℂ)+(ε:ℂ)*I)) η‖≤cauchyCost j.length ρ*M := by
  let k:=⌊alpha (m+1)⌋₊
  let v:=(k:ℝ)+1-alpha (m+1)
  have hParam : IsOpen (Collar.parameterSet F) := isOpen_set_pi finite_univ (fun _ _=>isOpen_ball)
  obtain ⟨r,hr,hrP⟩:=hK.exists_cthickening_subset_open hParam hKP
  let W:=thickening r K
  let K':=cthickening r K
  have hW:IsOpen W:=isOpen_thickening
  have hWK:W⊆K':=thickening_subset_cthickening r K
  obtain ⟨s,hs,M,hM,est⟩:=physical_scaled_uniform_bound F hF (hK.cthickening (r:=r)) hrP hb m hm
  obtain ⟨U,hU,hbase,physical⟩:=interior_physical_analytic F hF
  obtain ⟨y,hy,hy1,rect⟩:=common_thermal_rectangle hF hU hbase
  let V:=U∩{p : ParameterPoint d | 0<p.1.im ∧ p.1.im<1}
  have hi : Continuous (fun p : ParameterPoint d=>p.1.im) := continuous_im.comp continuous_fst
  have hV:IsOpen V:=hU.inter ((isOpen_lt continuous_const hi).inter (isOpen_lt hi continuous_const))
  let f:=fun p : ParameterPoint d=>Collar.coeff F (m+1) p.1 p.2
  let G:=directionalJets (mixedDirections k ([]:List (Fin d))) f
  have hg:DifferentiableOn ℂ G V:=jets_holomorphic hV (physical m) _ (mixed_direction_norm k [])
  refine ⟨min s y,lt_min hs hy,r/2,half_pos hr,M,hM,?_⟩
  intro j η hη ε he
  let z:=(b:ℂ)+(ε:ℂ)*I
  have him : z.im=ε:=by simp [z]
  have hre : z.re=b:=by simp [z]
  have hes:=he.2.trans_le (min_le_left _ _)
  have hey:=he.2.trans_le (min_le_right _ _)
  have hz : z∈Transfer.closedRectangle (F.a-y) (F.b+y) y :=
    ⟨⟨by rw [hre];linarith only [hb.1,hy],by rw [hre];linarith only [hb.2,hy]⟩,him ▸ he.1.le,him ▸ hey.le⟩
  have hu {ξ : Fin d→ℂ} (hξ : ξ∈W) : (z,ξ)∈V :=
    ⟨rect ξ (subset_closure (hrP (hWK hξ))) z hz z (mem_closedBall_self hy.le),him ▸ he.1,him ▸ hey.trans_le hy1⟩
  have dG : DifferentiableOn ℂ (fun ξ : Fin d→ℂ=>G (z,ξ)) W :=
    hg.comp (show DifferentiableOn ℂ (fun ξ : Fin d→ℂ=>(z,ξ)) W from fun ξ _=>((differentiableAt_const z).prodMk differentiableAt_id).differentiableWithinAt) (fun _ hξ=>hu hξ)
  have hball : closedBall η (r/2)⊆W :=
    (closedBall_subset_ball (half_lt_self hr)).trans (ball_subset_thickening hη r)
  apply auxiliary_cauchy hW _ j (half_pos hr) hball
  · intro ξ hξ
    exact est ξ (hWK (hball hξ)) ε ⟨he.1,hes⟩
  · apply ((differentiableOn_const (c:=((ε:ℂ)*I)^(v:ℂ))).mul dG).congr
    intro ξ hξ
    exact congrArg (((ε:ℂ)*I)^(v:ℂ)*·) (mixed_jet_holomorphic hV (physical m) (hu hξ) [] k).symm

end
end LinIsing.UISDC.Noncollinear
