import IsingCommon.UISDCPhysicalRadialBounds
import IsingCommon.UISDCFrechetJets

/-! Normal summation gives joint holomorphy of the actual first particle.
Schwarz's bound on a larger auxiliary set then upgrades its radial
limits to compact uniform convergence. -/
namespace LinIsing.UISDC.Noncollinear
noncomputable section
open Set Filter Metric Complex Negative
open scoped Topology

theorem interior_physical_analytic {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F) :
    ∃ U : Set (ParameterPoint d), IsOpen U ∧ familyBase F⊆U ∧
      ∀ m : ℕ,DifferentiableOn ℂ (fun w : ParameterPoint d=>Collar.coeff F (m+1) w.1 w.2)
        (U∩{w : ParameterPoint d | 0<w.1.im ∧ w.1.im<1}) := by
  obtain ⟨U,hU,hbase,hhol,hB,hphysical,hm⟩:=normal_physical_powers F hF
  let V:=U∩{p : ParameterPoint d | 0<p.1.im ∧ p.1.im<1}
  have hi : Continuous (fun p : ParameterPoint d=>p.1.im) := continuous_im.comp continuous_fst
  have hV : IsOpen V := hU.inter ((isOpen_lt continuous_const hi).inter (isOpen_lt hi continuous_const))
  refine ⟨U,hU,hbase,?_⟩
  intro m
  have modes : locallyMajorized V (fun a : ℤ=>familyPower F m a.natAbs) := by
    intro x hx
    obtain ⟨r,hr,hball,W,_,_,t,ht,ht1,bd⟩:=hm x hx
    exact ⟨r,hr,hball,fun a : ℤ=>W m*t^a.natAbs,(ISO.two_sided_geometric_summable ht ht1).mul_left _,
      fun i w hw=>bd m i.natAbs w hw⟩
  have hf (a : ℤ) : DifferentiableOn ℂ (familyPower F m a.natAbs) V := (hhol m _).mono inter_subset_left
  have hsum : DifferentiableOn ℂ (fun w=>∑' a : ℤ,familyPower F m a.natAbs w) V :=
    fun w hw=>(normal_series_fderiv hV hf modes hw).1.differentiableWithinAt
  apply hsum.congr
  intro w hw
  have h:=power_sum_physical m (neg:=F.negativeEndpoint) hw.2.1 (hB w hw.1).2
    (exp_chosenLog F.logSheet (slitPlane_ne_zero (hB w hw.1).1))
  exact ((tsum_congr (fun a : ℤ=>hphysical m a.natAbs w hw.1)).trans h.tsum_eq).symm

theorem compact_physical_period_limit {d : ℕ} (F : Collar.Family d) (hF : Collar.Admissible F)
    {K : Set (Fin d→ℂ)} (hK : IsCompact K) (hKP : K⊆Collar.parameterSet F)
    {b : ℝ} (hb : b∈Icc F.a F.b) (m : ℕ) (hm : 0<m) (g : (Fin d→ℂ)→ℂ)
    (hp : ∀ η∈K,let k:=⌊alpha (m+1)⌋₊; let v:=(k:ℝ)+1-alpha (m+1)
      Tendsto (fun ε : ℝ=>((ε:ℂ)*I)^(v:ℂ)*iteratedDeriv k (fun h=>Collar.coeff F (m+1) h η)
        ((b:ℂ)+(ε:ℂ)*I)) (𝓝[>] 0) (𝓝 (g η))) :
    let k:=⌊alpha (m+1)⌋₊
    let v:=(k:ℝ)+1-alpha (m+1)
    TendstoUniformlyOn (fun (ε : ℝ) η=>((ε:ℂ)*I)^(v:ℂ)*iteratedDeriv k (fun h=>Collar.coeff F (m+1) h η)
      ((b:ℂ)+(ε:ℂ)*I)) g (𝓝[>] 0) K := by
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
  apply uniform_compact_holomorphic_family hK hW (self_subset_thickening hr K) hM.le hp
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
    nhdsWithin_le_nhds (Iio_mem_nhds hs), nhdsWithin_le_nhds (Iio_mem_nhds hy)] with ε he hes hey
  let z:=(b:ℂ)+(ε:ℂ)*I
  have him : z.im=ε:=by simp [z]
  have hre : z.re=b:=by simp [z]
  have hz : z∈Transfer.closedRectangle (F.a-y) (F.b+y) y :=
    ⟨⟨by rw [hre];linarith only [hb.1,hy],by rw [hre];linarith only [hb.2,hy]⟩,him ▸ he.le,him ▸ hey.le⟩
  have hu {η : Fin d→ℂ} (hη : η∈W) : (z,η)∈V :=
    ⟨rect η (subset_closure (hrP (hWK hη))) z hz z (mem_closedBall_self hy.le),him ▸ he,him ▸ hey.trans_le hy1⟩
  refine ⟨?_,fun η hη=>est η (hWK hη) ε ⟨he,hes⟩⟩
  have dG : DifferentiableOn ℂ (fun η : Fin d→ℂ=>G (z,η)) W :=
    hg.comp (show DifferentiableOn ℂ (fun η : Fin d→ℂ=>(z,η)) W from fun η _=>((differentiableAt_const z).prodMk differentiableAt_id).differentiableWithinAt) (fun _ hη=>hu hη)
  apply ((differentiableOn_const (c:=((ε:ℂ)*I)^(v:ℂ))).mul dG).congr
  intro η hη
  exact congrArg (((ε:ℂ)*I)^(v:ℂ)*·) (mixed_jet_holomorphic hV (physical m) (hu hη) [] k).symm

end
end LinIsing.UISDC.Noncollinear
