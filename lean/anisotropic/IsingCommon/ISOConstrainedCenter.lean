import IsingCommon.ISOSiteGaussian
import IsingCommon.ISOEndpoint
import IsingCommon.ISOSiteFourier

/-! The mean of the original piecewise angular profile on each constrained
signed compact torus is strictly inside the oscillatory interval. This is
where both excluded constant endpoint configurations enter the proof. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

def signedAngleCube (σ : Sign) (n : ℕ) : Set (Fin n → ℝ) :=
  angularCube n ∩ {r | ∏ i,anglePoint (r i:ℂ)=signValue σ}

def constrainedCenter {n : ℕ} (x : ℝ) (r : Fin n → ℝ) : ℝ :=
  (∑ i,contourProfile x (r i))/(n:ℝ)

def constrainedCenterFamily (σ : Sign) (n : ℕ) (x : ℝ) : Set (ℝ × ℝ) :=
  (fun r : Fin n → ℝ => (x,constrainedCenter x r)) '' signedAngleCube σ n

theorem signedAngleCube_compact (σ : Sign) (n : ℕ) : IsCompact (signedAngleCube σ n) := by
  have hc : Continuous (fun r : Fin n → ℝ => ∏ i,anglePoint (r i:ℂ)) := by unfold anglePoint; fun_prop
  exact (cube_compact n).inter_right (isClosed_eq hc continuous_const)

theorem constrainedCenter_continuous {x : ℝ} (hx : 0<x) (h₂ : x<2) (n : ℕ) :
    Continuous (constrainedCenter (n:=n) x) := by
  have hF : Continuous (contourProfile x) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    exact (contourProfile_joint_continuousAt (r:=r) hx h₂).comp_of_eq
      (g:=fun t : ℝ × ℝ => contourProfile t.1 t.2) (f:=fun r : ℝ => (x,r)) (by fun_prop) rfl
  unfold constrainedCenter; fun_prop (disch := assumption)

theorem constrainedCenterFamily_compact {x : ℝ} (hx : 0<x) (h₂ : x<2) (σ : Sign) (n : ℕ) :
    IsCompact (constrainedCenterFamily σ n x) :=
  (signedAngleCube_compact σ n).image (continuous_const.prodMk (constrainedCenter_continuous hx h₂ n))

theorem profile_outer_strict {x r : ℝ} (hx : 0<x) (h₂ : x<2) (hr : |r|≤Real.pi) (ho : endpointAngle x< |r|) :
    |contourProfile x r|<endpointAngle x := by
  let b := endpointAngle x
  have hb := endpointAngle_range hx h₂
  have hout (a : ℝ) (ha : b<a) (ha' : a≤Real.pi) : |contourProfile x a|<b := by
    rw [contourProfile_right hx h₂ ha.le,abs_of_nonneg (div_nonneg (mul_nonneg hb.1.le (sub_nonneg.mpr ha')) (sub_pos.mpr hb.2).le)]
    apply (div_lt_iff₀ (sub_pos.mpr hb.2)).mpr
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left ha Real.pi) hb.1
  rcases le_or_gt 0 r with h|h
  · rw [abs_of_nonneg h] at hr ho; exact hout r ho hr
  · rw [abs_of_neg h] at hr ho
    simpa only [contourProfile_odd,abs_neg] using hout (-r) ho hr

theorem profile_endpoint_rigid {x r t : ℝ} (hx : 0<x) (h₂ : x<2) (hr : |r|≤Real.pi)
    (ht : |t|=endpointAngle x) (h : contourProfile x r=t) : r=t := by
  by_cases hi : |r|≤endpointAngle x
  · rwa [contourProfile_inner hi] at h
  have hs := profile_outer_strict hx h₂ hr (lt_of_not_ge hi)
  rw [h,ht] at hs; exact (lt_irrefl _ hs).elim

theorem constrained_center_strict {n : ℕ} (hn : 0<n) {σ : Sign} {x : ℝ} (hx : 0<x) (h₂ : x<2)
    (hno : ∀ θ, onGrid σ n θ → x≠1+Real.cos θ) {r : Fin n → ℝ} (hr : r∈signedAngleCube σ n) :
    |constrainedCenter x r|<endpointAngle x := by
  let b := endpointAngle x
  let f := fun i : Fin n => contourProfile x (r i)
  have hb := endpointAngle_range hx h₂
  have hR (i : Fin n) : |r i|≤Real.pi := abs_le.mpr (mem_univ_pi.mp hr.1 i)
  have hF (i : Fin n) : |f i|≤b := contourProfile_abs_le hx h₂ (hR i)
  have hcos : Real.cos b=x-1 := Real.cos_arccos (by linarith) (by linarith)
  have hnot (t : ℝ) (ht : |t|=b) (hcos' : Real.cos t=x-1) : ¬∀ i,f i=t := by
    intro hall
    have he (i : Fin n) : r i=t := profile_endpoint_rigid hx h₂ (hR i) ht (hall i)
    have hchar : ∏ i,anglePoint (r i:ℂ)=signValue σ := hr.2
    have hg : onGrid σ n t := by simpa only [onGrid,he,Fin.prod_const,anglePoint] using hchar
    exact hno t hg (by linarith)
  have hp : ∃ i,f i<b := by
    by_contra! hf
    exact hnot b (abs_of_pos hb.1) hcos (fun i => le_antisymm (abs_le.mp (hF i)).2 (hf i))
  have hm : ∃ i,-b<f i := by
    by_contra! hf
    exact hnot (-b) (by rw [abs_neg,abs_of_pos hb.1]) (by rw [Real.cos_neg,hcos])
      (fun i => le_antisymm (hf i) (abs_le.mp (hF i)).1)
  have hsum₁ := Finset.sum_lt_sum (s:=Finset.univ) (f:=f) (g:=fun _ => b)
    (fun i _ => (abs_le.mp (hF i)).2) (by obtain ⟨i,hi⟩ := hp; exact ⟨i,Finset.mem_univ i,hi⟩)
  have hsum₂ := Finset.sum_lt_sum (s:=Finset.univ) (f:=fun _ => -b) (g:=f)
    (fun i _ => (abs_le.mp (hF i)).1) (by obtain ⟨i,hi⟩ := hm; exact ⟨i,Finset.mem_univ i,hi⟩)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum₁ hsum₂
  exact abs_lt.mpr ⟨(lt_div_iff₀ hn').mpr (by change -b*(n:ℝ)<∑ i,f i; linarith), (div_lt_iff₀ hn').mpr (by change (∑ i,f i)<b*(n:ℝ); linarith)⟩

theorem admitted_constrained_center {p : Phase} {τ : Sign} {x : ℝ} (hgrid : admittedGridEnergy p τ x)
    {n : ℕ} (hn : 0<n) (σ : Sign) {r : Fin n → ℝ} (hr : r∈signedAngleCube σ n) :
    |constrainedCenter x r|<endpointAngle x :=
  constrained_center_strict hn (admitted_energy_interval hgrid).1 (admitted_energy_interval hgrid).2
    (no_grid_endpoint_any_order hgrid σ n hn) hr

end
end LinIsing.ISO
