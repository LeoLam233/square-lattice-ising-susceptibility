import IsingCommon.ISOSmoothCorner

/-! Smooth the original three-piece angular graph without changing its
affine branches away from the two shrinking corner bands. Its value
converges uniformly and its angular derivative is uniformly bounded. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Metric
open scoped Topology

def smoothContourProfile (x δ r : ℝ) : ℝ :=
  r-Real.pi/(Real.pi-endpointAngle x)*(smoothPositive δ (r-endpointAngle x)-smoothPositive δ (-r-endpointAngle x))
def smoothPeriodicProfile (x δ r : ℝ) : ℝ := smoothContourProfile x δ (principalAngle r)

theorem smoothContourProfile_smooth (x δ : ℝ) : ContDiff ℝ 2 (smoothContourProfile x δ) := by
  unfold smoothContourProfile
  exact contDiff_id.sub (contDiff_const.mul (((smoothPositive_smooth δ).comp (contDiff_id.sub contDiff_const)).sub
    ((smoothPositive_smooth δ).comp (contDiff_id.neg.sub contDiff_const))))

theorem smoothContourProfile_exact {x δ r : ℝ} (hδ : 0<δ) (h₁ : δ≤|r-endpointAngle x|) (h₂ : δ≤|-r-endpointAngle x|) :
    smoothContourProfile x δ r=contourProfile x r := by
  simp only [smoothContourProfile,contourProfile,smoothPositive_exact hδ h₁,smoothPositive_exact hδ h₂]

theorem smoothPeriodicProfile_error {δ : ℝ} (hδ : 0<δ) (x r : ℝ) :
    |smoothPeriodicProfile x δ r-periodicContourProfile x r|≤2*|Real.pi/(Real.pi-endpointAngle x)| *δ := by
  let s := principalAngle r
  let C := Real.pi/(Real.pi-endpointAngle x)
  let g := fun t : ℝ => smoothPositive δ t-max t 0
  have e (t : ℝ) : |g t|≤δ := smoothPositive_error hδ t
  have h : smoothPeriodicProfile x δ r-periodicContourProfile x r=
      C*(g (-s-endpointAngle x)-g (s-endpointAngle x)) := by
    dsimp [smoothPeriodicProfile,periodicContourProfile,smoothContourProfile,contourProfile,C,s,g]; ring
  rw [h,abs_mul]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _ |>.trans (add_le_add (e _) (e _))) (abs_nonneg C)).trans
  apply le_of_eq; dsimp [C]; ring

theorem smoothContourProfile_deriv (x δ r : ℝ) :
    deriv (smoothContourProfile x δ) r=
      1-Real.pi/(Real.pi-endpointAngle x)*(deriv (smoothPositive δ) (r-endpointAngle x)+deriv (smoothPositive δ) (-r-endpointAngle x)) := by
  let b := endpointAngle x
  let C := Real.pi/(Real.pi-b)
  have hd {u : ℝ} := ((smoothPositive_smooth δ).differentiable (by norm_num) u).hasDerivAt
  have h₁ := hd.comp r ((hasDerivAt_id r).sub_const b)
  have h₂ := hd.comp r ((hasDerivAt_id r).neg.sub_const b)
  have h := (hasDerivAt_id r).sub ((h₁.sub h₂).const_mul C)
  exact h.deriv.trans (by dsimp [C,b]; ring)

theorem smoothContourProfile_uniform_deriv (x : ℝ) :
    ∃ L>0, ∀ δ>0, ∀ r : ℝ, |deriv (smoothContourProfile x δ) r|≤L := by
  obtain ⟨M,hM,h⟩ := smoothPositive_uniform_deriv
  let C := Real.pi/(Real.pi-endpointAngle x)
  refine ⟨1+|C| *(M+M),by positivity,?_⟩
  intro δ hδ r
  rw [smoothContourProfile_deriv]
  apply (abs_sub _ _).trans
  rw [abs_one,abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (h δ hδ _) (h δ hδ _))) (abs_nonneg C))

theorem smoothProfile_right_outer {x δ r : ℝ} (hx : 0<x) (h₂ : x<2) (hδ : 0<δ) (hr : endpointAngle x+δ≤r) :
    smoothContourProfile x δ r=outerProfileSlope x*(r-Real.pi) := by
  have hb := (endpointAngle_range hx h₂).1
  rw [smoothContourProfile_exact hδ (by rw [abs_of_nonneg (by linarith : 0≤r-endpointAngle x)]; linarith)
    (by rw [abs_of_nonpos (by linarith : -r-endpointAngle x≤0)]; linarith),contourProfile_right_line hx h₂ (by linarith)]
  ring

theorem smoothProfile_left_outer {x δ r : ℝ} (hx : 0<x) (h₂ : x<2) (hδ : 0<δ) (hr : r≤ -endpointAngle x-δ) :
    smoothContourProfile x δ r=outerProfileSlope x*(r+Real.pi) := by
  have hb := (endpointAngle_range hx h₂).1
  rw [smoothContourProfile_exact hδ (by rw [abs_of_nonpos (by linarith : r-endpointAngle x≤0)]; linarith)
    (by rw [abs_of_nonneg (by linarith : 0≤ -r-endpointAngle x)]; linarith),contourProfile_left_line hx h₂ (by linarith)]
  ring

theorem smoothPeriodicProfile_periodic (x δ : ℝ) : Function.Periodic (smoothPeriodicProfile x δ) (2*Real.pi) := by
  intro r; exact congrArg (smoothContourProfile x δ) (toIocMod_periodic Real.two_pi_pos (-Real.pi) r)

theorem principalAngle_eq {r : ℝ} (hr : r∈Ioc (-Real.pi) Real.pi) : principalAngle r=r :=
  (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hr.1,by linarith [hr.2]⟩

theorem smoothPeriodicProfile_window {x δ : ℝ} (hx : 0<x) (h₂ : x<2) (hδ : 0<δ) (hs : δ≤(Real.pi-endpointAngle x)/4) :
    EqOn (smoothPeriodicProfile x δ) (smoothContourProfile x δ) (Ioo (-Real.pi) (Real.pi+(Real.pi-endpointAngle x)/4)) := by
  intro t ht
  rcases le_or_gt t Real.pi with h|h
  · exact congrArg (smoothContourProfile x δ) (principalAngle_eq ⟨ht.1,h⟩)
  have hb := endpointAngle_range hx h₂
  have hm : t-2*Real.pi∈Ioc (-Real.pi) Real.pi := ⟨by linarith,by linarith [ht.2,Real.pi_pos]⟩
  rw [←(smoothPeriodicProfile_periodic x δ).sub_eq t]
  change smoothContourProfile x δ (principalAngle (t-2*Real.pi))=_
  rw [principalAngle_eq hm,smoothProfile_left_outer hx h₂ hδ (by linarith [ht.2]),smoothProfile_right_outer hx h₂ hδ (by linarith)]
  ring

theorem smoothPeriodicProfile_local {x δ : ℝ} (hx : 0<x) (h₂ : x<2) (hδ : 0<δ) (hs : δ≤(Real.pi-endpointAngle x)/4) (r : ℝ) :
    ∃ k : ℤ, r-(k:ℝ)*(2*Real.pi)=principalAngle r ∧
      smoothPeriodicProfile x δ =ᶠ[𝓝 r] (fun t => smoothContourProfile x δ (t-(k:ℝ)*(2*Real.pi))) := by
  obtain ⟨k,hk⟩ := principalAngle_shift r
  have he : r-(k:ℝ)*(2*Real.pi)=principalAngle r := by linarith
  have hw := principalAngle_window r
  have hb := (endpointAngle_range hx h₂).2
  let U := Ioo (-Real.pi) (Real.pi+(Real.pi-endpointAngle x)/4)
  have hr : r-(k:ℝ)*(2*Real.pi)∈U := by rw [he]; exact ⟨hw.1,by linarith [hw.2]⟩
  refine ⟨k,he,?_⟩
  filter_upwards [(continuous_id.sub (continuous_const (y:=(k:ℝ)*(2*Real.pi)))).continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hr)] with t ht
  exact (((smoothPeriodicProfile_periodic x δ).int_mul k).sub_eq t).symm.trans (smoothPeriodicProfile_window hx h₂ hδ hs ht)

theorem smoothPeriodicProfile_smooth {x δ : ℝ} (hx : 0<x) (h₂ : x<2) (hδ : 0<δ) (hs : δ≤(Real.pi-endpointAngle x)/4) :
    ContDiff ℝ 2 (smoothPeriodicProfile x δ) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  obtain ⟨k,_,he⟩ := smoothPeriodicProfile_local hx h₂ hδ hs r
  exact ((smoothContourProfile_smooth x δ).comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq he

theorem smoothPeriodicProfile_deriv {x δ : ℝ} (hx : 0<x) (h₂ : x<2) (hδ : 0<δ) (hs : δ≤(Real.pi-endpointAngle x)/4) (r : ℝ) :
    deriv (smoothPeriodicProfile x δ) r=deriv (smoothContourProfile x δ) (principalAngle r) := by
  obtain ⟨k,hk,he⟩ := smoothPeriodicProfile_local hx h₂ hδ hs r
  have h := ((smoothContourProfile_smooth x δ).differentiable (by norm_num) (r-(k:ℝ)*(2*Real.pi))).hasDerivAt.comp r ((hasDerivAt_id r).sub_const _)
  exact he.deriv_eq.trans (h.deriv.trans (by rw [mul_one,hk]))

end
end LinIsing.ISO
