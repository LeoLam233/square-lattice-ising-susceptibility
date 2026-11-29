import IsingCommon.UISDCEqualProofIntervalHead

/-! UISDC 1631–1657. On the entire prescribed signed interval, uniform
limits on horizontal lines identify the tangential derivatives. Translating
line segments up a common distance before taking a limit gives the full
two-point estimate on each shorter closed collar, including its real edge. -/
namespace LinIsing.UISDC.Radial.Chart
noncomputable section
open Set Filter Complex Metric Asymptotics ISO EqualRatio MeasureTheory
open IsingManuscript.UISDC
open scoped Topology BigOperators Interval
set_option maxHeartbeats 1000000

theorem energy_strip_compact (a b Y : ℝ) : IsCompact (Collar.strip a b Y) := by
  let V := fun p : ℝ×ℝ => energyHeight p.1 p.2
  have he : Collar.strip a b Y=V '' (Icc a b ×ˢ Icc 0 Y) := by
    ext z
    constructor
    · intro hz
      exact ⟨(z.re,z.im),hz,Complex.re_add_im z⟩
    · rintro ⟨⟨x,y⟩,h,rfl⟩
      change (x∈Icc a b ∧ y∈Icc 0 Y) at h
      simpa [V,Collar.strip,energyHeight,Complex.mul_re,Complex.mul_im] using h
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).image (by dsimp [V,energyHeight];fun_prop)

theorem energy_height_mem {a b Y x y : ℝ} (hx : x∈Icc a b) (hy : y∈Icc 0 Y) :
    energyHeight x y∈Collar.strip a b Y := by
  simpa [Collar.strip,energyHeight,Complex.mul_re,Complex.mul_im] using And.intro hx hy

theorem uniformly_to_real_trace {J : ℂ→ℂ} {a b Y : ℝ} (hY : 0<Y)
    (hJ : ContinuousOn J (Collar.strip a b Y)) :
    TendstoUniformlyOn (fun y : ℝ => fun x => J (energyHeight x y))
      (fun x : ℝ => J (x:ℂ)) (𝓝[>] 0) (Icc a b) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩:=Metric.uniformContinuousOn_iff.mp
    ((energy_strip_compact a b Y).uniformContinuousOn_of_continuous hJ) ε hε
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hY hδ))] with y hy hys
  intro x hx
  rw [←energyHeight_zero x]
  apply hd _ (energy_height_mem hx ⟨le_rfl,hY.le⟩) _ (energy_height_mem hx ⟨le_of_lt hy,(lt_min_iff.mp hys).1.le⟩)
  simpa [dist_energyHeight,abs_of_pos (show 0<y from hy)] using (lt_min_iff.mp hys).2

theorem horizontal_jet_derivative {f : ℂ→ℂ} {a b Y : ℝ} (hY : 0<Y)
    (hf : ∀ z∈openUpper, AnalyticAt ℂ f z) {j : ℕ} {J L : ℂ→ℂ}
    (hJ : ContinuousOn J (Collar.strip a b Y)) (hL : ContinuousOn L (Collar.strip a b Y))
    (eJ : EqOn J (iteratedDeriv j f) (Collar.inside a b Y))
    (eL : EqOn L (iteratedDeriv (j+1) f) (Collar.inside a b Y)) {x : ℝ} (hx : x∈Ioo a b) :
    HasDerivAt (fun u : ℝ => J (u:ℂ)) (L (x:ℂ)) x := by
  refine hasDerivAt_of_tendstoUniformlyOn (f:=fun y : ℝ => fun v : ℝ => J (energyHeight v y)) isOpen_Ioo ((uniformly_to_real_trace hY hL).mono Ioo_subset_Icc_self) ?_ ?_
    hx
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hY)] with y hy hyY
    intro v hv
    have hz (w : ℝ) (hw : w∈Ioo a b) : energyHeight w y∈Collar.inside a b Y :=
      ⟨energy_height_mem (Ioo_subset_Icc_self hw) ⟨le_of_lt hy,le_of_lt hyY⟩,by simpa [openUpper,energyHeight_im] using hy⟩
    have hnear : (fun w : ℝ => J (energyHeight w y))=ᶠ[𝓝 v] (fun w : ℝ => iteratedDeriv j f (energyHeight w y)) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hv) (fun w hw => eJ (hz w hw))
    have h:=((analytic_energy_derivative (hf _ (hz v hv).2) j).differentiableAt.hasDerivAt.comp (v:ℂ)
      ((hasDerivAt_id (v:ℂ)).add_const ((y:ℂ)*I))).comp_ofReal
    rw [eL (hz v hv),iteratedDeriv_succ]
    apply HasDerivAt.congr_of_eventuallyEq _ hnear
    simpa only [Function.comp_def,id_eq,mul_one,energyHeight] using h
  · intro v hv
    exact (uniformly_to_real_trace hY hJ).tendsto_at (Ioo_subset_Icc_self hv)

theorem horizontal_segment_trace {f : ℂ→ℂ} {a b Y : ℝ} (hY : 0<Y)
    (hf : ∀ z∈openUpper, AnalyticAt ℂ f z) {j : ℕ} {J L : ℂ→ℂ}
    (hJ : ContinuousOn J (Collar.strip a b Y)) (hL : ContinuousOn L (Collar.strip a b Y))
    (eJ : EqOn J (iteratedDeriv j f) (Collar.inside a b Y))
    (eL : EqOn L (iteratedDeriv (j+1) f) (Collar.inside a b Y))
    {u v : ℝ} (hu : u∈Ioo a b) (hv : v∈Ioo a b) :
    (∫ w in u..v,L (w:ℂ))=J (v:ℂ)-J (u:ℂ) := by
  have hsub : uIcc u v⊆Ioo a b:=by
    intro w hw
    exact ⟨(lt_min hu.1 hv.1).trans_le hw.1,hw.2.trans_lt (max_lt hu.2 hv.2)⟩
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w hw => horizontal_jet_derivative hY hf hJ hL eJ eL (hsub hw))
  have hC : ContinuousOn (fun w : ℝ => L (w:ℂ)) (uIcc u v) :=
    hL.comp continuous_ofReal.continuousOn (fun w hw => by
      rw [←energyHeight_zero w];exact energy_height_mem (Ioo_subset_Icc_self (hsub hw)) ⟨le_rfl,hY.le⟩)
  exact hC.intervalIntegrable

theorem closed_collar_lipschitz {f : ℂ→ℂ} {a b Y : ℝ}
    (hf : ∀ z∈openUpper, AnalyticAt ℂ f z) {j : ℕ} {J L : ℂ→ℂ}
    (hJ : ContinuousOn J (Collar.strip a b Y)) (hL : ContinuousOn L (Collar.strip a b Y))
    (eJ : EqOn J (iteratedDeriv j f) (Collar.inside a b Y))
    (eL : EqOn L (iteratedDeriv (j+1) f) (Collar.inside a b Y)) {Y' : ℝ} (hY' : Y'<Y) :
    ∃ M>0,∀ z∈Collar.strip a b Y',∀ w∈Collar.strip a b Y',‖J z-J w‖≤M*‖z-w‖ := by
  obtain ⟨M,hm⟩:=(energy_strip_compact a b Y).exists_bound_of_continuousOn hL
  have hC : Convex ℝ (Collar.inside a b Y):=(strip_convex _ _ _).inter (convex_halfSpace_im_gt _)
  have hB (z w : ℂ) (hz : z∈Collar.inside a b Y) (hw : w∈Collar.inside a b Y) :
      ‖J z-J w‖≤M*‖z-w‖ := by
    rw [eJ hz,eJ hw]
    apply Convex.norm_image_sub_le_of_norm_deriv_le (fun v hv => (analytic_energy_derivative (hf _ hv.2) j).differentiableAt) _ hC hw hz
    intro v hv
    rw [←iteratedDeriv_succ,←eL hv]
    exact hm _ hv.1
  let shift:=fun (z : ℂ) (t : ℝ) => z+(t:ℂ)*I
  have hIn (z : ℂ) (hz : z∈Collar.strip a b Y') :
      ∀ᶠ t in 𝓝[>] (0:ℝ),shift z t∈Collar.inside a b Y := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hY'))] with t ht ht'
    have e1 : (shift z t).re=z.re:=by simp [shift,Complex.mul_re]
    have e2 : (shift z t).im=z.im+t:=by simp [shift,Complex.mul_im]
    exact ⟨⟨e1 ▸ hz.1,by rw [e2];exact ⟨add_nonneg hz.2.1 (le_of_lt ht),by linarith [hz.2.2,(show t<Y-Y' from ht')]⟩⟩,
      by simpa only [Set.mem_ofPred_eq,e2] using add_pos_of_nonneg_of_pos hz.2.1 (show 0<t from ht)⟩
  have hT (z : ℂ) (hz : z∈Collar.strip a b Y') : Tendsto (fun t : ℝ => J (shift z t)) (𝓝[>] 0) (𝓝 (J z)) := by
    have ht : Tendsto (shift z) (𝓝[>] 0) (𝓝 z) := by
      have ha : Continuous (shift z) := by dsimp [shift];fun_prop
      simpa only [shift,ofReal_zero,zero_mul,add_zero] using ha.continuousAt.continuousWithinAt.tendsto (x:=0) (s:=Ioi 0)
    exact (hJ _ (strip_mono le_rfl le_rfl hY'.le hz)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht ((hIn z hz).mono fun _ hh => hh.1))
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro z hz w hw
  apply (le_of_tendsto ((hT z hz).sub (hT w hw)).norm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  filter_upwards [hIn z hz,hIn w hw] with t hzt hwt
  simpa only [shift,add_sub_add_right_eq_sub] using hB _ _ hzt hwt

theorem manuscript_interval_traces (high neg : Bool) {m r : ℕ} (hm : 2≤m)
    (hpar : m%2=1 ↔ high=true) (hr : 2*(r+1)<(m+2)^2-3) {a b : ℝ} (hab : a≤b)
    (hi : (0<a ∧ b<2) ∨ (-2<a ∧ b<0))
    (he : ∀ x∈Icc a b,∀ i,particleNumber (physicalPhase high) i≤m → signedHeadAvoids neg (particleNumber (physicalPhase high) i) x) :
    ∃ Y>0,∃ J : ℕ→ℂ→ℂ,(∀ j≤r+1,ContinuousOn (J j) (Collar.strip a b Y) ∧
      EqOn (J j) (iteratedDeriv j (fullEnergy (physicalPhase high) (momentumCharacter neg))) (Collar.inside a b Y)) ∧
      ∀ j≤r,(∀ x∈Ioo a b,HasDerivAt (fun v : ℝ => J j (v:ℂ)) (J (j+1) (x:ℂ)) x) ∧
      (∀ u∈Ioo a b,∀ v∈Ioo a b,(∫ w in u..v,J (j+1) (w:ℂ))=J j (v:ℂ)-J j (u:ℂ)) ∧
      ∀ Y'<Y,∃ M>0,∀ z∈Collar.strip a b Y',∀ w∈Collar.strip a b Y',‖J j z-J j w‖≤M*‖z-w‖ := by
  obtain ⟨Y,hY,J,H⟩:=manuscript_complete_energy_jets high neg hm hpar hr hab hi he
  have hf (z : ℂ) (hz : z∈openUpper) := fullEnergy_analytic (physicalPhase high) (momentumCharacter neg) z (Or.inl (show 0<z.im from hz).ne')
  refine ⟨Y,hY,J,H,?_⟩
  intro j hj
  obtain ⟨hJ,eJ⟩:=H j (by omega)
  obtain ⟨hL,eL⟩:=H (j+1) (by omega)
  exact ⟨fun _ hx => horizontal_jet_derivative hY hf hJ hL eJ eL hx,
    fun _ hu _ hv => horizontal_segment_trace hY hf hJ hL eJ eL hu hv,
    fun _ h => closed_collar_lipschitz hf hJ hL eJ eL h⟩

end
end LinIsing.UISDC.Radial.Chart
