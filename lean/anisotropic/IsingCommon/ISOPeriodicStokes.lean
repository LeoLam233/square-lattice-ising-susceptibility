import IsingCommon.ISOHolomorphicVolume
import IsingCommon.ISOObjects

/-! The cubical homotopy theorem for an actual holomorphic volume form.
Its periodic spatial faces cancel by equality of both form values and
the differentials of the graph at the two faces. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology BigOperators

def realAxisPeriod {n : ℕ} (i : Fin n) : Fin n → ℝ := Pi.single i (2*Real.pi)
def complexAxisPeriod {n : ℕ} (i : Fin n) : Fin n → ℂ := Pi.single i (2*(Real.pi:ℂ))
def timeLower (m : ℕ) : ParameterBox (m+1) := Fin.cons 0 (fun _ => -Real.pi)
def timeUpper (m : ℕ) (s : ℝ) : ParameterBox (m+1) := Fin.cons s (fun _ => Real.pi)

def spatialVolume {m : ℕ} (f : (Fin m → ℂ) → ℂ) (H : ParameterBox (m+1) → (Fin m → ℂ)) (t : ℝ) (a : Fin m → ℝ) : ℂ :=
  homotopyVolume f H (Fin.cons t a) (fun i => coordinateBasis i.succ)

theorem insert_period_faces {n : ℕ} (i : Fin (n+1)) (u : Fin n → ℝ) :
    i.insertNth Real.pi u=i.insertNth (-Real.pi) u+realAxisPeriod i := by
  funext k
  rcases eq_or_ne k i with h|h
  · subst k; simp [realAxisPeriod,Pi.add_apply]; ring
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    simp [realAxisPeriod,Pi.add_apply,Fin.succAbove_ne]

theorem shifted_homotopy_volume {m : ℕ} {f : (Fin m → ℂ) → ℂ} {H : ParameterBox (m+1) → (Fin m → ℂ)}
    (d : ParameterBox (m+1)) (u : Fin m → ℂ) (hH : ∀ z,H (z+d)=H z+u) (hf : ∀ z,f (z+u)=f z) (w : ParameterBox (m+1)) :
    homotopyVolume f H (w+d)=homotopyVolume f H w := by
  have he : (fun z => H (z+d))=(fun z => H z+u) := funext hH
  have hd : fderiv ℝ H (w+d)=fderiv ℝ H w := by rw [←fderiv_comp_add_right,he,fderiv_add_const]
  simp only [homotopyVolume,physicalRealVolume,hH,hf,hd]

theorem smooth_periodic_graph_stokes {m : ℕ} {s : ℝ} (hs : 0≤s) {f : (Fin m → ℂ) → ℂ}
    {H : ParameterBox (m+1) → (Fin m → ℂ)}
    (hH : ∀ z∈Icc (timeLower m) (timeUpper m s),ContDiffAt ℝ 2 H z)
    (hf : ∀ z∈Icc (timeLower m) (timeUpper m s),DifferentiableAt ℂ f (H z))
    (hP : ∀ i : Fin m, ∀ z,H (z+realAxisPeriod i.succ)=H z+complexAxisPeriod i)
    (hQ : ∀ i : Fin m, ∀ z,f (z+complexAxisPeriod i)=f z) :
    (∫ r in angularCube m,spatialVolume f H s r)=∫ r in angularCube m,spatialVolume f H 0 r := by
  let a := timeLower m
  let b := timeUpper m s
  have hab : a≤b := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [a,b,timeLower,timeUpper] using hs
    | succ i => simp [a,b,timeLower,timeUpper,Real.pi_nonneg]
  have hD (z : ParameterBox (m+1)) (hz : z∈Icc a b) := physical_pullback_differentiable (hf z hz) (hH z hz)
  have hc (z : ParameterBox (m+1)) (hz : z∈Icc a b) : extDeriv (homotopyVolume f H) z coordinateBasis=0 := by
    rw [physical_pullback_closed (hf z hz) (hH z hz)]; rfl
  have h := closed_form_box_boundary hab hD hc
  let V := orientedFormFace (homotopyVolume f H)
  have he (i : Fin m) (u : Fin m → ℝ) : V i.succ (i.succ.insertNth (b i.succ) u)=V i.succ (i.succ.insertNth (a i.succ) u) := by
    change orientedFormFace (homotopyVolume f H) i.succ (i.succ.insertNth Real.pi u)=orientedFormFace (homotopyVolume f H) i.succ (i.succ.insertNth (-Real.pi) u)
    rw [insert_period_faces,orientedFormFace,orientedFormFace,shifted_homotopy_volume _ _ (hP i) (hQ i)]
  let face := fun i : Fin (m+1) => Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
  have hsides (i : Fin m) :
      (∫ u in face i.succ,V i.succ (i.succ.insertNth (b i.succ) u))-(∫ u in face i.succ,V i.succ (i.succ.insertNth (a i.succ) u))=0 :=
    sub_eq_zero.mpr (setIntegral_congr_fun measurableSet_Icc (fun u _ => he i u))
  change (∑ i,((∫ u in face i,V i (i.insertNth (b i) u))-(∫ u in face i,V i (i.insertNth (a i) u))))=0 at h
  rw [Fin.sum_univ_succ] at h
  simp only [hsides,Finset.sum_const_zero,add_zero] at h
  have hface : face 0=angularCube m := by
    rw [angularCube,pi_univ_Icc]
    congr 1
  rw [hface] at h
  have htail : Fin.tail (coordinateBasis (n:=m+1))=(fun i : Fin m => coordinateBasis i.succ) := by funext i; rfl
  simpa only [V,orientedFormFace,Fin.val_zero,pow_zero,one_smul,Fin.insertNth_zero',Fin.removeNth_zero,htail,
    a,b,timeLower,timeUpper,Fin.cons_zero,spatialVolume] using sub_eq_zero.mp h

end
end LinIsing.ISO
