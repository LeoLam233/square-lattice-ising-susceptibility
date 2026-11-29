import IsingCommon.ISOProfileHomotopy
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The two corners and all their translates, including the slanted
hyperplanes of the last signed angle, have measure zero in the original
independent Haar coordinates. Off that union the smooth and original
pullbacks coincide on an entire neighbourhood for small enough width. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology BigOperators

def cornerDistance (x r : ℝ) : ℝ :=
  min (abs (principalAngle r-endpointAngle x)) (abs (-principalAngle r-endpointAngle x))

theorem cornerDistance_continuous (x : ℝ) : Continuous (cornerDistance x) := by
  let p := 2*Real.pi
  let _ : Fact (0<p) := ⟨Real.two_pi_pos⟩
  let g := fun r : ℝ => min (abs (r-endpointAngle x)) (abs (-r-endpointAngle x))
  have hp : -Real.pi+p=Real.pi := by dsimp [p]; ring
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hc : Continuous (AddCircle.liftIoc p (-Real.pi) g) :=
    AddCircle.liftIoc_continuous (by rw [hp]; dsimp [g]; rw [neg_neg,min_comm]) hg.continuousOn
  exact hc.comp (AddCircle.continuous_mk' p)

theorem profiles_agree_off_walls {x δ r : ℝ} (hδ : 0<δ) (hr : δ<cornerDistance x r) :
    smoothPeriodicProfile x δ =ᶠ[𝓝 r] periodicContourProfile x := by
  filter_upwards [(cornerDistance_continuous x).continuousAt (Ioi_mem_nhds hr)] with t ht
  exact smoothContourProfile_exact hδ (le_of_lt (ht.trans_le (min_le_left _ _))) (le_of_lt (ht.trans_le (min_le_right _ _)))

theorem raw_section_angle_continuous {m : ℕ} (σ : Sign) (i : Fin (m+1)) :
    Continuous (fun w : ParameterBox (m+1) => constrainedAngles σ (Fin.tail w) i) := by
  cases i using Fin.lastCases with
  | cast i => simp only [constrainedAngles,Fin.snoc_castSucc,Fin.tail]; fun_prop
  | last => simp only [constrainedAngles,Fin.snoc_last,Fin.tail]; fun_prop

theorem graph_agrees_off_walls {m : ℕ} {σ : Sign} {x δ : ℝ} {w : ParameterBox (m+1)} (hδ : 0<δ)
    (hw : ∀ i,δ<cornerDistance x (constrainedAngles σ (Fin.tail w) i)) :
    profileHomotopy σ (smoothPeriodicProfile x δ) =ᶠ[𝓝 w] profileHomotopy σ (periodicContourProfile x) := by
  have hi (i : Fin (m+1)) := (profiles_agree_off_walls hδ (hw i)).comp_tendsto (raw_section_angle_continuous σ i).continuousAt
  filter_upwards [Filter.eventually_all.mpr hi] with u hu
  have h (i : Fin (m+1)) : smoothPeriodicProfile x δ (constrainedAngles σ (Fin.tail u) i)=periodicContourProfile x (constrainedAngles σ (Fin.tail u) i) := hu i
  have hm : profileMean σ (smoothPeriodicProfile x δ) (Fin.tail u)=profileMean σ (periodicContourProfile x) (Fin.tail u) := by
    unfold profileMean; simp only [h]
  funext i
  have hi' : smoothPeriodicProfile x δ (u i.succ)=periodicContourProfile x (u i.succ) := by
    simpa only [constrainedAngles,Fin.snoc_castSucc,Fin.tail] using h i.castSucc
  simp only [profileHomotopy,hm,hi']

theorem sum_level_null {m : ℕ} (hm : 0<m) (c : ℝ) :
    volume {a : Fin m → ℝ | (∑ i,a i)=c}=0 := by
  let j : Fin m := ⟨0,hm⟩
  let L : (Fin m → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin m, LinearMap.proj i
  have hL (a : Fin m → ℝ) : L a=∑ i,a i := by simp [L]
  let S : AffineSubspace ℝ (Fin m → ℝ) := AffineSubspace.mk' (Pi.single j c : Fin m → ℝ) L.ker
  have he (a : Fin m → ℝ) : a∈S ↔ (∑ i,a i)=c := by
    change a∈AffineSubspace.mk' (Pi.single j c : Fin m → ℝ) L.ker ↔ _
    rw [AffineSubspace.mem_mk',LinearMap.mem_ker,vsub_eq_sub,map_sub,hL,hL]
    simp [sub_eq_zero]
  have hproper : S≠⊤ := by
    intro h
    have hbad := (he (Pi.single j (c+1))).mp (by rw [h]; trivial)
    simp at hbad
  have hs : {a : Fin m → ℝ | (∑ i,a i)=c}=(S:Set (Fin m → ℝ)) := Set.ext (fun a => (he a).symm)
  rw [hs]; exact Measure.addHaar_affineSubspace volume S hproper

theorem section_angle_ae_ne {m : ℕ} (hm : 0<m) (σ : Sign) (i : Fin (m+1)) (c : ℝ) :
    ∀ᵐ a : Fin m → ℝ, constrainedAngles σ a i≠c := by
  cases i using Fin.lastCases with
  | cast i =>
    simpa only [MeasureTheory.volume_pi,constrainedAngles,Fin.snoc_castSucc] using Measure.ae_eval_ne (fun _ : Fin m => (volume : Measure ℝ)) i c
  | last =>
    have ha : ∀ᵐ a : Fin m → ℝ, (∑ i,a i)≠signAngle σ-c := compl_mem_ae_iff.mpr (sum_level_null hm _)
    filter_upwards [ha] with a ha
    simp only [constrainedAngles,Fin.snoc_last]
    intro hh; apply ha; linarith

theorem all_section_angles_ae_off_walls {m : ℕ} (hm : 0<m) (σ : Sign) (x : ℝ) :
    ∀ᵐ a : Fin m → ℝ, ∀ i,0<cornerDistance x (constrainedAngles σ a i) := by
  apply ae_all_iff.mpr
  intro i
  have hplus (k : ℤ) := section_angle_ae_ne hm σ i (endpointAngle x+(k:ℝ)*(2*Real.pi))
  have hminus (k : ℤ) := section_angle_ae_ne hm σ i (-endpointAngle x+(k:ℝ)*(2*Real.pi))
  filter_upwards [ae_all_iff.mpr hplus,ae_all_iff.mpr hminus] with a ha hb
  obtain ⟨k,hk⟩ := principalAngle_shift (constrainedAngles σ a i)
  simp only [cornerDistance,lt_min_iff,abs_pos,ne_eq]
  constructor
  · intro h; apply ha k; linarith
  · intro h; apply hb k; linarith

theorem volume_approximation_ae_eventually {m : ℕ} (hm : 0<m) (σ : Sign) (x t : ℝ) (f : (Fin m → ℂ) → ℂ) :
    ∀ᵐ a : Fin m → ℝ, ∀ᶠ δ in 𝓝[>] 0,
      spatialVolume f (profileHomotopy σ (smoothPeriodicProfile x δ)) t a=
      spatialVolume f (profileHomotopy σ (periodicContourProfile x)) t a := by
  filter_upwards [all_section_angles_ae_off_walls hm σ x] with a ha
  have hi (i : Fin (m+1)) : ∀ᶠ δ in 𝓝[>] (0:ℝ),δ<cornerDistance x (constrainedAngles σ a i) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (ha i))
  filter_upwards [self_mem_nhdsWithin,Filter.eventually_all.mpr hi] with δ hδ h
  have he := graph_agrees_off_walls (w:=Fin.cons t a) (σ:=σ) (x:=x) hδ (by simpa only [Fin.tail_cons] using h)
  simp only [spatialVolume,homotopyVolume,he.eq_of_nhds,he.fderiv_eq]

end
end LinIsing.ISO
