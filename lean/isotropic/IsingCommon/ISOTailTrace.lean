import IsingCommon.ISOTailSiteTerms

/-! The physical high-particle tail may be differentiated term by term
on the upper collar. The shell and particle majorant extends its derivatives
continuously to the closed interval, including unrestricted upper approaches
to both endpoints. -/
namespace LinIsing.ISO
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem iterated_deriv_normal_sum {ι : Type*} {U : Set ℂ} {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {M : ι → ℝ} {j : ℕ}
    (hU : IsOpen U) (hA : ∀ i, AnalyticOnNhd ℂ (F i) U) (hM : Summable M)
    (h0 : EqOn (fun z => ∑' i,F i z) f U)
    (hbound : ∀ m≤j, ∀ i z, z∈U → ‖iteratedDeriv m (F i) z‖≤M i) :
    ∀ m≤j, EqOn (fun z => ∑' i,iteratedDeriv m (F i) z) (iteratedDeriv m f) U := by
  intro m
  induction m with
  | zero => intro _; simpa only [iteratedDeriv_zero] using h0
  | succ m ih =>
    intro hm z hz
    have hdiff (i : ι) : DifferentiableOn ℂ (iteratedDeriv m (F i)) U := by
      intro z hz; rw [iteratedDeriv_eq_iterate]; exact ((hA i z hz).iterated_deriv m).differentiableAt.differentiableWithinAt
    have hs := Complex.hasSum_deriv_of_summable_norm hM hdiff hU (hbound m (by omega)) hz
    have he : (fun w => ∑' i,iteratedDeriv m (F i) w) =ᶠ[𝓝 z] iteratedDeriv m f :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun _ hw => ih (by omega) hw)
    simpa only [iteratedDeriv_succ] using hs.tsum_eq.trans he.deriv_eq

def upperStrip (a b H : ℝ) : Set ℂ := {z | a<z.re ∧ z.re<b ∧ 0<z.im ∧ z.im<H}

theorem upperStrip_open (a b H : ℝ) : IsOpen (upperStrip a b H) :=
  (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re continuous_const).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))

theorem upperStrip_in_collar {a b H : ℝ} {z : ℂ} (hz : z∈upperStrip a b H) : z∈collar a b H :=
  ⟨⟨hz.1.le,hz.2.1.le⟩,⟨hz.2.2.1.le,hz.2.2.2.le⟩⟩

theorem unrestricted_collar_trace {a₀ b₀ a b H : ℝ} (ha : a₀<a) (hb : b<b₀) (hH : 0<H)
    {G f : ℂ → ℂ} {m : ℕ} (hG : ContinuousOn G (collar a₀ b₀ H))
    (he : EqOn G (iteratedDeriv m f) (upperStrip a₀ b₀ H)) :
    continuousTailTrace f a b (H/2) m := by
  have hs : collar a b (H/2) ⊆ collar a₀ b₀ H := fun z hz =>
    ⟨⟨ha.le.trans hz.1.1,hz.1.2.trans hb.le⟩,⟨hz.2.1,hz.2.2.trans (half_le_self hH.le)⟩⟩
  refine ⟨G,hG.mono hs,?_,?_⟩
  · intro z hz
    exact he ⟨ha.trans_le hz.1.1.1,hz.1.1.2.trans_lt hb,hz.2,hz.1.2.2.trans_lt (half_lt_self hH)⟩
  intro x hx
  let z : ℂ := x
  have hx₀ : a₀<z.re := ha.trans_le hx.1
  have hx₁ : z.re<b₀ := hx.2.trans_lt hb
  have hxy : z.im<H := by simpa [z] using hH
  have hZ : z∈collar a₀ b₀ H := ⟨⟨hx₀.le,hx₁.le⟩,⟨by simp [z],hxy.le⟩⟩
  have ht : ∀ᶠ w in 𝓝[openUpper] z,w∈upperStrip a₀ b₀ H := by
    have hN : {w : ℂ | a₀<w.re ∧ w.re<b₀ ∧ w.im<H}∈𝓝 z :=
      ((isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re continuous_const).inter
        (isOpen_lt continuous_im continuous_const))).mem_nhds ⟨hx₀,hx₁,hxy⟩
    filter_upwards [self_mem_nhdsWithin (s:=openUpper),mem_nhdsWithin_of_mem_nhds hN] with w hw hb'
    exact ⟨hb'.1,hb'.2.1,hw,hb'.2.2⟩
  have hf : 𝓝[openUpper] z≤𝓝[collar a₀ b₀ H] z := le_inf nhdsWithin_le_nhds
    (Filter.le_principal_iff.mpr (ht.mono fun _ h => upperStrip_in_collar h))
  exact (((hG z hZ).tendsto.mono_left hf).congr' (ht.mono fun _ h => he h))

theorem physical_site_tail : SiteTailContract := by
  intro a b ha _ hb j
  let a₀ := a/2
  let b₀ := (b+2)/2
  have ha₀ : 0<a₀ := half_pos ha
  have hxa : a₀<a := half_lt_self ha
  have hb₀ : b₀<2 := by dsimp [b₀]; linarith
  have hxb : b<b₀ := by dsimp [b₀]; linarith
  obtain ⟨H,hH,hAll⟩ := all_tail_site_jet_bounds ha₀ hb₀
  obtain ⟨D,hD,hjets,hdom⟩ := hAll j
  refine ⟨H/2,D,half_pos hH,hD,?_,?_⟩
  · intro x hx y hy
    exact hjets x ⟨hxa.le.trans hx.1,hx.2.trans hxb.le⟩ y ⟨hy.1,hy.2.trans (half_le_self hH.le)⟩
  intro p σ m hm
  let U := upperStrip a₀ b₀ H
  let K := 2*j+4
  let F := orderedTailTerm p σ K
  let T := extendedTailSiteJet p σ K
  let M := tailLatticeMajorant p D
  have hM : Summable M := tail_lattice_majorant_summable p hD.le
  have hu {z : ℂ} (hz : z∈U) : z∈openUpper := hz.2.2.1
  have hsl : U⊆slitEnergySet := fun z hz => Or.inl (show 0<z.im from hu hz).ne'
  have hA (i : ℕ × Site) : AnalyticOnNhd ℂ (F i) U := (analytic_orderedTailTerm p σ K i).mono hsl
  have hsite (l : ℕ) (i : ℕ × Site) (z : ℂ) (hz : z∈U) : T l i z=iteratedDeriv l (F i) z :=
    extended_tail_site_on_upper p σ K l i (hu hz)
  have hsum := iterated_deriv_normal_sum (j:=j) (upperStrip_open a₀ b₀ H) hA hM
    (fun z hz => ordered_physical_tail_sum p σ K (hsl hz))
    (fun l hl i z hz => (hsite l i z hz).symm ▸ hdom p σ l hl i z (upperStrip_in_collar hz))
  have hcon : ContinuousOn (fun z => ∑' i,T m i z) (collar a₀ b₀ H) :=
    continuousOn_tsum (fun i => extended_tail_site_continuous ha₀ hb₀ p σ K m i) hM (hdom p σ m hm)
  apply unrestricted_collar_trace hxa hxb hH hcon
  intro z hz
  exact (tsum_congr (fun i => hsite m i z hz)).trans (hsum m hm hz)

end
end LinIsing.ISO
