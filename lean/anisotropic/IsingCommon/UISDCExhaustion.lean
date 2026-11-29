import IsingCommon.UISDCComponents
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.MetricSpace.Bounded

/-! The actual minimum spectral distance and the exhaustion in lines
433–448. A minimizing pair is chosen separately for each center. -/
noncomputable section
namespace LinIsing.UISDC.Exhaustion
open Set Filter InnerProductSpace
open scoped Topology

abbrev EdgeInterval := ↥(Icc (-1:ℝ) 1)
abbrev Square := EdgeInterval × EdgeInterval
def residual (K : Coupling) (e : Square) : ℂ :=
  A K - S K*((e.1 : ℝ):ℂ) - T K*((e.2 : ℝ):ℂ)

private theorem min_exists (K : Coupling) : ∃ u : Square, ∀ e : Square, ‖residual K u‖ ≤ ‖residual K e‖ := by
  let e : EdgeInterval := ⟨0,by norm_num⟩
  have hcont : Continuous (fun e : Square => ‖residual K e‖) := by unfold residual; fun_prop
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn (Set.mem_univ (e,e) |> fun h => Set.nonempty_of_mem h) hcont.continuousOn
  exact ⟨x,fun y => hx (Set.mem_univ y)⟩

def minimizingPair (K : Coupling) : Square := (min_exists K).choose
def gap (K : Coupling) : ℝ := ‖residual K (minimizingPair K)‖
theorem gap_le (K : Coupling) (e : Square) : gap K ≤ ‖residual K e‖ := (min_exists K).choose_spec e

theorem gap_pos_iff (K : Coupling) : 0 < gap K ↔ K∉spectrum := by
  constructor
  · rintro hp ⟨a,ha,b,hb,he⟩
    let e : Square := (⟨a,ha⟩,⟨b,hb⟩)
    have hz : residual K e=0 := by unfold residual; dsimp [e]; linear_combination he
    have hg := gap_le K e
    rw [hz,norm_zero] at hg
    exact hp.not_ge hg
  · intro h
    apply norm_pos_iff.mpr
    intro he
    let u := minimizingPair K
    apply h
    refine ⟨(u.1:ℝ),u.1.2,(u.2:ℝ),u.2.2,?_⟩
    unfold residual at he
    linear_combination he

def changeBound (K L : Coupling) : ℝ := ‖A K-A L‖+‖S K-S L‖+‖T K-T L‖

private theorem pair_bound (K L : Coupling) (e : Square) :
    ‖residual K e-residual L e‖ ≤ changeBound K L := by
  have ha : ‖((e.1:ℝ):ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs]; exact abs_le.mpr e.1.2
  have hb : ‖((e.2:ℝ):ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs]; exact abs_le.mpr e.2.2
  have he : residual K e-residual L e = (A K-A L) -
      (S K-S L)*((e.1:ℝ):ℂ) - (T K-T L)*((e.2:ℝ):ℂ) := by unfold residual; ring
  rw [he]
  calc
    _ ≤ (‖A K-A L‖ + ‖(S K-S L)*((e.1:ℝ):ℂ)‖) + ‖(T K-T L)*((e.2:ℝ):ℂ)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ changeBound K L := by
      simp only [changeBound,norm_mul]
      have h₁ := mul_le_mul_of_nonneg_left ha (norm_nonneg (S K-S L))
      have h₂ := mul_le_mul_of_nonneg_left hb (norm_nonneg (T K-T L))
      linarith

private theorem gap_sub_le (K L : Coupling) : gap K-gap L ≤ changeBound K L := by
  apply le_trans (sub_le_sub_right (gap_le K (minimizingPair L)) _)
  exact (norm_sub_norm_le _ _).trans (pair_bound K L _)

theorem gap_continuous : Continuous gap := by
  apply continuous_iff_continuousAt.mpr
  intro K
  have hc : Continuous (fun L => changeBound L K) := by
    exact ((Frontier.A_continuous.sub continuous_const).norm.add
      (Frontier.S_continuous.sub continuous_const).norm).add (Frontier.T_continuous.sub continuous_const).norm
  have he : changeBound K K=0 := by simp [changeBound]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const (he.trans_lt hε)] with L hL
  rw [Real.dist_eq,abs_lt]
  have hr := gap_sub_le L K
  have hl := gap_sub_le K L
  have hsym : changeBound K L=changeBound L K := by unfold changeBound; simp only [norm_sub_rev (A K),norm_sub_rev (S K),norm_sub_rev (T K)]
  rw [hsym] at hl
  constructor <;> linarith

def potential (K : Coupling) : ℝ := ‖K.1‖^2+‖K.2‖^2+max 0 (-Real.log (gap K))

theorem potential_cont_on (D : Set Coupling) (hD : D⊆spectrumᶜ) : ContinuousOn potential D := by
  intro K h
  have hg := (gap_pos_iff K).2 (hD h)
  unfold potential
  exact (((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)).continuousAt.add
    (continuousAt_const.max ((Real.continuousAt_log hg.ne').comp gap_continuous.continuousAt).neg)).continuousWithinAt

theorem bounded_sublevel (D : Set Coupling) (c : ℝ) :
    Bornology.IsBounded {K : Coupling | K∈D ∧ potential K ≤ c} := by
  apply (Metric.isBounded_iff_subset_ball 0).2
  refine ⟨|c|+2,?_⟩
  intro K h
  have hh := h.2
  unfold potential at hh
  have hm : 0 ≤ max 0 (-Real.log (gap K)) := le_max_left _ _
  have h₁ : ‖K.1‖^2 ≤ c := by linarith [sq_nonneg ‖K.2‖]
  have h₂ : ‖K.2‖^2 ≤ c := by linarith [sq_nonneg ‖K.1‖]
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
  constructor <;> nlinarith [sq_nonneg (‖K.1‖-1),sq_nonneg (‖K.2‖-1),le_abs_self c,abs_nonneg c]

theorem compact_sublevel (D : Set Coupling) (hD : D⊆spectrumᶜ) (hfront : frontier D⊆spectrum) (c : ℝ) :
    IsCompact {K : Coupling | K∈D ∧ potential K ≤ c} := by
  apply (Metric.isCompact_iff_isClosed_bounded).2
  refine ⟨?_,bounded_sublevel D c⟩
  let floor := Real.exp (-c)
  have hfloor : 0<floor := Real.exp_pos _
  let u := fun K : Coupling => ‖K.1‖^2+‖K.2‖^2+max 0 (-Real.log (max floor (gap K)))
  have hc : Continuous u := by
    unfold u
    apply Continuous.add ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2))
    exact continuous_const.max ((continuous_const.max gap_continuous).log
      (fun _ => (lt_of_lt_of_le hfloor (le_max_left _ _)).ne')).neg
  have he : {K : Coupling | K∈D ∧ potential K≤c} =
      closure D ∩ {K | floor≤gap K} ∩ {K | u K≤c} := by
    ext K
    constructor
    · intro h
      have hpos := (gap_pos_iff K).2 (hD h.1)
      have hmax := le_max_right (0:ℝ) (-Real.log (gap K))
      have hlog : -c ≤ Real.log (gap K) := by
        have h' := h.2
        unfold potential at h'
        linarith [sq_nonneg ‖K.1‖,sq_nonneg ‖K.2‖]
      have hf : floor ≤ gap K := (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hpos)
      refine ⟨⟨subset_closure h.1,hf⟩,?_⟩
      change u K≤c
      simpa only [u,potential,max_eq_right hf] using h.2
    · rintro ⟨⟨hcl,hg⟩,hu⟩
      change floor≤gap K at hg
      change u K≤c at hu
      have hexc := (gap_pos_iff K).1 (hfloor.trans_le hg)
      have hm : K∈D := by
        by_contra hn
        exact hexc (hfront ⟨hcl,fun hi => hn (interior_subset hi)⟩)
      exact ⟨hm,by simpa only [u,potential,max_eq_right hg] using hu⟩
  rw [he]
  exact (isClosed_closure.inter (isClosed_le continuous_const gap_continuous)).inter (isClosed_le hc continuous_const)

def affineLine (K v : Coupling) (ζ : ℂ) : Coupling := K + ζ • v

def tangentPolynomial (K v : Coupling) (ζ : ℂ) : ℂ :=
  ((‖K.1‖^2+‖K.2‖^2:ℝ):ℂ) +
    2*(starRingEnd ℂ K.1)*(ζ*v.1) + 2*(starRingEnd ℂ K.2)*(ζ*v.2)

private theorem sq_norm_add (x t : ℂ) :
    ‖x+t‖^2 = ‖x‖^2 + (2*(starRingEnd ℂ x)*t).re + ‖t‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,(show (2:ℂ).re=(2:ℝ) from rfl), (show (2:ℂ).im=0 from rfl),
    zero_mul,sub_zero]
  ring

theorem tangent_minorant (K v : Coupling) (ζ : ℂ) : (tangentPolynomial K v ζ).re ≤
    ‖(affineLine K v ζ).1‖^2+‖(affineLine K v ζ).2‖^2 := by
  unfold tangentPolynomial
  change _ ≤ ‖K.1+ζ*v.1‖^2+‖K.2+ζ*v.2‖^2
  rw [sq_norm_add,sq_norm_add]
  simp only [Complex.add_re,Complex.ofReal_re]
  linarith [sq_nonneg ‖ζ*v.1‖,sq_nonneg ‖ζ*v.2‖]

private theorem analytic_residual (K v : Coupling) (e : Square) (q : ℂ) :
    AnalyticAt ℂ (fun ζ => residual (affineLine K v ζ) e) q := by
  unfold residual affineLine A S T z w
  change AnalyticAt ℂ (fun ζ : ℂ => Complex.cosh (2*(K.1+ζ*v.1)) * Complex.cosh (2*(K.2+ζ*v.2)) -
    Complex.sinh (2*(K.1+ζ*v.1))*((e.1:ℝ):ℂ) - Complex.sinh (2*(K.2+ζ*v.2))*((e.2:ℝ):ℂ)) q
  fun_prop

private theorem choose_harmonic_minorant (D : Set Coupling) (hD : D⊆spectrumᶜ) (K v : Coupling) (hr : 0<r)
    (hdisk : ∀ ζ : ℂ, ‖ζ‖≤r → affineLine K v ζ∈D) :
    ∃ H : ℂ → ℝ, HarmonicOnNhd H (Metric.closedBall 0 |r|) ∧ H 0=potential K ∧
      ∀ ζ ∈ Metric.closedBall (0:ℂ) |r|, H ζ ≤ potential (affineLine K v ζ) := by
  let P := fun ζ => (tangentPolynomial K v ζ).re
  have harmonicP : HarmonicOnNhd P (Metric.closedBall (0:ℂ) |r|) := by
    intro ζ _
    apply AnalyticAt.harmonicAt_re
    unfold tangentPolynomial
    fun_prop
  have zeroP : P 0 = ‖K.1‖^2+‖K.2‖^2 := by
    simp only [P,tangentPolynomial,zero_mul,mul_zero,add_zero,Complex.ofReal_re]
  by_cases hb : -Real.log (gap K)≤0
  · refine ⟨P,harmonicP,?_,?_⟩
    · simpa only [potential,max_eq_left hb,add_zero] using zeroP
    · intro ζ _
      exact (tangent_minorant K v ζ).trans (le_add_of_nonneg_right (le_max_left _ _))
  · let e := minimizingPair K
    let U := fun ζ => Real.log ‖residual (affineLine K v ζ) e‖
    have hg ζ (hz : ζ ∈ Metric.closedBall (0:ℂ) |r|) :
        0<gap (affineLine K v ζ) := by
      apply (gap_pos_iff _).2
      apply hD
      apply hdisk
      simpa [Metric.mem_closedBall,abs_of_pos hr] using hz
    have hu : HarmonicOnNhd U (Metric.closedBall 0 |r|) := fun ζ hz =>
      (analytic_residual K v e ζ).harmonicAt_log_norm
        (norm_pos_iff.mp ((hg ζ hz).trans_le (gap_le _ _)))
    refine ⟨P-U,fun ζ hz => (harmonicP ζ hz).sub (hu ζ hz),?_,?_⟩
    · have hh : 0 ≤ -Real.log (gap K) := le_of_not_ge hb
      change P 0-U 0=potential K
      rw [zeroP,potential,max_eq_right hh]
      simp only [U,affineLine,zero_smul,add_zero,e,gap,sub_eq_add_neg]
    · intro ζ hz
      have he := Real.log_le_log (hg ζ hz) (gap_le _ e)
      have hb' := le_max_right (0:ℝ) (-Real.log (gap (affineLine K v ζ)))
      have hp' := tangent_minorant K v ζ
      change (tangentPolynomial K v ζ).re - Real.log ‖residual (affineLine K v ζ) e‖ ≤ _
      unfold potential
      linarith

theorem line_submean (D : Set Coupling) (hD : D⊆spectrumᶜ) (K v : Coupling) {r : ℝ} (hr : 0<r)
    (hdisk : ∀ ζ : ℂ, ‖ζ‖≤r → affineLine K v ζ∈D) :
    potential K ≤ (∫ θ in (0:ℝ)..(2*Real.pi), potential (affineLine K v (circleValue r θ)))/(2*Real.pi) := by
  obtain ⟨H,hH,h0,hmin⟩ := choose_harmonic_minorant D hD K v hr hdisk
  have hc : ContinuousOn (fun ζ => potential (affineLine K v ζ)) (Metric.closedBall (0:ℂ) |r|) := by
    apply (potential_cont_on D hD).comp
    · unfold affineLine; fun_prop
    · intro ζ hz
      exact hdisk ζ (by simpa [Metric.mem_closedBall,abs_of_pos hr] using hz)
  have hmono := Real.circleAverage_mono
    (hH.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable'
    (hc.mono Metric.sphere_subset_closedBall).circleIntegrable'
    (fun ζ hz => hmin ζ (Metric.sphere_subset_closedBall hz))
  rw [hH.circleAverage_eq,h0] at hmono
  simpa only [Real.circleAverage, circleMap,zero_add,circleValue,smul_eq_mul,div_eq_inv_mul] using hmono

theorem physical_pseudoconvex (phase : Phase) : Targets.Pseudoconvex (phaseDomain phase) := by
  have data : (∃ x y : ℝ, realPhase phase x y) := by
    cases phase with
    | high =>
      refine ⟨Real.arsinh (1/2)/2,Real.arsinh (1/2)/2,?_⟩
      have h := Real.arsinh_pos_iff.mpr (show 0<(1/2:ℝ) by norm_num)
      simp only [realPhase,show 2*(Real.arsinh (1/2)/2)=Real.arsinh (1/2) by ring,Real.sinh_arsinh]
      exact ⟨half_pos h,half_pos h,by norm_num,by norm_num⟩
    | low =>
      refine ⟨1,1,by constructor <;> norm_num [realPhase]; nlinarith [Real.self_le_sinh_iff.mpr (show (0:ℝ)≤2 by norm_num)]⟩
  obtain ⟨x,y,hxy⟩ := data
  have hs : phaseDomain phase ⊆ spectrumᶜ := by
    rw [Components.physical_component phase hxy]
    exact connectedComponentIn_subset _ _
  have hf : frontier (phaseDomain phase) ⊆ spectrum := by
    cases phase
    · exact fun _ => Components.high_frontier_spectral
    · exact fun _ => Components.low_frontier_spectral
  exact ⟨potential,potential_cont_on _ hs,fun K _ v r hr h => line_submean _ hs K v hr h,
    compact_sublevel _ hs hf⟩

theorem coupling_domains : Targets.couplingDomainsTarget :=
  ⟨DomainTopology.high_open,DomainTopology.low_open,
    fun phase _ _ h => Components.physical_component phase h,
    DomainTopology.high_contractible,DomainTopology.low_contractible,
    physical_pseudoconvex .high,physical_pseudoconvex .low,physical_moduli⟩

end LinIsing.UISDC.Exhaustion
