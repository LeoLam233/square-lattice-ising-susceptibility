import IsingCommon.UISDCLocalNegativeTargets
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Manuscript 2573–2613. The derivative order is selected from the
unique real root of G_j(n) in its prescribed window and integer rounding.
The inputs and exact retained source ranges are in the worker inventory. -/
namespace BoundaryJets.NegativeEdge
noncomputable section
open Filter Set
open scoped Topology
set_option maxHeartbeats 1800000

def manuscriptSaddle (c x j : ℝ) : ℝ :=
  2*j/x-x*Real.log (j-(x^2-1)/2)+2*c*x

def saddleTrial (c a x : ℝ) : ℝ :=
  x^2*(Real.log x+Real.log (Real.log x)/2-c+a)

theorem hasDerivAt_manuscriptSaddle_order (c x j : ℝ)
    (hj : j-(x^2-1)/2≠0) :
    HasDerivAt (manuscriptSaddle c x) (2/x-x/(j-(x^2-1)/2)) j := by
  convert (((hasDerivAt_id j).const_mul 2).div_const x).sub
    ((((hasDerivAt_id j).sub_const ((x^2-1)/2)).log hj).const_mul x) |>.add_const (2*c*x) using 1
  · rfl
  · simp only [id_eq]
    ring

theorem manuscriptSaddle_order_derivative_bounds (x j : ℝ) (hx : 0<x) (hj : 2*x^2≤j) :
    0<j-(x^2-1)/2 ∧
      1/x≤2/x-x/(j-(x^2-1)/2) ∧
      2/x-x/(j-(x^2-1)/2)≤2/x := by
  have hden : x^2≤j-(x^2-1)/2 := by nlinarith [sq_nonneg x]
  have hdenp := (pow_pos hx 2).trans_le hden
  have hfrac : x/(j-(x^2-1)/2)≤1/x := by
    calc
      _≤x/x^2 := div_le_div_of_nonneg_left hx.le (pow_pos hx 2) hden
      _=_ := by field_simp
  refine ⟨hdenp,?_,?_⟩
  · have he : 2/x=2*(1/x) := by ring
    rw [he]
    linarith
  · have hp : 0≤x/(j-(x^2-1)/2) := by positivity
    linarith

theorem saddleTrial_normalized_argument (c a : ℝ) :
    Tendsto (fun n : ℕ =>
      (saddleTrial c a n-((n : ℝ)^2-1)/2)/((n : ℝ)^2*Real.log n)) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hn
  have hli := tendsto_inv_atTop_zero.comp hl
  have hni := tendsto_inv_atTop_zero.comp hn
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log n)/Real.log n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have ht : Tendsto (fun n : ℕ => 1+(Real.log (Real.log n)/Real.log n)/2+
      (-c+a-1/2)*(Real.log n)⁻¹+(n : ℝ)⁻¹^2*(Real.log n)⁻¹/2) atTop (𝓝 1) := by
    simpa only [zero_div,mul_zero,zero_pow,add_zero,zero_add,Function.comp_def] using
      ((hll.div_const 2).const_add 1 |>.add (hli.const_mul (-c+a-1/2))).add
        ((hni.pow 2).mul hli |>.div_const 2)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
  have hn0 : (0 : ℝ)<n := by positivity
  have hlog : 0<Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  dsimp only [saddleTrial]
  field_simp
  ring

theorem saddleTrial_normalized_saddle (c a : ℝ) :
    Tendsto (fun n : ℕ => manuscriptSaddle c n (saddleTrial c a n)/(n : ℝ)) atTop (𝓝 (2*a)) := by
  have harg := saddleTrial_normalized_argument c a
  have hlog := Real.continuousAt_log (by norm_num : (1 : ℝ)≠0) |>.tendsto.comp harg
  have ht : Tendsto (fun n : ℕ => 2*a-Real.log
      ((saddleTrial c a n-((n : ℝ)^2-1)/2)/((n : ℝ)^2*Real.log n)))
      atTop (𝓝 (2*a-Real.log 1)) := tendsto_const_nhds.sub hlog
  simp only [Real.log_one,sub_zero] at ht
  apply (ht : Tendsto (fun n : ℕ => 2*a-Real.log
    ((saddleTrial c a n-((n : ℝ)^2-1)/2)/((n : ℝ)^2*Real.log n))) atTop (𝓝 (2*a))).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ),harg.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ)<1))] with n hn2 hargp
  have hn0 : (0 : ℝ)<n := by positivity
  have hlogp : 0<Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hden : 0<(n : ℝ)^2*Real.log n := by positivity
  have hp : 0<saddleTrial c a n-((n : ℝ)^2-1)/2 := ((div_pos_iff.mp hargp).resolve_right (by
    intro h
    exact (not_lt_of_ge hden.le) h.2)).1
  rw [Real.log_div hp.ne' hden.ne',Real.log_mul (pow_pos hn0 2).ne' hlogp.ne',Real.log_pow]
  dsimp only [manuscriptSaddle,saddleTrial]
  push_cast
  field_simp
  ring

theorem saddleTrial_eventually_large (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, 1≤(n : ℝ) ∧ 2*(n : ℝ)^2+1≤saddleTrial c (-1) n := by
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),hl.eventually_ge_atTop (|c|+4)] with n hn hln
  change |c|+4≤Real.log (n : ℝ) at hln
  have hnR : (1 : ℝ)≤n := by exact_mod_cast hn
  have hll : 0≤Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith [abs_nonneg c])
  have hy : 3≤Real.log (n : ℝ)+Real.log (Real.log (n : ℝ))/2-c-1 := by
    linarith [le_abs_self c]
  refine ⟨hnR,?_⟩
  dsimp only [saddleTrial]
  have hh := mul_le_mul_of_nonneg_left hy (sq_nonneg (n : ℝ))
  nlinarith

def IsManuscriptSaddleRoot (c : ℝ) (n : ℕ) (r : ℝ) : Prop :=
  r∈Icc (saddleTrial c (-1) n) (saddleTrial c 1 n) ∧ manuscriptSaddle c n r=0

theorem eventually_exists_unique_saddle_root (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃! r : ℝ,IsManuscriptSaddleRoot c n r := by
  have hlow := (saddleTrial_normalized_saddle c (-1)).eventually_lt_const
    (by norm_num : 2*(-1 : ℝ)<0)
  have hhigh := (saddleTrial_normalized_saddle c 1).eventually
    (eventually_gt_nhds (by norm_num : (0 : ℝ)<2*1))
  filter_upwards [saddleTrial_eventually_large c,hlow,hhigh] with n hn hl hh
  have hn0 : (0 : ℝ)<n := by linarith [hn.1]
  have hlG : manuscriptSaddle c n (saddleTrial c (-1) n)<0 := by
    simpa using (div_lt_iff₀ hn0).mp hl
  have hhG : 0<manuscriptSaddle c n (saddleTrial c 1 n) := by
    simpa using (lt_div_iff₀ hn0).mp hh
  have hLH : saddleTrial c (-1) n≤saddleTrial c 1 n := by
    dsimp only [saddleTrial]
    nlinarith [sq_nonneg (n : ℝ)]
  have hd (j : ℝ) (hj : j∈Icc (saddleTrial c (-1) n) (saddleTrial c 1 n)) :
      HasDerivAt (manuscriptSaddle c n) (2/(n : ℝ)-(n : ℝ)/(j-((n : ℝ)^2-1)/2)) j := by
    apply hasDerivAt_manuscriptSaddle_order
    exact (manuscriptSaddle_order_derivative_bounds n j hn0 (by linarith [hj.1,hn.2])).1.ne'
  have hc : ContinuousOn (manuscriptSaddle c n)
      (Icc (saddleTrial c (-1) n) (saddleTrial c 1 n)) :=
    fun j hj => (hd j hj).continuousAt.continuousWithinAt
  have hm : StrictMonoOn (manuscriptSaddle c n)
      (Icc (saddleTrial c (-1) n) (saddleTrial c 1 n)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    intro j hj
    have hj' := interior_subset hj
    rw [(hd j hj').deriv]
    exact (one_div_pos.mpr hn0).trans_le
      (manuscriptSaddle_order_derivative_bounds n j hn0 (by linarith [hj'.1,hn.2])).2.1
  obtain ⟨r,hr,hzero⟩ := intermediate_value_Icc hLH hc ⟨hlG.le,hhG.le⟩
  refine ⟨r,⟨hr,hzero⟩,?_⟩
  intro t ht
  exact hm.injOn ht.1 hr (ht.2.trans hzero.symm)

def realSaddleRoot (c : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if h : ∃r : ℝ,IsManuscriptSaddleRoot c n r then Classical.choose h else 0

def nearestSaddleOrder (c : ℝ) (n : ℕ) : ℕ :=
  (round (realSaddleRoot c n)).toNat

theorem realSaddleRoot_eventually (c : ℝ) :
    ∀ᶠ n : ℕ in atTop,IsManuscriptSaddleRoot c n (realSaddleRoot c n) ∧
      ∀r : ℝ,IsManuscriptSaddleRoot c n r → r=realSaddleRoot c n := by
  filter_upwards [eventually_exists_unique_saddle_root c] with n hn
  have hex := hn.exists
  have hp : IsManuscriptSaddleRoot c n (realSaddleRoot c n) := by
    rw [realSaddleRoot,dite_eq_left hex]
    exact Classical.choose_spec hex
  exact ⟨hp,fun r hr => hn.unique hr hp⟩

theorem nearestSaddleOrder_eventually (c : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      IsManuscriptSaddleRoot c n (realSaddleRoot c n) ∧
      |(nearestSaddleOrder c n : ℝ)-realSaddleRoot c n|≤1/2 ∧
      |manuscriptSaddle c n (nearestSaddleOrder c n)|≤1/(n : ℝ) ∧
      n≤nearestSaddleOrder c n := by
  filter_upwards [realSaddleRoot_eventually c,saddleTrial_eventually_large c] with n hn hs
  let r := realSaddleRoot c n
  let j := nearestSaddleOrder c n
  have hn0 : (0 : ℝ)<n := by linarith [hs.1]
  have hr : 2*(n : ℝ)^2+1≤r := hs.2.trans hn.1.1.1
  have hroundp : (0 : ℝ)≤(round r : ℤ) := by
    have hh := sub_half_lt_round r
    nlinarith [sq_nonneg (n : ℝ)]
  have hround : (0 : ℤ)≤round r := by exact_mod_cast hroundp
  have hcast : (j : ℝ)=(round r : ℝ) := by
    dsimp only [j,nearestSaddleOrder,r]
    exact_mod_cast Int.toNat_of_nonneg hround
  have hdist : |(j : ℝ)-r|≤1/2 := by
    rw [hcast,abs_sub_comm]
    exact abs_sub_round r
  have hjint : (j : ℝ)∈Icc (saddleTrial c (-1) n-1) (saddleTrial c 1 n+1) := by
    have hab := abs_le.mp hdist
    constructor <;> linarith [hn.1.1.1,hn.1.1.2]
  have hrint : r∈Icc (saddleTrial c (-1) n-1) (saddleTrial c 1 n+1) :=
    ⟨by linarith [hn.1.1.1],by linarith [hn.1.1.2]⟩
  have hderiv (y : ℝ) (hy : y∈Icc (saddleTrial c (-1) n-1) (saddleTrial c 1 n+1)) :=
    manuscriptSaddle_order_derivative_bounds n y hn0 (by linarith [hs.2,hy.1])
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := manuscriptSaddle c n)
    (f' := fun y : ℝ => 2/(n : ℝ)-(n : ℝ)/(y-((n : ℝ)^2-1)/2))
    (fun y hy => (hasDerivAt_manuscriptSaddle_order c n y (hderiv y hy).1.ne').hasDerivWithinAt)
    (fun y hy => by
      rw [Real.norm_eq_abs,abs_of_nonneg ((by positivity : (0 : ℝ)≤1/(n : ℝ)).trans (hderiv y hy).2.1)]
      exact (hderiv y hy).2.2)
    (convex_Icc (saddleTrial c (-1) n-1) (saddleTrial c 1 n+1)) hrint hjint
  rw [hn.1.2,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at hm
  have hbalance : |manuscriptSaddle c n j|≤1/(n : ℝ) := by
    calc
      _≤(2/(n : ℝ))*|(j : ℝ)-r| := hm
      _≤(2/(n : ℝ))*(1/2) := mul_le_mul_of_nonneg_left hdist (by positivity)
      _=_ := by ring
  refine ⟨hn.1,hdist,hbalance,?_⟩
  have hj : (n : ℝ)≤j := by
    have hh := (abs_le.mp hdist).1
    nlinarith [hs.1]
  exact_mod_cast hj

theorem nearestSaddleOrder_tendsto (c : ℝ) : Tendsto (nearestSaddleOrder c) atTop atTop :=
  tendsto_atTop_mono' _ ((nearestSaddleOrder_eventually c).mono fun _ h => h.2.2.2) tendsto_id

theorem realSaddleRoot_normalized_argument (c : ℝ) :
    Tendsto (fun n : ℕ =>
      (realSaddleRoot c n-((n : ℝ)^2-1)/2)/((n : ℝ)^2*Real.log n)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (saddleTrial_normalized_argument c (-1)) (saddleTrial_normalized_argument c 1)
  · filter_upwards [realSaddleRoot_eventually c,eventually_ge_atTop (2 : ℕ)] with n hn hn2
    exact div_le_div_of_nonneg_right (sub_le_sub_right hn.1.1.1 _)
      (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))))
  · filter_upwards [realSaddleRoot_eventually c,eventually_ge_atTop (2 : ℕ)] with n hn hn2
    exact div_le_div_of_nonneg_right (sub_le_sub_right hn.1.1.2 _)
      (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))))

theorem realSaddleRoot_precise_location (c : ℝ) :
    Tendsto (fun n : ℕ => realSaddleRoot c n/(n : ℝ)^2-Real.log n-
      Real.log (Real.log n)/2+c) atTop (𝓝 0) := by
  have harg := realSaddleRoot_normalized_argument c
  have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ)≠0)).tendsto.comp harg
  have ht := hlog.div_const 2
  simp only [Real.log_one,zero_div] at ht
  apply ht.congr'
  filter_upwards [realSaddleRoot_eventually c,eventually_ge_atTop (2 : ℕ),
    harg.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ)<1))] with n hn hn2 hp
  have hn0 : (0 : ℝ)<n := by positivity
  have hlogp : 0<Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hden : 0<(n : ℝ)^2*Real.log n := by positivity
  have hnum : 0<realSaddleRoot c n-((n : ℝ)^2-1)/2 :=
    ((div_pos_iff.mp hp).resolve_right (by intro h; exact (not_lt_of_ge hden.le) h.2)).1
  dsimp only [Function.comp_def]
  rw [Real.log_div hnum.ne' hden.ne',Real.log_mul (pow_pos hn0 2).ne' hlogp.ne',Real.log_pow]
  have hz := hn.1.2
  unfold manuscriptSaddle at hz
  push_cast
  field_simp at hz ⊢
  nlinarith

theorem nearestSaddleOrder_rounding_error (c : ℝ) :
    Tendsto (fun n : ℕ => ((nearestSaddleOrder c n : ℝ)-realSaddleRoot c n)/(n : ℝ)^2)
      atTop (𝓝 0) := by
  have hni : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹^2/2) atTop (𝓝 0) := by
    simpa using (hni.pow 2).div_const 2
  have hb : ∀ᶠ n : ℕ in atTop,
      |((nearestSaddleOrder c n : ℝ)-realSaddleRoot c n)/(n : ℝ)^2|≤(n : ℝ)⁻¹^2/2 := by
    filter_upwards [nearestSaddleOrder_eventually c,eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hn0 : (0 : ℝ)<n := by positivity
    rw [abs_div,abs_of_pos (pow_pos hn0 2)]
    have hh := div_le_div_of_nonneg_right hn.2.1 (pow_nonneg hn0.le 2)
    convert hh using 1
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hb ht

theorem nearestSaddleOrder_precise_location (c : ℝ) :
    Tendsto (fun n : ℕ => (nearestSaddleOrder c n : ℝ)/(n : ℝ)^2-Real.log n-
      Real.log (Real.log n)/2+c) atTop (𝓝 0) := by
  have hh := (realSaddleRoot_precise_location c).add (nearestSaddleOrder_rounding_error c)
  simp only [add_zero] at hh
  convert hh using 1
  ext n
  ring

/-- The paper's full real-saddle construction, with the actual nearest
integer and its sharp root residual, for every sufficiently large n. -/
theorem manuscript_nearest_saddle_orders (c : ℝ) :
    Tendsto (nearestSaddleOrder c) atTop atTop ∧
    (∀ᶠ n : ℕ in atTop,
      IsManuscriptSaddleRoot c n (realSaddleRoot c n) ∧
      (∀r : ℝ,IsManuscriptSaddleRoot c n r → r=realSaddleRoot c n) ∧
      nearestSaddleOrder c n=(round (realSaddleRoot c n)).toNat ∧
      |(nearestSaddleOrder c n : ℝ)-realSaddleRoot c n|≤1/2 ∧
      |manuscriptSaddle c n (nearestSaddleOrder c n)|≤1/(n : ℝ)) ∧
    Tendsto (fun n : ℕ => (nearestSaddleOrder c n : ℝ)/(n : ℝ)^2-Real.log n-
      Real.log (Real.log n)/2+c) atTop (𝓝 0) := by
  refine ⟨nearestSaddleOrder_tendsto c,?_,nearestSaddleOrder_precise_location c⟩
  filter_upwards [nearestSaddleOrder_eventually c,realSaddleRoot_eventually c] with n hn hr
  exact ⟨hn.1,hr.2,rfl,hn.2.1,hn.2.2.1⟩


theorem nearestSaddleOrder_logarithmic_scale (c : ℝ) :
    Tendsto (fun n : ℕ => (nearestSaddleOrder c n : ℝ)/((n : ℝ)^2*Real.log n)) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hn
  have hli : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hl
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log n)/Real.log n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have ht := (((nearestSaddleOrder_precise_location c).mul hli).const_add 1 |>.add
    (hll.div_const 2)).sub (hli.const_mul c)
  simp only [mul_zero,zero_div,add_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
  have hn0 : (0 : ℝ)<n := by positivity
  have hlogp : 0<Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  field_simp
  ring

theorem hasDerivAt_manuscriptSaddle_particle (c x j : ℝ)
    (hx : x≠0) (hj : j-(x^2-1)/2≠0) :
    HasDerivAt (fun y => manuscriptSaddle c y j)
      (-2*j/x^2-Real.log (j-(x^2-1)/2)+x^2/(j-(x^2-1)/2)+2*c) x := by
  have ha : HasDerivAt (fun y : ℝ => j-(y^2-1)/2) (-x) x := by
    convert (hasDerivAt_const x j).sub (((hasDerivAt_id x).pow 2).sub_const 1 |>.div_const 2) using 1
    · rfl
    · norm_num
  convert (((hasDerivAt_const x (2*j)).div (hasDerivAt_id x) hx).sub
    ((hasDerivAt_id x).mul (ha.log hj))).add ((hasDerivAt_id x).const_mul (2*c)) using 1
  · rfl
  · simp only [id_eq]
    ring

theorem manuscriptSaddle_particle_derivative_bound (c x j : ℝ)
    (hx : 0<x) (hj : 2*x^2≤j) (hlog : 2*(Real.log 2+1+2*c)≤Real.log j) :
    -2*j/x^2-Real.log (j-(x^2-1)/2)+x^2/(j-(x^2-1)/2)+2*c≤-Real.log j/2 := by
  have hjp : 0<j := by nlinarith [pow_pos hx 2]
  have hden : x^2≤j-(x^2-1)/2 := by nlinarith [sq_nonneg x]
  have hdenp : 0<j-(x^2-1)/2 := (pow_pos hx 2).trans_le hden
  have hfrac : x^2/(j-(x^2-1)/2)≤1 :=
    (div_le_iff₀ hdenp).mpr (by simpa using hden)
  have hlower : Real.log j-Real.log 2≤Real.log (j-(x^2-1)/2) := by
    have hh := Real.log_le_log (by positivity : 0<j/2)
      (by nlinarith [sq_nonneg x] : j/2≤j-(x^2-1)/2)
    simpa only [Real.log_div hjp.ne' (by norm_num : (2 : ℝ)≠0)] using hh
  have hfirst : 0≤2*j/x^2 := by positivity
  have he : -2*j/x^2=-(2*j/x^2) := by ring
  rw [he]
  linarith

theorem manuscriptSaddle_particle_slope (c j x y : ℝ)
    (hx : 0<x) (hxy : x≤y) (hj : 2*y^2≤j)
    (hlog : 2*(Real.log 2+1+2*c)≤Real.log j) :
    manuscriptSaddle c y j-manuscriptSaddle c x j≤-Real.log j/2*(y-x) := by
  have hpoint (z : ℝ) (hzi : z∈Icc x y) : 0<z ∧ 2*z^2≤j := by
    refine ⟨hx.trans_le hzi.1,?_⟩
    nlinarith [hzi.1,hzi.2]
  have hd (z : ℝ) (hzi : z∈Icc x y) :=
    hasDerivAt_manuscriptSaddle_particle c z j (hpoint z hzi).1.ne'
      (manuscriptSaddle_order_derivative_bounds z j (hpoint z hzi).1 (hpoint z hzi).2).1.ne'
  apply (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => ?_) x ⟨le_rfl,hxy⟩ y ⟨hxy,le_rfl⟩ hxy
  rw [(hd z (interior_subset hz)).deriv]
  exact manuscriptSaddle_particle_derivative_bound c z j
    (hpoint z (interior_subset hz)).1 (hpoint z (interior_subset hz)).2 hlog

end
end BoundaryJets.NegativeEdge
