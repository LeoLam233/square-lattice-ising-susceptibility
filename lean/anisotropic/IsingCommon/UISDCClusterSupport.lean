import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Source-matched support for the finite-cover, cluster zero, maximum-principle factor and elementary Gaussian absorption in 2886–2901. Exact selected source spans are listed in state/cluster-reuse.tsv. -/
noncomputable section
namespace LinIsing.UISDC.Cluster
open Set Metric
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

theorem reciprocal_gap_neighborhood {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ r > 0, 3*r ≤ 1 ∧ ∀ u v u' v' : ℂ,
      ‖u‖ ≤ M → ‖v‖ ≤ M → δ ≤ ‖1-u*v‖ →
      ‖u'-u‖ ≤ 3*r → ‖v'-v‖ ≤ 3*r →
      ‖u'‖ ≤ M+1 ∧ ‖v'‖ ≤ M+1 ∧ δ/2 ≤ ‖1-u'*v'‖ := by
  let r := min (1/3 : ℝ) (δ/(6*(2*M+1)))
  have hden : 0 < 6*(2*M+1) := by positivity
  have hr : 0 < r := lt_min (by norm_num) (div_pos hδ hden)
  have hr1 : 3*r ≤ 1 := by have h := min_le_left (1/3 : ℝ) (δ/(6*(2*M+1))); linarith
  have hrδ : 3*r*(2*M+1) ≤ δ/2 := by
    have h := (le_div_iff₀ hden).mp (min_le_right (1/3 : ℝ) (δ/(6*(2*M+1))))
    dsimp [r]
    nlinarith
  refine ⟨r,hr,hr1,?_⟩
  intro u v u' v' hu hv hgap huu hvv
  have hu' : ‖u'‖ ≤ M+1 := by
    calc
      ‖u'‖ ≤ ‖u'-u‖+‖u‖ := norm_le_norm_sub_add _ _
      _ ≤ M+1 := by linarith
  have hv' : ‖v'‖ ≤ M+1 := by
    calc
      ‖v'‖ ≤ ‖v'-v‖+‖v‖ := norm_le_norm_sub_add _ _
      _ ≤ M+1 := by linarith
  have hprod : ‖u'*v'-u*v‖ ≤ 3*r*(2*M+1) := by
    calc
      _ = ‖(u'-u)*v'+u*(v'-v)‖ := by congr 1; ring
      _ ≤ ‖u'-u‖*‖v'‖+‖u‖*‖v'-v‖ := by
        simpa only [norm_mul] using norm_add_le ((u'-u)*v') (u*(v'-v))
      _ ≤ (3*r)*(M+1)+M*(3*r) := add_le_add
        (mul_le_mul huu hv' (norm_nonneg _) (by positivity))
        (mul_le_mul hu hvv (norm_nonneg _) hM)
      _ = _ := by ring
  have htri : ‖1-u*v‖ ≤ ‖1-u'*v'‖+‖u'*v'-u*v‖ := by
    calc
      _ = ‖(1-u'*v')+(u'*v'-u*v)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  exact ⟨hu',hv',by linarith⟩

theorem bounded_roots_finite_cover {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    ∃ S : Finset ℂ, S.Nonempty ∧
      (∀ a ∈ S, ‖a‖ ≤ M) ∧
      ∀ u : ℂ, ‖u‖ ≤ M → ∃ a ∈ S, ‖u-a‖ < r := by
  obtain ⟨T,hT,hfin,hcover⟩ := (isCompact_closedBall (0 : ℂ) M).finite_cover_balls hr
  have hc (u : ℂ) (hu : ‖u‖ ≤ M) : ∃ a ∈ hfin.toFinset, ‖u-a‖ < r := by
    have hh := hcover (show u ∈ closedBall (0 : ℂ) M by simpa using hu)
    obtain ⟨a,ha,hua⟩ := mem_iUnion₂.mp hh
    exact ⟨a,by simpa using ha,by simpa [mem_ball,dist_eq_norm] using hua⟩
  obtain ⟨a,ha,_⟩ := hc 0 (by simpa using hM)
  refine ⟨hfin.toFinset,⟨a,ha⟩,?_,hc⟩
  intro a ha
  simpa using hT (by simpa using ha)

/-- One disk contains at least the mean number of roots; its disk and
the finite cover are independent of the tuple length. -/
theorem cluster_from_finite_cover {N : ℕ} {S : Finset ℂ} (hS : S.Nonempty)
    (u : Fin N → ℂ) {r : ℝ}
    (hcover : ∀ i, ∃ a ∈ S, ‖u i-a‖ < r) :
    ∃ a ∈ S, ∃ T : Finset (Fin N),
      (N : ℝ)/(S.card : ℝ) ≤ T.card ∧ ∀ i ∈ T, ‖u i-a‖ < r := by
  choose f hf hdist using hcover
  have hspos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hb : S.card • ((N : ℝ)/(S.card : ℝ)) ≤
      ((Finset.univ : Finset (Fin N)).card : ℝ) := by
    simp only [nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    rw [mul_div_cancel₀ _ hspos.ne']
  obtain ⟨a,ha,hcard⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := Finset.univ) (t := S) (f := f) (fun i _ => hf i) hS hb
  refine ⟨a,ha,Finset.univ.filter (fun i => f i=a),hcard,?_⟩
  intro i hi
  simpa only [(Finset.mem_filter.mp hi).2] using hdist i

def clusterDilate {N : ℕ} (u : Fin N → ℂ) (T : Finset (Fin N))
    (a lam : ℂ) (i : Fin N) : ℂ :=
  if i ∈ T then a+lam*(u i-a) else u i

theorem clusterDilate_one {N : ℕ} (u : Fin N → ℂ) (T : Finset (Fin N)) (a : ℂ) :
    clusterDilate u T a 1 = u := by
  funext i
  simp [clusterDilate]

theorem clusterDilate_analytic {N : ℕ} (u : Fin N → ℂ)
    (T : Finset (Fin N)) (a : ℂ) (i : Fin N) (lam : ℂ) :
    AnalyticAt ℂ (fun z => clusterDilate u T a z i) lam := by
  by_cases hi : i ∈ T <;> simp only [clusterDilate,hi,ite_true,ite_false] <;> fun_prop

theorem clusterDilate_displacement {N : ℕ} (u : Fin N → ℂ)
    (T : Finset (Fin N)) (a lam : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hcluster : ∀ i ∈ T, ‖u i-a‖ ≤ r) (hlam : ‖lam‖ ≤ 2) (i : Fin N) :
    ‖clusterDilate u T a lam i-u i‖ ≤ 3*r := by
  by_cases hi : i ∈ T
  · rw [clusterDilate,ite_eq_left hi]
    have he : a+lam*(u i-a)-u i = (lam-1)*(u i-a) := by ring
    rw [he,norm_mul]
    have hlam' : ‖lam-1‖ ≤ 3 := by
      have h := norm_sub_le lam (1 : ℂ)
      norm_num at h
      linarith
    exact mul_le_mul hlam' (hcluster i hi) (norm_nonneg _) (by norm_num)
  · simp only [clusterDilate,hi,ite_false,sub_self,norm_zero]
    positivity

def rootKernel (a b : ℂ) : ℂ := (a-b)/(1-a*b)


def rootPairs (N : ℕ) : Finset (Fin N × Fin N) := Finset.univ.offDiag

def deletedRootProduct {N : ℕ} (u : Fin N → ℂ)
    (E : Finset (Fin N × Fin N)) : ℂ :=
  ∏ p ∈ rootPairs N \ E, rootKernel (u p.1) (u p.2)

def completeRootProduct {N : ℕ} (u : Fin N → ℂ) : ℂ := deletedRootProduct u ∅

theorem rootKernel_self (a : ℂ) : rootKernel a a=0 := by simp [rootKernel]

theorem rootKernel_swap (a b : ℂ) : rootKernel a b = -rootKernel b a := by
  unfold rootKernel
  rw [mul_comm b a]
  ring


theorem rootKernel_norm_bound {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    {a b : ℂ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hd : δ ≤ ‖1-a*b‖) :
    ‖rootKernel a b‖ ≤ 2*M/δ := by
  unfold rootKernel
  rw [norm_div]
  have hn : ‖a-b‖ ≤ 2*M := (norm_sub_le _ _).trans (by linarith)
  exact (div_le_div_of_nonneg_right hn (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) hδ hd)

def clusterDeflatedFactor {N : ℕ} (u : Fin N → ℂ) (T : Finset (Fin N))
    (a lam : ℂ) (p : Fin N × Fin N) : ℂ :=
  (if p ∈ T.offDiag then u p.1-u p.2
    else clusterDilate u T a lam p.1-clusterDilate u T a lam p.2) /
      (1-clusterDilate u T a lam p.1*clusterDilate u T a lam p.2)

def clusterDeflatedProduct {N : ℕ} (u : Fin N → ℂ) (T : Finset (Fin N))
    (a lam : ℂ) : ℂ := ∏ p ∈ rootPairs N, clusterDeflatedFactor u T a lam p

theorem cluster_factor_identity {N : ℕ} (u : Fin N → ℂ)
    (T : Finset (Fin N)) (a lam : ℂ) (p : Fin N × Fin N) :
    rootKernel (clusterDilate u T a lam p.1) (clusterDilate u T a lam p.2) =
      (if p ∈ T.offDiag then lam else 1)*clusterDeflatedFactor u T a lam p := by
  by_cases hp : p ∈ T.offDiag
  · obtain ⟨hi,hj,_⟩ := Finset.mem_offDiag.mp hp
    simp only [clusterDeflatedFactor,hp,ite_true,clusterDilate,hi,hj,rootKernel]
    ring
  · simp [clusterDeflatedFactor,hp,rootKernel]

theorem cluster_product_factorization {N : ℕ} (u : Fin N → ℂ)
    (T : Finset (Fin N)) (a lam : ℂ) :
    completeRootProduct (clusterDilate u T a lam) =
      lam^(T.card*T.card-T.card)*clusterDeflatedProduct u T a lam := by
  have hsub : T.offDiag ⊆ rootPairs N := Finset.offDiag_mono (Finset.subset_univ T)
  simp only [completeRootProduct,deletedRootProduct,Finset.sdiff_empty]
  simp_rw [cluster_factor_identity]
  rw [Finset.prod_mul_distrib,Finset.prod_ite_mem,Finset.inter_eq_right.mpr hsub,
    Finset.prod_const,Finset.offDiag_card]
  rfl

theorem cluster_deflated_analyticAt {N : ℕ} (u : Fin N → ℂ)
    (T : Finset (Fin N)) (a lam : ℂ)
    (hd : ∀ i j, 1-clusterDilate u T a lam i*clusterDilate u T a lam j ≠ 0) :
    AnalyticAt ℂ (clusterDeflatedProduct u T a) lam := by
  unfold clusterDeflatedProduct
  apply Finset.analyticAt_fun_prod
  intro p _
  have hn : AnalyticAt ℂ (fun z => if p ∈ T.offDiag then u p.1-u p.2
      else clusterDilate u T a z p.1-clusterDilate u T a z p.2) lam := by
    by_cases hp : p ∈ T.offDiag
    · simpa only [hp,ite_true] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => u p.1-u p.2) lam)
    · simpa only [hp,ite_false,Pi.sub_apply] using!
        (clusterDilate_analytic u T a p.1 lam).sub (clusterDilate_analytic u T a p.2 lam)
  exact hn.div (analyticAt_const.sub
    ((clusterDilate_analytic u T a p.1 lam).mul (clusterDilate_analytic u T a p.2 lam)))
      (hd p.1 p.2)

theorem norm_one_of_power_factor {f g : ℂ → ℂ} (k : ℕ)
    (hg : DifferentiableOn ℂ g (closedBall 0 2)) {B : ℝ}
    (hf : ∀ z ∈ closedBall (0 : ℂ) 2, f z=z^k*g z)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) 2, ‖f z‖ ≤ B) :
    ‖f 1‖ ≤ B/(2 : ℝ)^k := by
  have hpow : (0 : ℝ) < 2^k := by positivity
  have hs : ∀ z ∈ frontier (ball (0 : ℂ) 2), ‖g z‖ ≤ B/(2 : ℝ)^k := by
    intro z hz
    have hz' := frontier_ball_subset_sphere hz
    have hn : ‖z‖=2 := by simpa [mem_sphere,dist_eq_norm] using hz'
    have h := hbound z (sphere_subset_closedBall hz')
    rw [hf z (sphere_subset_closedBall hz'),norm_mul,norm_pow,hn] at h
    exact (le_div_iff₀ hpow).mpr (by nlinarith)
  have hone : (1 : ℂ) ∈ closedBall 0 2 := by norm_num [mem_closedBall,dist_eq_norm]
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.diffContOnCl_ball subset_rfl) hs (subset_closure
      (show (1 : ℂ) ∈ ball 0 2 by norm_num [mem_ball,dist_eq_norm]))
  simpa only [hf 1 hone,one_pow,one_mul] using h

theorem hadamard_cluster_gaussian {s C : ℝ} (hs : 0 < s) (hC : 0 < C) :
    ∃ A > 0, ∃ κ > 0, ∀ N k : ℕ, 0 < N →
      (N : ℝ) ≤ s*(k : ℝ) →
      (Real.sqrt (N : ℝ)*C)^N/(2 : ℝ)^(k*k-k) ≤
        A^N*Real.exp (-κ*(N : ℝ)^2) := by
  let ε := Real.log 2/(2*s^2)
  let D := Real.log C+|Real.log ε|+Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs2 : 0 < s^2 := sq_pos_of_pos hs
  have hε : 0 < ε := div_pos hlog2 (by positivity)
  have hεs : ε*s^2=Real.log 2/2 := by dsimp [ε]; field_simp
  refine ⟨Real.exp D,Real.exp_pos _,ε/2,half_pos hε,?_⟩
  intro N k hN hNk
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hk : (0 : ℝ) ≤ k := by positivity
  have hkSq : k ≤ k*k := by nlinarith
  have hcount : ((k*k-k : ℕ) : ℝ) = (k : ℝ)^2-(k : ℝ) := by
    rw [Nat.cast_sub hkSq,Nat.cast_mul]
    ring
  have hN2 : (N : ℝ)^2 ≤ s^2*(k : ℝ)^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hNr.le hNk 2
  have hscaled := mul_le_mul_of_nonneg_left hN2 hε.le
  have hzero := mul_nonneg hlog2.le (sq_nonneg ((k : ℝ)-1))
  have hcluster : ε*(N : ℝ)^2-Real.log 2/2 ≤
      Real.log 2*((k : ℝ)^2-(k : ℝ)) := by
    have heq : ε*(s^2*(k : ℝ)^2)=(Real.log 2/2)*(k : ℝ)^2 := by rw [← mul_assoc,hεs]
    rw [heq] at hscaled
    nlinarith
  have hlogN : Real.log (N : ℝ) ≤ ε*(N : ℝ)+|Real.log ε| := by
    have h := Real.log_le_sub_one_of_pos (mul_pos hε hNr)
    rw [Real.log_mul hε.ne' hNr.ne'] at h
    linarith [neg_abs_le (Real.log ε)]
  have hlogNm := mul_le_mul_of_nonneg_left hlogN (show 0 ≤ (N : ℝ)/2 by positivity)
  have hconst := mul_le_mul_of_nonneg_left hN1 hlog2.le
  have habs := mul_nonneg hNr.le (abs_nonneg (Real.log ε))
  have hineq : (N : ℝ)*(Real.log (N : ℝ)/2+Real.log C)-
      ((k : ℝ)^2-(k : ℝ))*Real.log 2 ≤
      (N : ℝ)*D-(ε/2)*(N : ℝ)^2 := by
    dsimp [D]
    nlinarith
  have hbase : 0 < Real.sqrt (N : ℝ)*C := mul_pos (Real.sqrt_pos.2 hNr) hC
  have hleft : 0 < (Real.sqrt (N : ℝ)*C)^N/(2 : ℝ)^(k*k-k) := by positivity
  have hright : 0 < (Real.exp D)^N*Real.exp (-(ε/2)*(N : ℝ)^2) := by positivity
  apply (Real.log_le_log_iff hleft hright).mp
  rw [Real.log_div (pow_pos hbase _).ne' (by positivity),Real.log_pow,
    Real.log_mul (Real.sqrt_pos.2 hNr).ne' hC.ne',Real.log_sqrt hNr.le,
    Real.log_pow,hcount,Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_pow,Real.log_exp,Real.log_exp]
  linarith [hineq]

end LinIsing.UISDC.Cluster
