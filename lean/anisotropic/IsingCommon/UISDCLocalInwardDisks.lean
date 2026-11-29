import IsingCommon.UISDCLocalGlobalDispersion
import IsingCommon.UISDCLocalShortestMomentum

/-! In the negative odd sector the actual constrained momenta preclude an
endpoint collision.  The positive real part of their total dispersion
persists on the indicated complex disk, including the disk at the edge. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter Complex Metric
open scoped Topology BigOperators

theorem damping_at_endpoint {g : ℂ→ℂ} {r c q : ℝ} (hr : 0<r) (hg : ContinuousAt g 0)
    (h : ∀ e : ℝ,0<e → e<r → c*(e+q^2)≤(g (-(e:ℂ))).re) : c*q^2≤(g 0).re := by
  have hL : Continuous (fun e : ℝ => c*(e+q^2)) := continuous_const.mul (continuous_id.add continuous_const)
  have hcast : ContinuousAt (fun e : ℝ => -(e:ℂ)) 0 := Complex.continuous_ofReal.neg.continuousAt
  have hg' : ContinuousAt g (-((0:ℝ):ℂ)) := by simpa only [Complex.ofReal_zero,neg_zero] using hg
  have hcomp : ContinuousAt (fun e : ℝ => g (-(e:ℂ))) 0 := hg'.comp (f:=fun e : ℝ => -(e:ℂ)) hcast
  have h₀ : ContinuousAt (fun e : ℝ => (g (-(e:ℂ))).re) 0 := Complex.continuous_re.continuousAt.comp hcomp
  have he : ∀ᶠ e in 𝓝[>] (0:ℝ), e<r := eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hr)
  have h' : c*((0:ℝ)+q^2)≤(g (-((0:ℝ):ℂ))).re :=
    le_of_tendsto_of_tendsto hL.continuousAt.continuousWithinAt h₀.continuousWithinAt
      ((eventually_mem_nhdsWithin.and he).mono fun e he => h e he.1 he.2)
  simpa only [Complex.ofReal_zero,neg_zero,zero_add] using h'

theorem inward_disk_geometry {R e₀ e a N : ℝ} (hR : 0<R) (hne : 1≤N)
    (he : 0≤e) (he' : e≤e₀) (h₀ : e₀≤1) (hbound : e₀≤R/4) (ha : 0<a) (ha' : a≤R/8)
    {z : ℂ} (hz : z ∈ closedBall (-(e:ℂ)) (a*(e+1/N^2))) :
    (-(e:ℂ))∈closedBall 0 R ∧ z∈closedBall 0 R ∧ ‖z-(-(e:ℂ))‖≤a*(e+1/N^2) := by
  have hn : 0<N := zero_lt_one.trans_le hne
  have hsq : (1:ℝ)≤N^2 := by nlinarith only [sq_nonneg (N-1),hne]
  have hi : 1/N^2≤1 := (div_le_iff₀ (sq_pos_of_pos hn)).mpr (by simpa using hsq)
  have hrad : a*(e+1/N^2)≤2*a := by nlinarith only [mul_le_mul_of_nonneg_left (add_le_add (he'.trans h₀) hi) ha.le]
  have hc : ‖-(e:ℂ)‖=e := by rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
  have hdist := mem_closedBall.mp hz
  rw [dist_eq_norm] at hdist
  refine ⟨?_,?_,hdist⟩
  · rw [mem_closedBall,dist_zero_right,hc];linarith only [he',hbound,hR]
  · rw [mem_closedBall,dist_zero_right]
    have h := dist_triangle z (-(e:ℂ)) (0:ℂ)
    rw [dist_zero_right,dist_zero_right,dist_eq_norm,hc] at h
    linarith only [h,hdist,hrad,ha',he',hbound,hR]

theorem physical_inward_disks {s : ℕ} {F : Family s} (hF : Admissible F)
    {K : Set (Fin s→ℂ)} (hK : IsCompact K) (hsub : K⊆parameterSet F) :
    ∃ e₀>0,∃ a>0,∃ c>0,∀ η∈K,∀ d : ℕ,Odd (d+1) → ∀ x : Fin d→ℝ,
      let n : ℝ := d+1
      let q := physicalShortDisplacements x
      let G := fun t : ℂ => edgeGamma (phase F) (fun z => F.chart z η) t (fun i => (q i:ℂ))
      ∀ e∈Icc (0:ℝ) e₀,∀ z∈closedBall (-(e:ℂ)) (a*(e+1/n^2)),
        AnalyticAt ℂ G z ∧ c*(n*e+1/n)≤(G z).re := by
  obtain ⟨R,hR,C,hC,hall⟩ := physical_global_dispersion hF hK hsub
  obtain ⟨r,hr,b,hb,hd⟩ := physical_inward_damping hF hK hsub
  let e₀ := min (r/2) (min (R/4) 1)
  let a := min (R/8) (b/(2*C))
  have he₀ : 0<e₀ := lt_min (half_pos hr) (lt_min (by positivity) zero_lt_one)
  have ha : 0<a := lt_min (by positivity) (by positivity)
  have hCa : C*a≤b/2 := by
    have hh := (le_div_iff₀ (show 0<2*C by positivity)).mp (min_le_right (R/8) (b/(2*C)))
    dsimp only [a];linarith only [hh]
  refine ⟨e₀,he₀,a,ha,b/2,half_pos hb,?_⟩
  intro η hη d hodd x
  let n : ℝ := d+1
  let q := physicalShortDisplacements x
  let g := fun i (t : ℂ) => edgeDispersion (phase F) (fun z => F.chart z η) t (q i:ℂ)
  have hn : 1≤n := by dsimp only [n];linarith only [Nat.cast_nonneg (α:=ℝ) d]
  have hn' : 0<n := zero_lt_one.trans_le hn
  have hq (i : Fin (d+1)) : |q i|≤Real.pi := abs_le.mpr ⟨((actual_shortest_winding x).1 i).1.le,((actual_shortest_winding x).1 i).2⟩
  have hg (i : Fin (d+1)) := hall η hη (q i) (hq i)
  have hmass : 1/n≤∑ i,q i^2 := by
    have hp : (1:ℝ)≤Real.pi^2 := by nlinarith only [Real.pi_gt_three,sq_nonneg (Real.pi-1)]
    exact (div_le_div_of_nonneg_right hp hn'.le).trans (by simpa only [n,q,Nat.cast_add,Nat.cast_one] using (physical_winding_shape hodd x).2.2.2.1)
  dsimp only
  intro e he z hz
  obtain ⟨hc,hh,hz'⟩ := inward_disk_geometry hR hn he.1 he.2
    ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_left _ _)) ha (min_le_left _ _) hz
  have hG : AnalyticAt ℂ (fun t : ℂ => ∑ i,g i t) z :=
    Finset.analyticAt_fun_sum Finset.univ (fun i _ => (hg i).1 z hh)
  refine ⟨hG,?_⟩
  have hal (i : Fin (d+1)) : b*(e+q i^2)≤(g i (-(e:ℂ))).re := by
    rcases he.1.eq_or_lt with he'|he'
    · subst e;simpa only [zero_add,Complex.ofReal_zero,neg_zero] using damping_at_endpoint hr
        ((hg i).1 0 (mem_closedBall_self hR.le)).continuousAt (fun e he he' => hd η hη e he he' (q i) (hq i))
    · exact hd η hη e he' ((he.2.trans (min_le_left _ _)).trans_lt (half_lt_self hr)) (q i) (hq i)
  have hp (i : Fin (d+1)) : b*(e+q i^2)-C*‖z-(-(e:ℂ))‖≤(g i z).re := by
    have h := ((hg i).2.2 _ hc _ hh)
    have hl := (Complex.abs_re_le_norm (g i z-g i (-(e:ℂ))))
    rw [Complex.sub_re] at hl
    linarith only [hal i,neg_abs_le ((g i z).re-(g i (-(e:ℂ))).re),hl,h]
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hp i)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hs
  change b/2*(n*e+1/n)≤(∑ i,g i z).re
  rw [Complex.re_sum]
  have herr : n*(C*‖z-(-(e:ℂ))‖)≤(b/2)*(n*e+1/n) := by
    calc _≤n*(C*(a*(e+1/n^2))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz' hC.le) hn'.le
         _=(C*a)*(n*e+1/n) := by field_simp
         _≤_ := mul_le_mul_of_nonneg_right hCa (add_nonneg (mul_nonneg hn'.le he.1) (by positivity))
  change b*(n*e+∑ i,q i^2)-n*(C*‖z-(-(e:ℂ))‖)≤∑ i,(g i z).re at hs
  linarith only [hs,herr,mul_le_mul_of_nonneg_left hmass hb.le]

end
end LinIsing.UISDC.Negative
