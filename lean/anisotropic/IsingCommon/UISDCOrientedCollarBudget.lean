import IsingCommon.UISDCOrientedCollarCharts

/-! The same reflected witnesses provide every term, the sum of the differentiated physical tail, and the two-point moduli on the closed opposite collar. -/
namespace LinIsing.UISDC.Orientation
noncomputable section
open Set Filter Metric Complex Collar Noncollinear
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem conjugate_uniform_limit {α β ι : Type*} {l : Filter ι} {u : ι→β→ℂ} {s : β→ℂ}
    {k : α→β} {X : Set α} {Y : Set β} (h : MapsTo k X Y) (H : TendstoUniformlyOn u s l Y) :
    TendstoUniformlyOn (fun n x=>conj (u n (k x))) (fun x=>conj (s (k x))) l X := by
  rw [Metric.tendstoUniformlyOn_iff] at H ⊢
  intro ε hε
  filter_upwards [H ε hε] with n hn
  intro x hx
  rw [dist_conj_conj]
  exact hn (k x) (h hx)

theorem conjugate_uniform_series {α β : Type*} {u : ℕ→β→ℂ} {s : β→ℂ}
    {k : α→β} {X : Set α} {Y : Set β} (h : MapsTo k X Y) (H : uniformSeries u s Y) :
    uniformSeries (fun n x=>conj (u n (k x))) (fun x=>conj (s (k x))) X := by
  refine ⟨fun x hx=> Complex.hasSum_conj'.mpr (H.1 _ (h hx)),?_⟩
  simpa only [map_sum] using conjugate_uniform_limit h H.2

theorem conjugate_modulus {d : ℕ} {S : ParameterPoint d→ℂ} {K : Set (Fin d→ℂ)} {E : Set ℂ}
    {w : ℝ→ℝ} (h : modulusOn (fun z η=>S (z,η)) E (star '' K) w) :
    modulusOn (fun z η=>conj (S (conj z,star η))) (conj ⁻¹' E) K w := by
  obtain ⟨C,hC,δ,hδ,H⟩:=h
  refine ⟨C,hC,δ,hδ,?_⟩
  intro η hη z hz z' hz' hn hd
  have q:=H (star η) (mem_image_of_mem star hη) (conj z) hz (conj z') hz'
    (fun e=>hn ((starRingEnd ℂ).injective e)) (by simpa only [dist_conj_conj] using hd)
  simpa only [←map_sub,norm_conj,dist_conj_conj] using q

theorem lower_budget_all_cutoffs :
    allCutoffBudget lowerCollarAdmissible lowerStrip lowerInside lowerLocalHolomorphic := by
  intro d F hF K hK hKP m J hj
  let G:=reflectedCollar F
  let K':=star '' K
  have hKG : K'⊆parameterSet G := by
    rintro _ ⟨η,hη,rfl⟩
    exact star_collar_parameter F (hKP hη)
  obtain ⟨v,hv,κ,hκ,B,hB,D,S,terms,tail,head,full,moduli,odd⟩:=
    noncollinear_budget_all_cutoffs d G (mirror_collar_admissible hF) K' (hK.image continuous_star) hKG m J hj
  obtain ⟨r,hr,U,hU,hsub,hmargin⟩:=collar_comparison_region hF
  let y:=min v r
  have yv : y≤v:=min_le_left _ _
  have yr : y≤r:=min_le_right _ _
  have kmap {η : Fin d→ℂ} (hη : η∈K) : star η∈K' := mem_image_of_mem star hη
  have smap {z : ℂ} (hz : z∈lowerStrip F.a F.b y) : conj z∈strip G.a G.b v :=
    restrict_strip le_rfl le_rfl yv hz
  have imap {z : ℂ} (hz : z∈lowerInside F.a F.b y) : conj z∈inside G.a G.b v :=
    ⟨smap hz.1,hz.2⟩
  have mmap : MapsTo star (lowerStrip F.a F.b y ×ˢ K) (strip G.a G.b v ×ˢ K') :=
    fun _ hp=>⟨smap hp.1,kmap hp.2⟩
  have opened {z : ℂ} {η : Fin d→ℂ} (hz : z∈lowerInside F.a F.b y) (hη : η∈K) : (z,η)∈lowerOpen U := by
    refine ⟨hsub ⟨restrict_strip le_rfl le_rfl yr hz.1,hKP hη⟩,?_⟩
    have hh : 0<(conj z).im:=hz.2
    change z.im<0
    simpa only [conj_im,neg_pos] using hh
  let flip := fun (A : List (Fin d)→ℕ→ℕ→ParameterPoint d→ℂ) I N j (p : ParameterPoint d)=>conj (A I N j (star p))
  have pull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : Y→ℂ} {k : X→Y}
      {V : Set X} {W : Set Y} (h : ContinuousOn f W) (hk : Continuous k) (hm : MapsTo k V W) :
      ContinuousOn (fun p=>conj (f (k p))) V := continuous_conj.comp_continuousOn (h.comp hk.continuousOn hm)
  refine ⟨y,lt_min hv hr,κ,hκ,B,hB,flip D,flip S,?_,?_,?_,?_,?_,?_⟩
  · intro L
    obtain ⟨C,hC,H⟩:=terms L
    refine ⟨C,hC,?_⟩
    intro N hN hpar j hj'
    obtain ⟨hc,he,hs⟩:=H N hN hpar j hj'
    refine ⟨pull hc continuous_star mmap,?_,?_⟩
    · intro p hp
      exact (congrArg conj (he (x:=star p) ⟨imap hp.1,kmap hp.2⟩)).trans
        (lower_coeff_mixed F hU hmargin N L j (opened hp.1 hp.2)).symm
    · intro p hp
      simpa only [flip,norm_conj] using hs (star p) (mmap hp)
  · intro L j hj'
    obtain ⟨hc,he,hseries⟩:=tail L j hj'
    refine ⟨pull hc continuous_star mmap,?_,?_⟩
    · intro p hp
      exact (congrArg conj (he (x:=star p) ⟨imap hp.1,kmap hp.2⟩)).trans
        (lower_tail_mixed F hU hmargin (m+2) L j (opened hp.1 hp.2)).symm
    · simpa only [apply_ite,map_zero,flip] using conjugate_uniform_series mmap hseries
  · intro N hN hm' hp η hη b hb hcond
    have hu : ((b:ℂ),η)∈U:= hsub ⟨by change (conj (b:ℂ)).re∈Icc F.a F.b ∧ (conj (b:ℂ)).im∈Icc 0 r; simpa using And.intro hb (show (0:ℝ)∈Icc 0 r from ⟨le_rfl,hr.le⟩),hKP hη⟩
    exact lower_head F hU hmargin hu (head N hN hm' hp (star η) (kmap hη) b hb hcond)
  · intro η hη j hj'
    obtain ⟨T,hc,he⟩:=full (star η) (kmap hη) j hj'
    refine ⟨fun z=>conj (T (conj z)),pull hc continuous_conj (fun z hz=>⟨smap hz.1,hz.2⟩),?_⟩
    intro z hz
    exact (congrArg conj (he (x:=conj z) ⟨imap hz.1,hz.2⟩)).trans
      (lower_tail_mixed F hU hmargin (if m%2=1 then 1 else 2) [] j (opened hz.1 hη)).symm
  · intro hJ a' b' y' ha hab hb hy hy'
    obtain ⟨H,H'⟩:=moduli hJ a' b' y' ha hab hb hy (hy'.trans_le yv)
    exact ⟨conjugate_modulus H,fun j hj'=>conjugate_modulus (H' j hj')⟩
  · intro hn j η hη
    obtain ⟨T,hc,he⟩:=odd hn j (star η) (kmap hη)
    refine ⟨fun z=>conj (T (conj z)),pull hc continuous_conj (fun z hz=>smap hz),?_⟩
    intro z hz
    exact (congrArg conj (he (x:=conj z) (imap hz))).trans
      (lower_tail_mixed F hU hmargin 1 [] j (opened hz hη)).symm

theorem lower_budget : lowerBudgetTarget := by
  intro d F hF K hK hKP m J _ hj
  exact lower_budget_all_cutoffs d F hF K hK hKP m J hj

end
end LinIsing.UISDC.Orientation
