import IsingCommon.UISDCNoncollinearArray
import IsingCommon.ISOShiftedSite
import IsingCommon.UISDCPairLimits
import IsingCommon.UISDCEqualProofGroups
import IsingCommon.UISDCLocalPeriodRadial
import IsingCommon.UISDCLocalPhysicalDensity

/-! UISDC 1507–1519 and A.1. The graph uses the actual physical sheetRoot
also on deformed oscillator arcs. Translation in the angular coordinates
recovers ordinary reciprocal factorizations before taking a limit. -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Set Complex Filter Metric Cluster PhysicalResidues
open scoped Topology BigOperators
set_option maxHeartbeats 1800000

abbrev graphRoot (E q : ℂ) : ℂ := ISO.transferAt (E,q)

def graphPair (E q w : ℂ) : ℂ :=
  ISO.pairSquared (graphRoot E q) (graphRoot E w) (ISO.anglePoint q) (ISO.anglePoint w)

def graphDivided (p s : ℂ × ℂ) : ℂ :=
  -(ISO.transferAt p * ISO.transferAt s) / (ISO.anglePoint p.2 * ISO.anglePoint s.2) /
    (1 - ISO.transferAt p * ISO.transferAt s)^2

theorem graph_pair_split (E q w : ℂ) :
    graphPair E q w = (ISO.anglePoint q - ISO.anglePoint w)^2 * graphDivided (E,q) (E,w) := by
  unfold graphPair graphDivided ISO.pairSquared
  rw [div_pow]
  simp only [graphRoot,div_eq_mul_inv]
  ac_rfl

theorem graph_dispersion (E q : ℂ) :
    ISO.solvesDispersion (transferW E 1 (ISO.anglePoint q)) (graphRoot E q) := by
  have he : transferW E 1 (ISO.anglePoint q)=E-Complex.cos q := by
    unfold transferW ISO.spectralTrace
    rw [ISO.anglePoint_trace]
    ring
  rw [he]
  exact ISO.sheetRoot_solves _

theorem graph_pair_limit {n : ℕ} (E : ℂ) (q : Fin n → ℂ) {M δ : ℝ} (hδ : 0<δ)
    (hu' : ∀ i, ‖graphRoot E (q i)‖≤M)
    (hd' : ∀ i j, δ≤‖1-graphRoot E (q i)*graphRoot E (q j)‖)
    (hb' : ∀ i j, i≠j → ‖graphPair E (q i) (q j)‖≤M)
    (ha : ∀ i, (E,q i) ∈ ISO.transferDomain) :
    isPairLimit M δ (fun i j => graphPair E (q i) (q j)) := by
  let a := fun (e : ℝ) (i : Fin n) => q i + (e:ℂ)*I
  let U := fun e i => graphRoot E (a e i)
  let Z := fun e i => ISO.anglePoint (a e i)
  let H := fun e i j => graphPair E (a e i) (a e j)
  have hshift (i : Fin n) : Tendsto (fun e : ℝ => a e i) (𝓝 0) (𝓝 (q i)) := by
    have hc : Continuous (fun e : ℝ => a e i) := by dsimp [a]; fun_prop
    simpa only [a,ofReal_zero,zero_mul,add_zero] using (hc.continuousAt (x:=0)).tendsto
  have hu (i : Fin n) : Tendsto (fun e => U e i) (𝓝 0) (𝓝 (graphRoot E (q i))) :=
    (ISO.transferAt_analytic (ha i)).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (hshift i))
  have hz (i : Fin n) : Tendsto (fun e => Z e i) (𝓝 0) (𝓝 (ISO.anglePoint (q i))) := by
    have hc : Continuous ISO.anglePoint := by unfold ISO.anglePoint; fun_prop
    exact hc.continuousAt.tendsto.comp (hshift i)
  have ht (i j : Fin n) : Tendsto (fun e => 1-U e i*U e j) (𝓝 0)
      (𝓝 (1-graphRoot E (q i)*graphRoot E (q j))) :=
    tendsto_const_nhds.sub ((hu i).mul (hu j))
  have hne (i j : Fin n) : 1-graphRoot E (q i)*graphRoot E (q j)≠0 :=
    norm_pos_iff.mp (hδ.trans_le (hd' i j))
  have hp (i j : Fin n) : Tendsto (fun e => H e i j) (𝓝 0) (𝓝 (graphPair E (q i) (q j))) := by
    have hZ := mul_ne_zero (Complex.exp_ne_zero (q i*I)) (Complex.exp_ne_zero (q j*I))
    exact (((hu i).mul (hu j)).neg.div ((hz i).mul (hz j)) hZ).mul
      ((((hz i).sub (hz j)).div (ht i j) (hne i j)).pow 2)
  let Q := fun e : ℝ => (U e,H e)
  have hlim : Tendsto Q (𝓝[>] 0) (𝓝 ((fun i => graphRoot E (q i)),fun i j => graphPair E (q i) (q j))) :=
    ((tendsto_pi_nhds.mpr hu).prodMk_nhds
      (tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hp i)))).mono_left nhdsWithin_le_nhds
  refine ⟨fun i => graphRoot E (q i),hu',hd',hb',mem_closure_of_tendsto hlim ?_⟩
  have hgap : ∀ᶠ e : ℝ in 𝓝[>] 0,∀ i j,1-U e i*U e j≠0 :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
      ((ht i j).eventually_ne (hne i j)).filter_mono nhdsWithin_le_nhds))
  have hZ : ∀ᶠ e : ℝ in 𝓝[>] 0,∀ i j,1-Z e i*Z e j≠0 :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => Noncollinear.eventual_angular_gap (q i) (q j)))
  filter_upwards [hgap,hZ] with e hge hze
  refine ⟨Z e,hze,?_⟩
  intro i j _
  change ISO.pairSquared (U e i) (U e j) (Z e i) (Z e j)=pairH (Z e i) (Z e j)*pairH (U e i) (U e j)
  simpa only [filledPair,one_mul] using weighted_pair_factor
    (graph_dispersion E (a e i)) (graph_dispersion E (a e j))
    (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (hge i j) (hze i j)

def graphZeros (l k : ℕ) (q : Fin (l+k) → ℂ) : ℂ :=
  ManuscriptCauchy.unordered (fun i j : Fin l =>
    (ISO.anglePoint (q (i.castAdd k))-ISO.anglePoint (q (j.castAdd k)))^2)

def graphFilled (l k : ℕ) (E : ℂ) (q : Fin (l+k) → ℂ) : ℂ :=
  fixedDividedBlock l k (fun i j => graphPair E (q i) (q j))
    (fun i j => graphDivided (E,q (i.castAdd k)) (E,q (j.castAdd k))) *
      ∏ i,ISO.oneBody (graphRoot E (q i))

theorem graph_factorization (l k : ℕ) (E : ℂ) (q : Fin (l+k) → ℂ) :
    ISO.actualPairs (fun i => graphRoot E (q i)) q * (∏ i,ISO.oneBody (graphRoot E (q i))) =
      graphZeros l k q * graphFilled l k E q := by
  change ManuscriptCauchy.unordered (fun i j => graphPair E (q i) (q j)) * _ = _
  rw [divided_block_identity l k (fun i => ISO.anglePoint (q (i.castAdd k)))
    (fun i j => graphPair E (q i) (q j))
    (fun i j => graphDivided (E,q (i.castAdd k)) (E,q (j.castAdd k)))
    (fun i j _ => graph_pair_split E _ _)]
  exact mul_assoc _ _ _

theorem divided_graph_continuous {p s : ℂ × ℂ} (hp : p∈ISO.transferDomain)
    (hs : s∈ISO.transferDomain) (hden : 1-ISO.transferAt p*ISO.transferAt s≠0) :
    ContinuousAt (fun t : (ℂ × ℂ) × (ℂ × ℂ) => graphDivided t.1 t.2) (p,s) := by
  let z:=fun t : ℂ × ℂ => ISO.anglePoint t.2
  have hz : Continuous z:=by unfold z ISO.anglePoint;fun_prop
  let r:=ISO.transferAt
  have h₁ : ContinuousAt (fun t : (ℂ × ℂ) × (ℂ × ℂ) => r t.1) (p,s):=
    ContinuousAt.comp (g:=ISO.transferAt) (f:=Prod.fst) (x:=(p,s))
      (ISO.transferAt_analytic (z:=p) hp).continuousAt continuousAt_fst
  have h₂ : ContinuousAt (fun t : (ℂ × ℂ) × (ℂ × ℂ) => r t.2) (p,s):=
    ContinuousAt.comp (g:=ISO.transferAt) (f:=Prod.snd) (x:=(p,s))
      (ISO.transferAt_analytic (z:=s) hs).continuousAt continuousAt_snd
  have hz1 : z p*z s≠0:=mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hA : ContinuousAt (fun t : (ℂ × ℂ) × (ℂ × ℂ) => -(r t.1*r t.2)/(z t.1*z t.2)) (p,s):=
    (h₁.mul h₂).neg.div ((hz.comp continuous_fst).continuousAt.mul (hz.comp continuous_snd).continuousAt) hz1
  exact hA.div ((continuousAt_const.sub (h₁.mul h₂)).pow 2) (pow_ne_zero 2 hden)

theorem compact_graph_factor_bounds {K : Set (ℂ × ℂ)} (hK : IsCompact K) (ha : K⊆ISO.transferDomain)
    {δ : ℝ} (hδ : 0<δ) (hg : ∀ p∈K,∀ s∈K,δ≤‖1-ISO.transferAt p*ISO.transferAt s‖) :
    ∃ U P Q : ℝ,(∀ p∈K,‖ISO.transferAt p‖≤U) ∧
      (∀ E q w : ℂ,(E,q)∈K → (E,w)∈K → ‖graphPair E q w‖≤P) ∧
      ∀ p∈K,∀ s∈K,‖graphDivided p s‖≤Q := by
  have hzd : Continuous (fun t : (ℂ × ℂ) × (ℂ × ℂ) => (ISO.anglePoint t.1.2-ISO.anglePoint t.2.2)^2) := by
    unfold ISO.anglePoint
    fun_prop
  have hdiv : ContinuousOn (fun t : (ℂ × ℂ) × (ℂ × ℂ) => graphDivided t.1 t.2) (K ×ˢ K) :=
    fun t ht => (divided_graph_continuous (ha ht.1) (ha ht.2) (norm_pos_iff.mp (hδ.trans_le (hg _ ht.1 _ ht.2)))).continuousWithinAt
  obtain ⟨P,hP⟩:=(hK.prod hK).bddAbove_image (hzd.continuousOn.mul hdiv).norm
  obtain ⟨Q,hQ⟩:=(hK.prod hK).bddAbove_image hdiv.norm
  have hr : ContinuousOn ISO.transferAt K:=fun p hp => (ISO.transferAt_analytic (ha hp)).continuousAt.continuousWithinAt
  obtain ⟨U,hU⟩:=hK.bddAbove_image hr.norm
  refine ⟨U,P,Q,fun p hp => hU ⟨p,hp,rfl⟩,?_,fun p hp z hz => hQ ⟨(p,z),⟨hp,hz⟩,rfl⟩⟩
  intro E q w hq hw
  rw [graph_pair_split]
  exact hP ⟨((E,q),(E,w)),⟨hq,hw⟩,rfl⟩

theorem compact_graph_filled {K : Set (ℂ × ℂ)} (hK : IsCompact K) (ha : K⊆ISO.transferDomain)
    {δ : ℝ} (hδ : 0<δ) (hg : ∀ p∈K, ∀ s∈K, δ≤‖1-ISO.transferAt p*ISO.transferAt s‖) :
    ∃ κ>0,∀ l : ℕ,∃ C>0,∀ k : ℕ,∀ E : ℂ,∀ q : Fin (l+k) → ℂ,
      (∀ i,(E,q i)∈K) → ‖graphFilled l k E q‖≤C^(l+k)*Real.exp (-κ*((l+k:ℕ):ℝ)^2) := by
  obtain ⟨U,P,Q,hU,hP,hQ'⟩:=compact_graph_factor_bounds hK ha hδ hg
  let M := max 1 (max U P)
  have hM : 1≤M := le_max_left _ _
  have hMpos : 0<M := zero_lt_one.trans_le hM
  let O := 2*M/δ
  have hO : 0<O := by dsimp [O]; positivity
  obtain ⟨_,_,κ,hκ,_,hblock⟩ := physical_pair_estimate (zero_le_one.trans hM) hδ
  refine ⟨κ,hκ,?_⟩
  intro l
  obtain ⟨C,hC,hb⟩ := hblock l Q
  refine ⟨C*O,mul_pos hC hO,?_⟩
  intro k E q hq
  let A := fun i j => graphPair E (q i) (q j)
  let F := fun i j : Fin l => graphDivided (E,q (i.castAdd k)) (E,q (j.castAdd k))
  have hur (i) : ‖graphRoot E (q i)‖≤M :=
    (hU _ (hq i)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hgr (i j) := hg _ (hq i) _ (hq j)
  have hh : isPairLimit M δ A := graph_pair_limit E q hδ hur hgr
    (fun i j _ => (hP E (q i) (q j) (hq i) (hq j)).trans
      ((le_max_right _ _).trans (le_max_right _ _))) (fun i => ha (hq i))
  have hf := hb k A hh F (fun i j _ => hQ' _ (hq _) _ (hq _))
  have hbody : ‖∏ i,ISO.oneBody (graphRoot E (q i))‖≤O^(l+k) := by
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ =>
      Negative.gaussian_one_bound hδ (hur i) (hgr i i))).trans_eq (by simp [O,div_pow])
  change ‖fixedDividedBlock l k A F * _‖≤_
  rw [norm_mul]
  exact (mul_le_mul hf hbody (norm_nonneg _) (by positivity)).trans_eq (by rw [mul_pow]; ring)

/-- A uniform complex neighborhood of every final graph comes before the
particle number and the block. The tube allows both energy and angle to vary. -/
theorem uniform_graph_filled {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ ε>0,∀ v : ℝ,0<v → v≤ε → ∃ ρ>0,∃ κ>0,∀ l : ℕ,∃ C>0,
      ∀ k : ℕ,∀ E : ℂ,∀ q : Fin (l+k) → ℂ,
      (∀ i, ∃ p∈ISO.siteGraphFamily a b, dist (E,q i) (ISO.graphEnergyAngle v p)≤ρ) →
      ‖graphFilled l k E q‖≤C^(l+k)*Real.exp (-κ*((l+k:ℕ):ℝ)^2) := by
  let K := ISO.siteGraphFamily a b
  have hK : IsCompact K := ISO.siteGraphFamily_compact a b
  have hA (p) (hp : p∈K) : ISO.graphBaseAdmitted p := ISO.siteGraphFamily_admitted ha hb hp
  obtain ⟨ε,hε,_,hgap⟩ := ISO.physical_contour_gaps hK hA
  refine ⟨ε,hε,?_⟩
  intro v hv hvε
  obtain ⟨ρ,hρ,δ,hδ,hprotect⟩ := hgap v hv hvε
  let S := ISO.graphEnergyAngle v '' K
  have hS : IsCompact S := hK.image_of_continuousOn
    (fun p hp => (ISO.graphEnergyAngle_continuousAt v (hA p hp)).continuousWithinAt)
  let T := (fun p : (ℂ × ℂ) × (ℂ × ℂ) => p.1+p.2) '' (S ×ˢ Metric.closedBall 0 ρ)
  have hT : IsCompact T := (hS.prod (isCompact_closedBall _ _)).image (by fun_prop)
  have hmem (z : ℂ × ℂ) : z∈T ↔ ∃ p∈K, dist z (ISO.graphEnergyAngle v p)≤ρ := by
    constructor
    · rintro ⟨⟨s,t⟩,⟨⟨p,hp,rfl⟩,ht⟩,rfl⟩
      refine ⟨p,hp,?_⟩
      simpa [dist_eq_norm] using ht
    · rintro ⟨p,hp,hh⟩
      refine ⟨(ISO.graphEnergyAngle v p,z-ISO.graphEnergyAngle v p),⟨⟨p,hp,rfl⟩,?_⟩,?_⟩
      · simpa [Metric.mem_closedBall,dist_eq_norm] using hh
      · simp
  have htU : T⊆ISO.transferDomain := by
    intro z hz
    obtain ⟨p,hp,hd⟩ := (hmem z).mp hz
    exact (hprotect p hp p hp z z hd hd).1
  have htG (z : ℂ × ℂ) (hz : z∈T) (w : ℂ × ℂ) (hw : w∈T) : δ≤‖1-ISO.transferAt z*ISO.transferAt w‖ := by
    obtain ⟨p,hp,hd⟩ := (hmem z).mp hz
    obtain ⟨s,hs,he⟩ := (hmem w).mp hw
    exact (hprotect p hp s hs z w hd he).2.2
  obtain ⟨κ,hκ,hblock⟩ := compact_graph_filled hT htU hδ htG
  refine ⟨ρ,hρ,κ,hκ,?_⟩
  intro l
  obtain ⟨C,hC,hb'⟩ := hblock l
  exact ⟨C,hC,fun k E q hq => hb' k E q (fun i => (hmem _).mpr (hq i))⟩

end
end LinIsing.UISDC.EqualRatio

/-! UISDC 1513–1519, 1540–1549. Physical angular differences on a
single Lipschitz graph, the fixed polynomial on the first ℓ labels, and
translation and scaling of the actual unrestricted product Gaussian. -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Set Complex Real Metric MeasureTheory
open IsingBulk.AnisoF002.Isotropic IsingBulk.AnisoF002.RegularTail IsingBulk.AnisoF002.NegativeHT.Angular
open _root_.BoundaryJets.Appendix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

theorem max_zero_dist (r s : ℝ) : |max r 0-max s 0|≤|r-s| := by
  rcases le_total r 0 with hr|hr <;> rcases le_total s 0 with hs|hs
  · simp [max_eq_right hr,max_eq_right hs]
  · rw [max_eq_right hr,max_eq_left hs,zero_sub,abs_neg,abs_of_nonneg hs,
      abs_of_nonpos (sub_nonpos.mpr (hr.trans hs))]
    linarith
  · rw [max_eq_left hr,max_eq_right hs,sub_zero,abs_of_nonneg hr,
      abs_of_nonneg (sub_nonneg.mpr (hs.trans hr))]
    linarith
  · simp [max_eq_left hr,max_eq_left hs]

theorem profile_lipschitz {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ K>0,∀ x∈Icc a b,∀ r s : ℝ,|ISO.contourProfile x r-ISO.contourProfile x s|≤K*|r-s| := by
  let M := fun x : ℝ => Real.pi/(Real.pi-ISO.endpointAngle x)
  have hM : ContinuousOn (fun x => |M x|) (Icc a b) := by
    intro x hx
    have hn := (sub_pos.mpr (ISO.endpointAngle_range (ha.trans_le hx.1) (hx.2.trans_lt hb)).2).ne'
    exact (continuousAt_const.div (continuousAt_const.sub
      (show ContinuousAt ISO.endpointAngle x by unfold ISO.endpointAngle; fun_prop)) hn).abs.continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hM
  let K := 1+2*(max 0 C)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro x hx r s
  let B := ISO.endpointAngle x
  let d₁ := max (r-B) 0-max (s-B) 0
  let d₂ := max (-r-B) 0-max (-s-B) 0
  have h₁ : |d₁|≤|r-s| := by simpa only [d₁,sub_sub_sub_cancel_right] using max_zero_dist (r-B) (s-B)
  have h₂ : |d₂|≤|r-s| := by
    have e : -r-B-(-s-B)= -(r-s) := by ring
    simpa only [d₂,e,abs_neg] using max_zero_dist (-r-B) (-s-B)
  have hdiff : |d₁-d₂|≤2*|r-s| := by
    have h := norm_sub_le d₁ d₂
    simp only [Real.norm_eq_abs] at h
    linarith
  have hco : |M x|≤max 0 C := (hC ⟨x,hx,rfl⟩).trans (le_max_right _ _)
  have he : ISO.contourProfile x r-ISO.contourProfile x s=(r-s)-M x*(d₁-d₂) := by
    dsimp [ISO.contourProfile,d₁,d₂,M,B]
    ring
  rw [he]
  have h := norm_sub_le (r-s) (M x*(d₁-d₂))
  simp only [Real.norm_eq_abs,abs_mul] at h
  calc _ ≤ |r-s| + |M x| * |d₁-d₂| := h
       _ ≤ |r-s| + max 0 C * (2 * |r-s|) := add_le_add le_rfl (mul_le_mul hco hdiff (abs_nonneg _) (le_max_left _ _))
       _ = _ := by dsimp only [K];ring

theorem graph_lipschitz {a b : ℝ} (ha : 0<a) (hb : b<2) (v : ℝ) :
    ∃ C>0,∀ x∈Icc a b,∀ c∈Icc (-Real.arccos (x/2)) 0,
      ∀ r∈ISO.angleWindow,∀ s∈ISO.angleWindow,
      ‖ISO.anglePoint (ISO.deformedAngle x r c v)-ISO.anglePoint (ISO.deformedAngle x s c v)‖≤C*|r-s| := by
  obtain ⟨K,hK,hprof⟩ := profile_lipschitz ha hb
  let P := ISO.siteGraphFamily a b
  have hC : ContinuousOn (fun p : ISO.GraphBase => ‖(ISO.graphEnergyAngle v p).2‖) P :=
    fun p hp => (ISO.graphEnergyAngle_continuousAt v (ISO.siteGraphFamily_admitted ha hb hp)).snd.norm.continuousWithinAt
  obtain ⟨M,hM⟩ := (ISO.siteGraphFamily_compact a b).bddAbove_image hC
  refine ⟨Real.exp M*(1+|v| * K),by positivity,?_⟩
  intro x hx c hc r hr s hs
  let q := fun r => ISO.deformedAngle x r c v
  have hm (r : ℝ) (h : r∈ISO.angleWindow) : q r*I∈closedBall (0:ℂ) M := by
    have hq := hM ⟨(x,c,r),⟨((x,c),r),⟨⟨hx,hc⟩,h⟩,rfl⟩,rfl⟩
    simpa [q,ISO.graphEnergyAngle,mem_closedBall,norm_mul] using hq
  have hd : ‖q r-q s‖≤(1+|v| * K)*|r-s| := by
    have he : (q r-q s).im=v*(ISO.contourProfile x r-ISO.contourProfile x s) := by
      simp [q,ISO.deformedAngle,Complex.mul_im]
      ring
    have hre : (q r-q s).re=r-s := by simp [q,ISO.deformedAngle,Complex.mul_re]
    have h := Complex.norm_le_abs_re_add_abs_im (q r-q s)
    rw [he,hre,abs_mul] at h
    calc _ ≤ |r-s| + |v| * |ISO.contourProfile x r-ISO.contourProfile x s| := h
         _ ≤ |r-s| + |v| * (K*|r-s|) := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hprof x hx r s) (abs_nonneg v))
         _ = _ := by ring
  have hder (z : ℂ) (hz : z∈closedBall (0:ℂ) M) : ‖deriv Complex.exp z‖≤Real.exp M := by
    rw [Complex.deriv_exp]
    exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by simpa [mem_closedBall] using hz))
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => Complex.differentiableAt_exp (x:=z)) hder
    (convex_closedBall (0:ℂ) M) (hm s hs) (hm r hr)
  change ‖Complex.exp (q r*I)-Complex.exp (q s*I)‖≤_
  rw [←sub_mul,norm_mul,norm_I,mul_one] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le).trans_eq (by ring))

theorem graph_retained_zeros {a b : ℝ} (ha : 0<a) (hb : b<2) (v : ℝ) :
    ∃ C>0,∀ x∈Icc a b,∀ c∈Icc (-Real.arccos (x/2)) 0,∀ l k : ℕ,
      ∀ r∈ISO.angularCube (l+k),‖graphZeros l k (ISO.graphAngles x c v r)‖≤
        C^(2*l.choose 2)*retainedVandermonde (l+k) l (Nat.le_add_right l k) r := by
  obtain ⟨C,hC,hb'⟩ := graph_lipschitz ha hb v
  refine ⟨C,hC,?_⟩
  intro x hx c hc l k r hr
  let q := ISO.graphAngles x c v r
  let z := fun i : Fin l => ISO.anglePoint (q (i.castAdd k))
  let t := fun i : Fin l => r (i.castAdd k)
  have he : graphZeros l k q=∏ ij∈indexPairs l,(z ij.1-z ij.2)^2 := by
    rw [graphZeros,←InteriorSite.pair_order,Negative.original_pair_order]
  rw [he,norm_prod]
  have hp (e : Fin l × Fin l) :
      ‖(z e.1-z e.2)^2‖≤C^2*(t e.1-t e.2)^2 := by
    have h := hb' x hx c hc _ (hr (e.1.castAdd k) (mem_univ _)) _ (hr (e.2.castAdd k) (mem_univ _))
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by rw [mul_pow,sq_abs])
  have hprod := Finset.prod_le_prod₀ (s:=indexPairs l) (fun i _ => norm_nonneg ((z i.1-z i.2)^2)) (fun i _ => hp i)
  refine hprod.trans_eq ?_
  simp only [Finset.prod_mul_distrib,Finset.prod_const,card_indexPairs,←pow_mul]
  rfl

def realGraphGaussian (N l : ℕ) (hl : l≤N) (t c : ℝ) (r : Fin N → ℝ) : ℝ :=
  Real.exp (-t*∑ i,(r i-c)^2)*retainedVandermonde N l hl r

theorem real_graph_gaussian_integral (N l : ℕ) (hl : l≤N) {t : ℝ} (ht : 0<t) (c : ℝ) :
    (∫ r : Fin N → ℝ, realGraphGaussian N l hl t c r) =
      (Real.sqrt t)⁻¹^(N+2*l.choose 2) *
        ((l.factorial:ℝ)*(Real.sqrt Real.pi)^N*partialMehtaProduct l) := by
  let u := Real.sqrt t
  have hu : 0<u := Real.sqrt_pos.mpr ht
  have hu2 : u^2=t := Real.sq_sqrt ht.le
  let F := fun r : Fin N → ℝ => Real.exp (-t*∑ i,(r i)^2)*retainedVandermonde N l hl r
  have htrans (r : Fin N → ℝ) :
      F (r+(fun _ => -c))=realGraphGaussian N l hl t c r := by
    have hV : retainedVandermonde N l hl (r+(fun _ => -c))=retainedVandermonde N l hl r :=
      vandermondeSquared_add (fun i : Fin l => r (Fin.castLE hl i)) (-c)
    simp only [F,realGraphGaussian,hV,Pi.add_apply,sub_eq_add_neg]
  have hshift := integral_add_right_eq_self (μ:=volume) F (fun _ => -c)
  simp_rw [htrans] at hshift
  rw [hshift]
  have he (r : Fin N → ℝ) : F r=u⁻¹^(2*l.choose 2)*ordinaryPartialGaussian N l hl (u • r) := by
    have hq : (∑ i,((u • r) i)^2)=t*∑ i,(r i)^2 := by
      simp only [Pi.smul_apply,smul_eq_mul,mul_pow,hu2,Finset.mul_sum]
    have hv : retainedVandermonde N l hl (u • r)=u^(2*l.choose 2)*retainedVandermonde N l hl r :=
      vandermonde_scaling (fun i : Fin l => r (Fin.castLE hl i)) u
    have hc : u⁻¹^(2*l.choose 2)*u^(2*l.choose 2)=1 := by rw [←mul_pow,inv_mul_cancel₀ hu.ne',one_pow]
    rw [ordinaryPartialGaussian,hq,hv]
    dsimp only [F]
    calc _ = (u⁻¹^(2*l.choose 2)*u^(2*l.choose 2)) * (Real.exp (-t*∑ i,r i^2)*retainedVandermonde N l hl r) := by rw [hc,one_mul]
         _ = _ := by rw [neg_mul]; ring
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume (ordinaryPartialGaussian N l hl) u (hR:=hu.le),
    Module.finrank_pi,Fintype.card_fin,smul_eq_mul,ordinary_partial_gaussian_integral]
  simp only [u,inv_pow,pow_add]
  ring

theorem real_graph_gaussian_cube_le (N l : ℕ) (hl : l≤N) {t : ℝ} (ht : 0<t) (c : ℝ) :
    (∫ r in ISO.angularCube N,realGraphGaussian N l hl t c r) ≤
      (Real.sqrt t)⁻¹^(N+2*l.choose 2) *
        ((l.factorial:ℝ)*(Real.sqrt Real.pi)^N*partialMehtaProduct l) := by
  have hM : 0<partialMehtaProduct l := by
    unfold partialMehtaProduct
    exact Finset.prod_pos (fun i _ => div_pos (by exact_mod_cast Nat.factorial_pos i.val) (by positivity))
  have hm := real_graph_gaussian_integral N l hl ht c
  have hi : Integrable (realGraphGaussian N l hl t c) := by
    by_contra h
    rw [integral_undef h] at hm
    exact (ne_of_lt (by positivity : (0:ℝ)<(Real.sqrt t)⁻¹^(N+2*l.choose 2)*
      ((l.factorial:ℝ)*(Real.sqrt Real.pi)^N*partialMehtaProduct l))) hm
  have hn (r : Fin N → ℝ) : 0≤realGraphGaussian N l hl t c r :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg (fun _ _ => sq_nonneg _))
  rw [←hm]
  exact setIntegral_le_integral hi (Filter.Eventually.of_forall hn)

end
end LinIsing.UISDC.EqualRatio

/-! UISDC 1507–1523 and 1534–1549. Differential changes on the
A-dependent energy disk are charged to the logarithmic derivative of
the actual transfer root. The vertical and tangential dissipations
are retained separately through the multiplication over particles. -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Set Complex Filter MeasureTheory Metric Fourier
open _root_.BoundaryJets.Appendix
open IsingBulk.AnisoF002.Isotropic IsingBulk.AnisoF002.RegularTail
open scoped Topology BigOperators
set_option maxHeartbeats 1400000

theorem product_graph_weights {n A B : ℕ} {E : ℂ} {q : Fin n → ℂ}
    (r : Fin n → ℝ) (c : ℝ) {a v y Q : ℝ} (_hQ : 0≤Q)
    (hs : ∀ i, ‖ISO.transferAt (E,q i)^A*ISO.anglePoint (q i)^B‖≤
      Q*Real.exp (-(A:ℝ)*a*(y+v*(r i-c)^2))) :
    ‖∏ i,ISO.transferAt (E,q i)^A*ISO.anglePoint (q i)^B‖≤
      Q^n*Real.exp (-a*(A:ℝ)*(n:ℝ)*y)*Real.exp (-(a*v)*(A:ℝ)*∑ i,(r i-c)^2) := by
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hs i)).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.exp_sum]
  have he :
      (∑ i : Fin n,-(A:ℝ)*a*(y+v*(r i-c)^2))=
        -a*(A:ℝ)*(n:ℝ)*y+ (-(a*v)*(A:ℝ)*∑ i,(r i-c)^2) := by
    have hsplit : (∑ i : Fin n,-(A:ℝ)*a*(y+v*(r i-c)^2))=
        ∑ i : Fin n, (-(A:ℝ)*a*y+(-(a*v)*(A:ℝ))*(r i-c)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsplit,Finset.sum_add_distrib]
    rw [Finset.mul_sum (s:=Finset.univ) (f:=fun i => (r i-c)^2)]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    congr 1
    ring
  rw [he,Real.exp_add]
  ring

theorem graph_density_split {N k : ℕ} (E : ℂ) (q : Fin (N+k) → ℂ) (A B : ℕ) :
    graphDensity A B E q = graphZeros N k q*graphFilled N k E q*
      ∏ i,ISO.transferAt (E,q i)^A*ISO.anglePoint (q i)^B := by
  rw [←graph_factorization]
  unfold graphDensity ISO.siteLiftDensity
  simp only [Finset.prod_mul_distrib]
  ring

/-- A vertical collar and the disk about each of its points are selected
before either particle count. Every stationary center with the indicated
slope is admissible, including both endpoint directions. -/
theorem actual_graph_density_bound {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ ε>0, ∃ α>0, ∀ v : ℝ, 0<v → v≤ε → ∃ Y>0,∃ H>0,∃ κ>0,
      ∀ l : ℕ, 0<l → ∃ C>0,∀ k A B : ℕ,∀ x∈Icc a b,
      ∀ c∈Icc (-Real.arccos (x/2)) 0, (A:ℝ)*ISO.phaseSlope x c=(B:ℝ) →
      ∀ y∈Icc 0 Y,∀ η : ℂ, ‖η‖≤H/(1+(A:ℝ)) →
      ∀ r∈ISO.angularCube (l+k),
      ‖ISO.graphJacobian x v r*graphDensity A B (ISO.energyHeight x y+η) (ISO.graphAngles x c v r)‖≤
        C^(l+k)*Real.exp (-κ*(((l+k:ℕ):ℝ))^2)*
        Real.exp (-α*(A:ℝ)*((l+k:ℕ):ℝ)*y)*
        realGraphGaussian (l+k) l (Nat.le_add_right l k) (α*v*A) c r := by
  let K := ISO.siteGraphFamily a b
  have hKA (p) (hp : p∈K) := ISO.siteGraphFamily_admitted ha hb hp
  obtain ⟨e,he,α,hα,hphase⟩ := ISO.physical_phase_estimate (ISO.siteCenters_compact a b)
    (fun _ h => ISO.siteCenters_interior ha hb h)
  obtain ⟨e',he',hT⟩ := ISO.graph_tube_transfer_bounds (ISO.siteGraphFamily_compact a b) hKA
  obtain ⟨e'',he'',hF⟩ := uniform_graph_filled ha hb
  refine ⟨min e (min e' e''),lt_min he (lt_min he' he''),α,hα,?_⟩
  intro v hv hvε
  have hve : v≤e := hvε.trans (min_le_left _ _)
  have hve' : v≤min e' e'' := hvε.trans (min_le_right _ _)
  obtain ⟨ρ,hρ,M,hM,hlog⟩ := hT v hv (hve'.trans (min_le_left _ _))
  obtain ⟨ρ',hρ',κ,hκ,hfill⟩ := hF v hv (hve'.trans (min_le_right _ _))
  let H := min ρ ρ'/3
  have hH : 0<H := div_pos (lt_min hρ hρ') (by norm_num)
  obtain ⟨J,hJ,hjac⟩ := ISO.uniform_graph_velocity ha hb v
  obtain ⟨Z,hZ,hzero⟩ := graph_retained_zeros ha hb v
  refine ⟨min e H,lt_min he hH,H,hH,κ,hκ,?_⟩
  intro l hl
  obtain ⟨F,hF,harr⟩ := hfill l
  let Z₀ := max 1 (Z^(2*l.choose 2))
  let Q := Real.exp (M*H)
  refine ⟨J*Z₀*F*Q,by dsimp [Z₀,Q]; positivity,?_⟩
  intro k A B x hx c hc hs y hy η hη r hr
  let n := l+k
  let E := ISO.energyHeight x y
  let q := ISO.graphAngles x c v r
  let U := fun i : Fin n => ISO.transferAt (E+η,q i)^A*ISO.anglePoint (q i)^B
  have hηH : ‖η‖≤H := hη.trans (div_le_self hH.le (le_add_of_nonneg_right (Nat.cast_nonneg A)))
  have hyH := hy.2.trans (min_le_right _ _)
  have hyₑ := hy.2.trans (min_le_left _ _)
  have hdist (i : Fin n) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      dist (E+(t:ℂ)*η,q i) (ISO.graphEnergyAngle v (x,c,r i))≤min ρ ρ' := by
    have hh := ISO.energy_segment_distance (x:=x) hy.1 η (q i) ht
    change dist (ISO.energyHeight x y+(t:ℂ)*η,q i) ((x:ℂ),q i)≤_
    exact hh.trans (by dsimp [H] at hηH hyH; linarith [lt_min hρ hρ'])
  have hK (i : Fin n) : (x,c,r i)∈K :=
    ⟨((x,c),r i),⟨⟨hx,hc⟩,hr i (mem_univ _)⟩,rfl⟩
  have hweight (i : Fin n) : ‖U i‖≤Q*Real.exp (-(A:ℝ)*α*(y+v*(r i-c)^2)) := by
    apply ISO.perturbed_site_weight hM.le hη
    · intro t ht
      have hh := hlog _ (hK i) _ ((hdist i t ht).trans (min_le_left _ _))
      exact ⟨hh.1,hh.2.1⟩
    · change ‖ISO.graphTransfer ((x,c,r i),(v,y))^A*ISO.anglePoint (ISO.deformedAngle x (r i) c v)^B‖≤_
      rw [ISO.graph_factor_norm ((x,c,r i),(v,y)) hs,Real.exp_le_exp]
      have hh := hphase (x,c) ⟨hx,hc⟩ (r i) (abs_le.mpr (hr i (mem_univ _))) v ⟨hv.le,hve⟩ y ⟨hy.1,hyₑ⟩
      nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) A)]
  have hU := product_graph_weights r c (Real.exp_pos (M*H)).le hweight
  have hf := harr k (E+η) q (fun i => ⟨(x,c,r i),hK i,
    by simpa only [Complex.ofReal_one,one_mul] using (hdist i 1 ⟨zero_le_one,le_rfl⟩).trans (min_le_right _ _)⟩)
  have hp := hzero x hx c hc l k r hr
  have hZpow : Z^(2*l.choose 2)≤Z₀^n :=
    (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by dsimp [n]; omega))
  have hvd : 0≤retainedVandermonde n l (Nat.le_add_right l k) r := vandermondeSquared_nonneg _
  have hz' := hp.trans (mul_le_mul_of_nonneg_right hZpow hvd)
  have hj := hjac x hx n r
  have hh := mul_le_mul hj (mul_le_mul (mul_le_mul hz' hf (norm_nonneg _) (by positivity))
    hU (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  rw [graph_density_split,norm_mul,norm_mul,norm_mul]
  apply hh.trans_eq
  simp only [realGraphGaussian,mul_pow,neg_mul]
  dsimp only [U,Q,n]
  set W := ∑ i,(r i-c)^2
  ring

theorem actual_fejer_phase {a b : ℝ} (ha : 0<a) (hb : b<2) (v : ℝ) :
    ∃ D>0,∀ N : ℕ,∀ x∈Icc a b,∀ c∈Icc (-Real.arccos (x/2)) 0,∀ r : Fin N → ℝ,
    ∀ aσ : ℝ, ((aσ:ℂ)+∑ i,ISO.graphAngles x c v r i).re=aσ+∑ i,r i ∧
      |((aσ:ℂ)+∑ i,ISO.graphAngles x c v r i).im|≤D*∑ i,|r i-c| := by
  obtain ⟨P,hP,hL⟩ := profile_lipschitz ha hb
  refine ⟨1+|v| * P,by positivity,?_⟩
  intro N x hx c hc r aσ
  have hc' := ISO.contourProfile_inner (ISO.siteCenters_interior ha hb (p:=(x,c)) ⟨hx,hc⟩).2.2.le
  constructor
  · simp [ISO.graphAngles,ISO.deformedAngle,Complex.mul_re]
  · have he : ((aσ:ℂ)+∑ i,ISO.graphAngles x c v r i).im=v*∑ i,(ISO.contourProfile x (r i)-c) := by
      rw [Finset.mul_sum]
      simp [ISO.graphAngles,ISO.deformedAngle,Complex.mul_im]
    rw [he,abs_mul]
    have h := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => (show |ISO.contourProfile x (r i)-c|≤P*|r i-c| by simpa only [hc'] using hL x hx (r i) c)))
    rw [←Finset.mul_sum] at h
    refine (mul_le_mul_of_nonneg_left h (abs_nonneg v)).trans ?_
    have hs : 0≤∑ i,|r i-c| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    nlinarith

theorem graph_fejer_localization {a b : ℝ} (ha : 0<a) (hb : b<2) (v : ℝ) {β : ℝ} (hβ : 0<β) :
    ∃ Q>0,∀ L A : ℕ,0<L → (L:ℝ)^2≤4*A → ∀ l k : ℕ,∀ x∈Icc a b,
      ∀ c∈Icc (-Real.arccos (x/2)) 0,∀ r : Fin (l+k)→ℝ,∀ aσ : ℝ,
        ‖fejerKernel L ((aσ:ℂ)+∑ i,ISO.graphAngles x c v r i)‖*
          realGraphGaussian (l+k) l (Nat.le_add_right l k) (β*A) c r ≤
        (4*Real.pi^2*L/(1+(L:ℝ)*periodDistance (aσ+((l+k:ℕ):ℝ)*c))^2)*
        Q^(l+k)*realGraphGaussian (l+k) l (Nat.le_add_right l k) ((β/2)*A) c r := by
  obtain ⟨D,hD,hph⟩ := actual_fejer_phase ha hb v
  let Q := Real.exp (2*(D+2)^2/β)
  refine ⟨Q,Real.exp_pos _,?_⟩
  intro L A hL hA l k x hx c hc r aσ
  have hp := hph (l+k) x hx c hc r aσ
  have hh := fejer_gaussian_localization hL (Nat.cast_nonneg (α:=ℝ) A) hβ hD.le hA r c aσ _ hp.1 hp.2
  have hV : 0≤retainedVandermonde (l+k) l (Nat.le_add_right l k) r := vandermondeSquared_nonneg _
  simpa only [realGraphGaussian,Q,neg_mul,mul_assoc] using (mul_le_mul_of_nonneg_right hh hV)

end
end LinIsing.UISDC.EqualRatio

/-! UISDC 1520–1565. A common analytic germ across the real interval, the
stationary contour for each individual direction, Fejér groups on their own
central contour, integration against the full partial Mehta measure, and
the continuous choice of branches on the A-dependent complex disk. -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Set Complex Filter MeasureTheory Metric Fourier
open _root_.BoundaryJets.Appendix
open IsingBulk.AnisoF002.Isotropic IsingBulk.AnisoF002.RegularTail
open scoped Topology BigOperators
set_option maxHeartbeats 1600000

def graphSector (neg : Bool) (n A : ℕ) (x v : ℝ) (E : ℂ) : ℂ :=
  primedSegmentSum A fun B => Angular.kernelSign neg ^ B * ISO.siteGraphCoefficient n A B x 0 v E

theorem common_graph_disk {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ e>0,∀ v : ℝ, 0<v → v≤e → ∃ R>0,
      ∀ x∈Icc a b, ∀ n A B : ℕ,∀ c∈Icc (-Real.arccos (x/2)) 0,
        AnalyticOnNhd ℂ (ISO.siteGraphCoefficient n A B x c v) (ball (x:ℂ) R) ∧
        EqOn (ISO.siteGraphCoefficient n A B x 0 v) (ISO.siteGraphCoefficient n A B x c v) (ball (x:ℂ) R) ∧
        EqOn (ISO.siteGraphCoefficient n A B x c v) (ISO.siteCoefficient n A B) (ball (x:ℂ) R∩ISO.openUpper) := by
  obtain ⟨e,he,hg⟩ := ISO.physical_site_disk_germs ha hb
  refine ⟨e,he,?_⟩
  intro v hv hve
  obtain ⟨R,hR,hD⟩ := hg v hv hve
  refine ⟨R,hR,?_⟩
  intro x hx n A B c hc
  obtain ⟨hf,hfr,_⟩ := hD x hx c hc n A B
  have h₀ : (0:ℝ)∈Icc (-Real.arccos (x/2)) 0 := ⟨neg_nonpos.mpr (Real.arccos_nonneg _),le_rfl⟩
  obtain ⟨h0,h0r,_⟩ := hD x hx 0 h₀ n A B
  let z := ISO.energyHeight x (R/2)
  have hzb : z∈ball (x:ℂ) R := by
    change dist (ISO.energyHeight x (R/2)) (x:ℂ)<R
    rw [←ISO.energyHeight_zero x,ISO.dist_energyHeight,sub_zero,abs_of_pos (half_pos hR)]
    exact half_lt_self hR
  have hzu : z∈ISO.openUpper := by change 0<z.im; rw [ISO.energyHeight_im]; exact half_pos hR
  refine ⟨hf,h0.eqOn_of_preconnected_of_eventuallyEq hf (convex_ball _ _).isPreconnected hzb ?_,hfr⟩
  filter_upwards [(isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds
    (show z∈ball (x:ℂ) R∩ISO.openUpper from ⟨hzb,hzu⟩)] with w hw
  exact (h0r hw).trans (hfr hw).symm

theorem neg_sign_norm (neg : Bool) (B : ℕ) : ‖Angular.kernelSign neg^B‖=1 := by
  cases neg <;> simp [Angular.kernelSign]

theorem graph_sector_analytic {x v R : ℝ} {n A : ℕ} (neg : Bool)
    (hg : ∀ B : ℕ, AnalyticOnNhd ℂ (ISO.siteGraphCoefficient n A B x 0 v) (ball (x:ℂ) R)) :
    AnalyticOnNhd ℂ (graphSector neg n A x v) (ball (x:ℂ) R) := by
  intro E hE
  unfold graphSector primedSegmentSum
  exact Finset.analyticAt_fun_sum _ (fun B _ => analyticAt_const.mul (analyticAt_const.mul (hg B E hE)))

theorem graph_sector_agrees {x v R : ℝ} {n A : ℕ} (neg : Bool)
    (hg : ∀ B : ℕ,EqOn (ISO.siteGraphCoefficient n A B x 0 v) (ISO.siteCoefficient n A B)
      (ball (x:ℂ) R ∩ ISO.openUpper)) :
    EqOn (graphSector neg n A x v) (signedSector neg n A) (ball (x:ℂ) R∩ISO.openUpper) := by
  intro E hE
  unfold graphSector signedSector primedSegmentSum
  apply Finset.sum_congr rfl
  intro B _
  exact congrArg (fun w : ℂ => (if B=0 ∨ B=A then 1/2 else 1)*(Angular.kernelSign neg^B*w)) (hg B hE)

def gaussianMass (n l : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt t)⁻¹^(n+2*l.choose 2) *
    ((l.factorial:ℝ)*(Real.sqrt Real.pi)^n*partialMehtaProduct l)

theorem graph_cubature_gaussian {x c v K t : ℝ} (hK : 0≤K) (ht : 0<t)
    (n l : ℕ) (hl : l≤n) (F : (Fin n→ℂ)→ℂ)
    (hf : ∀ r∈ISO.angularCube n, ‖ISO.graphJacobian x v r*F (ISO.graphAngles x c v r)‖≤
      K*realGraphGaussian n l hl t c r) :
    ‖ISO.graphCubature x c v F‖≤K*gaussianMass n l t := by
  have cg : Continuous (realGraphGaussian n l hl t c) := by
    unfold realGraphGaussian retainedVandermonde vandermondeSquared
    fun_prop
  have hi : IntegrableOn (fun r => K*realGraphGaussian n l hl t c r) (ISO.angularCube n) volume :=
    (continuous_const.mul cg).continuousOn.integrableOn_compact (ISO.cube_compact n)
  have hh := norm_integral_le_of_norm_le (μ:=volume.restrict (ISO.angularCube n)) hi
    ((ae_restrict_mem (ISO.cube_compact n).measurableSet).mono (fun r hr => hf r hr))
  change ‖∫ r in ISO.angularCube n,ISO.graphJacobian x v r*F (ISO.graphAngles x c v r)‖≤_
  rw [integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (real_graph_gaussian_cube_le n l hl ht c) hK)

theorem gaussian_halving {n l : ℕ} (hl : l≤n) {t : ℝ} (ht : 0≤t) (c : ℝ) (r : Fin n→ℝ) :
    realGraphGaussian n l hl t c r≤realGraphGaussian n l hl (t/2) c r := by
  apply mul_le_mul_of_nonneg_right _ (vandermondeSquared_nonneg _)
  apply Real.exp_le_exp.mpr
  have h : 0≤∑ i,(r i-c)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  nlinarith [mul_nonneg ht h]

def siteNormalization (n : ℕ) : ℝ := ((n.factorial:ℝ)*(2*Real.pi)^n)⁻¹

theorem norm_site_normalization (n : ℕ) :
    ‖((n.factorial:ℂ)*(2*(Real.pi:ℂ))^n)⁻¹‖=siteNormalization n := by
  have he : ((n.factorial:ℂ)*(2*(Real.pi:ℂ))^n)=(((n.factorial:ℝ)*(2*Real.pi)^n:ℝ):ℂ) := by norm_cast
  rw [norm_inv,he,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rfl

theorem normalization_mass (n l : ℕ) {t A : ℝ} (ht : 0<t) (_hA : 0<A) :
    siteNormalization n*gaussianMass n l (t*A)=
      ((Real.sqrt t)⁻¹^(2*l.choose 2)*(l.factorial:ℝ)*partialMehtaProduct l) *
      (Real.sqrt Real.pi/(2*Real.pi*Real.sqrt t))^n /
      (n.factorial:ℝ) * (Real.sqrt A)⁻¹^(n+2*l.choose 2) := by
  rw [siteNormalization,gaussianMass,Real.sqrt_mul ht.le]
  simp only [mul_inv_rev,mul_pow,pow_add,div_eq_mul_inv,inv_pow]
  ring

/-- The exact common scalar and Gaussian mass apply to a site and to each
finite interior group. The same K includes the retained physical Jacobian. -/
theorem graph_site_and_group {x c v C κ α y A₀ : ℝ} {l k A B : ℕ}
    (hC : 0<C) (hα : 0<α) (hv : 0<v) (hA : 0<A) (hA₀ : A₀=(A:ℝ))
    (E : ℂ) (hbase : ∀ r∈ISO.angularCube (l+k),
      ‖ISO.graphJacobian x v r*graphDensity A B E (ISO.graphAngles x c v r)‖≤
        C^(l+k)*Real.exp (-κ*(((l+k:ℕ):ℝ))^2)*Real.exp (-α*A₀*((l+k:ℕ):ℝ)*y)*
          realGraphGaussian (l+k) l (Nat.le_add_right l k) (α*v*A₀) c r) :
    let n := l+k
    let K := C^n*Real.exp (-κ*(n:ℝ)^2)*Real.exp (-α*A₀*(n:ℝ)*y)
    let t := α*v/2*A₀
    ‖ISO.siteGraphCoefficient n A B x c v E‖≤siteNormalization n*K*gaussianMass n l t ∧
    ∀ L : ℕ,∀ neg : Bool,∀ Q : ℝ,0<Q →
      (∀ r : Fin n → ℝ,
        ‖fejerKernel L ((Angular.momentAngle neg:ℂ)+∑ i,ISO.graphAngles x c v r i)‖*
          realGraphGaussian n l (Nat.le_add_right l k) (α*v*A₀) c r ≤
        fejerCenterWeight L n (Angular.momentAngle neg) c*Q^n*
          realGraphGaussian n l (Nat.le_add_right l k) t c r) →
      ‖((n.factorial:ℂ)*(2*(Real.pi:ℂ))^n)⁻¹ * Angular.kernelSign neg^B *
        ISO.graphCubature x c v (fun q : Fin n→ℂ => graphDensity A B E q*
          fejerKernel L ((Angular.momentAngle neg:ℂ)+∑ i,q i))‖≤
        siteNormalization n*K*Q^n*gaussianMass n l t*fejerCenterWeight L n (Angular.momentAngle neg) c := by
  subst A₀
  intro n K t
  have ht : 0<t := by dsimp [t]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  have hN : 0≤siteNormalization n := by unfold siteNormalization; positivity
  constructor
  · have hh := graph_cubature_gaussian hK.le ht n l (Nat.le_add_right l k)
      (graphDensity A B E) (fun r hr => (hbase r hr).trans (mul_le_mul_of_nonneg_left
        (by convert gaussian_halving (Nat.le_add_right l k) (by positivity : 0≤α*v*(A:ℝ)) c r using 1
            congr 2
            ring) hK.le))
    rw [ISO.siteGraphCoefficient,norm_mul,norm_site_normalization]
    exact (mul_le_mul_of_nonneg_left hh hN).trans_eq (by ring)
  · intro L neg Q hQ hloc
    let G := fejerCenterWeight L n (Angular.momentAngle neg) c
    have hG : 0≤G := fejerCenterWeight_nonneg _ _ _ _
    have hh := graph_cubature_gaussian (show 0≤K*G*Q^n by positivity) ht n l (Nat.le_add_right l k)
      (fun q : Fin n→ℂ => graphDensity A B E q*fejerKernel L ((Angular.momentAngle neg:ℂ)+∑ i,q i)) (by
        intro r hr
        let W := fejerKernel L ((Angular.momentAngle neg:ℂ)+∑ i,ISO.graphAngles x c v r i)
        rw [←mul_assoc,norm_mul]
        have h₁ := mul_le_mul_of_nonneg_right (hbase r hr) (norm_nonneg W)
        have h₂ := mul_le_mul_of_nonneg_left (hloc r) hK.le
        change _≤K*G*Q^n*realGraphGaussian n l _ t c r
        calc _ ≤ (K*realGraphGaussian n l _ (α*v*A) c r)*‖W‖ := h₁
             _ = K*(‖W‖*realGraphGaussian n l _ (α*v*A) c r) := by ring
             _ ≤ _ := h₂.trans_eq (by dsimp only [G]; ring))
    rw [norm_mul,norm_mul,norm_site_normalization,neg_sign_norm,mul_one]
    exact (mul_le_mul_of_nonneg_left hh hN).trans_eq (by dsimp [G]; ring)

def shellExponent (n l : ℕ) : ℝ := ((n:ℝ)-1+2*(l.choose 2:ℝ))/2

theorem sqrt_shell_power {A : ℝ} (hA : 0<A) (n l : ℕ) :
    Real.sqrt A*(Real.sqrt A)⁻¹^(n+2*l.choose 2) = A^(-shellExponent n l) := by
  have he : (Real.sqrt A)⁻¹^(n+2*l.choose 2) =
      A^(-((n:ℝ)+2*(l.choose 2:ℝ))/2) := by
    rw [inv_pow,Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul hA.le,←Real.rpow_neg hA.le]
    congr 1
    push_cast
    ring
  rw [he,Real.sqrt_eq_rpow,←Real.rpow_add hA]
  unfold shellExponent
  congr 1
  ring

theorem physical_sector_disk_envelope {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ v>0,∃ R>0,∃ Y>0,∃ H>0,∃ κ>0,∃ α>0,
      ∀ l : ℕ,0<l → ∃ C>0,∀ k A : ℕ,0<A → ∀ neg : Bool,∀ x∈Icc a b,
        AnalyticOnNhd ℂ (graphSector neg (l+k) A x v) (ball (x:ℂ) R) ∧
        EqOn (graphSector neg (l+k) A x v) (signedSector neg (l+k) A) (ball (x:ℂ) R∩ISO.openUpper) ∧
        ∀ y∈Icc 0 Y,∀ η : ℂ, ‖η‖≤H/(1+(A:ℝ)) →
        ISO.energyHeight x y+η∈ball (x:ℂ) R ∧
        ‖graphSector neg (l+k) A x v (ISO.energyHeight x y+η)‖≤
          C^(l+k)/((l+k).factorial:ℝ)*Real.exp (-κ*(((l+k:ℕ):ℝ))^2)*
            (A:ℝ)^(-shellExponent (l+k) l)*Real.exp (-α*(A:ℝ)*y) := by
  classical
  obtain ⟨e,he,α,hα,hD⟩ := actual_graph_density_bound ha hb
  obtain ⟨e',he',hDisk⟩ := common_graph_disk ha hb
  obtain ⟨e'',he'',_,hG⟩ := ISO.physical_contour_gaps (ISO.siteGraphFamily_compact a b)
    (fun _ hp => ISO.siteGraphFamily_admitted ha hb hp)
  let v := min e (min e' e'')/2
  have hv : 0<v := half_pos (lt_min he (lt_min he' he''))
  have hv' : v≤min e (min e' e'') := (half_lt_self (lt_min he (lt_min he' he''))).le
  obtain ⟨Y,hY,H,hH,κ,hκ,hDensity⟩ := hD v hv (hv'.trans (min_le_left _ _))
  obtain ⟨R,hR,hDg⟩ := hDisk v hv ((hv'.trans (min_le_right _ _)).trans (min_le_left _ _))
  obtain ⟨ρ,hρ,δ,hδ,hprotect⟩ := hG v hv ((hv'.trans (min_le_right _ _)).trans (min_le_right _ _))
  let T := min R ρ/4
  have hT : 0<T := div_pos (lt_min hR hρ) (by norm_num)
  obtain ⟨D,hD,hLip⟩ := Fourier.physical_slope_lipschitz ha hb
  obtain ⟨Q,hQ,hloc⟩ := graph_fejer_localization ha hb v (mul_pos hα hv)
  let Q₀ := max 1 Q
  let β := α*v/2
  have hβ : 0<β := half_pos (mul_pos hα hv)
  let s := Real.sqrt Real.pi/(2*Real.pi*Real.sqrt β)
  have hs : 0<s := by dsimp [s]; positivity
  refine ⟨v,hv,R,hR,min Y T,lt_min hY hT,min H T,lt_min hH hT,κ,hκ,α,hα,?_⟩
  intro l hl
  obtain ⟨C,hC,hbase⟩ := hDensity l hl
  let c₀ := (Real.sqrt β)⁻¹^(2*l.choose 2)*(l.factorial:ℝ)*partialMehtaProduct l
  have hM : 0<partialMehtaProduct l := by
    unfold partialMehtaProduct
    exact Finset.prod_pos (fun i _ => div_pos (by exact_mod_cast Nat.factorial_pos i.val) (by positivity))
  have hc₀ : 0<c₀ := by dsimp [c₀]; positivity
  let P := max 1 (2*c₀*fejerSectorConstant D)
  let C' := P*(7*C*Q₀*s)
  have hQ₀ : 0<Q₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C',by dsimp only [C',P]; positivity,?_⟩
  intro k A hA neg x hx
  let n := l+k
  have hn : 1≤n := by dsimp [n]; omega
  have hAr : 0<(A:ℝ) := by exact_mod_cast hA
  let L := ⌈Real.sqrt (A:ℝ)⌉₊
  obtain ⟨hL,hL₁,hL₂,hL₃⟩ := fejer_ceil_sqrt_scale (A:=(A:ℝ)) (by exact_mod_cast hA)
  have hzero : (0:ℝ)∈Icc (-Real.arccos (x/2)) 0 := ⟨neg_nonpos.mpr (Real.arccos_nonneg _),le_rfl⟩
  refine ⟨graph_sector_analytic neg (fun B => (hDg x hx n A B 0 hzero).1),
    graph_sector_agrees neg (fun B => (hDg x hx n A B 0 hzero).2.2),?_⟩
  intro y hy η hη
  let E := ISO.energyHeight x y+η
  have hη' : ‖η‖≤min H T := hη.trans (div_le_self (lt_min hH hT).le (le_add_of_nonneg_right (Nat.cast_nonneg A)))
  have hdist : dist E (x:ℂ)<min R ρ := by
    calc dist E (x:ℂ) ≤ ‖η‖+y := by
           apply (dist_triangle E (ISO.energyHeight x y) (x:ℂ)).trans_eq
           rw [dist_eq_norm,show E-ISO.energyHeight x y=η by dsimp[E]; ring,←ISO.energyHeight_zero x,
             ISO.dist_energyHeight,sub_zero,abs_of_nonneg hy.1]
         _ < min R ρ := by
           have h₁ := hη'.trans (min_le_right _ _)
           have h₂ := hy.2.trans (min_le_right _ _)
           dsimp [T] at h₁ h₂
           linarith [lt_min hR hρ]
  have hEB : E∈ball (x:ℂ) R := hdist.trans_le (min_le_left _ _)
  refine ⟨hEB,?_⟩
  let K := C^n*Real.exp (-κ*(n:ℝ)^2)*Real.exp (-α*A*(n:ℝ)*y)
  let U := siteNormalization n*K*Q₀^n*gaussianMass n l (β*A)
  have hN : 0≤siteNormalization n := by unfold siteNormalization; positivity
  have hK : 0≤K := by dsimp [K]; positivity
  have hmass : 0≤gaussianMass n l (β*A) := by unfold gaussianMass; positivity
  have hU : 0≤U := by dsimp only [U]; positivity
  have hNQ : (1:ℝ)≤Q₀^n := one_le_pow₀ (le_max_left _ _)
  let F := fun B => ISO.siteGraphCoefficient n A B x 0 v E
  let w := fun B : ℕ => sectorEndpointWeight A B*Angular.kernelSign neg^B
  have hw (B : ℕ) (_h : B≤A) : ‖w B‖≤1 := by
    simpa only [w,norm_mul,neg_sign_norm,mul_one] using sectorEndpointWeight_norm_le A B
  have Hg (B : ℕ) (c : ℝ) (hc : c∈Icc (-Real.arccos (x/2)) 0)
      (hsl : (A:ℝ)*ISO.phaseSlope x c=(B:ℝ)) :=
    graph_site_and_group hC hα hv hA (A₀:=(A:ℝ)) rfl E
      (hbase k A B x hx c hc hsl y ⟨hy.1,hy.2.trans (min_le_left _ _)⟩ η
        (hη.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))))
  have hF (B : ℕ) (hBA : B≤A) : ‖F B‖≤U := by
    obtain ⟨c,hc,_,hcB⟩ := ISO.site_centers_full_slope (ha.trans_le hx.1) (hx.2.trans_lt hb)
      (show (B:ℝ)/(A:ℝ) ∈ Icc (0:ℝ) 1 from ⟨by positivity,(div_le_one hAr).mpr (by exact_mod_cast hBA)⟩)
    have hsl : (A:ℝ)*ISO.phaseSlope x c=(B:ℝ) := by rw [hcB]; field_simp
    change ‖ISO.siteGraphCoefficient n A B x 0 v E‖≤_
    rw [(hDg x hx n A B c hc).2.1 hEB]
    refine (Hg B c hc hsl).1.trans ?_
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (mul_nonneg hN hK) hNQ) hmass
  obtain ⟨cs,hcs⟩ := physical_centers_exist ha hb hx (A:=A) (L:=L) hA
  have hGk (k' : ℕ) (hk : k'∈fejerInteriorGroups A L) :
      ‖∑ B∈Finset.range (A+1),(fejerHat L ((B:ℝ)-(k':ℝ)*(L:ℝ)):ℂ)*w B*F B‖≤
        U*fejerCenterWeight L n (Angular.momentAngle neg) (cs k') := by
    let m := k'*L
    let c := cs k'
    obtain ⟨hc,hslope⟩ := hcs k' hk
    obtain ⟨hm,hmA⟩ := (Finset.mem_filter.mp hk).2
    have hs' : (A:ℝ)*ISO.phaseSlope x c=(m:ℝ) := by rw [hslope]; dsimp[m]; push_cast; field_simp
    have hg (r : Fin n→ℝ) (hr : r∈ISO.angularCube n) (i j : Fin n) :
        (E,ISO.graphAngles x c v r i)∈ISO.transferDomain ∧
          1-ISO.transferAt (E,ISO.graphAngles x c v r i)*ISO.transferAt (E,ISO.graphAngles x c v r j)≠0 := by
      let P := fun i : Fin n => (x,c,r i)
      let Z := fun i : Fin n => (E,ISO.graphAngles x c v r i)
      have hP (i : Fin n) : P i∈ISO.siteGraphFamily a b :=
        ⟨((x,c),r i),⟨⟨hx,hc⟩,hr i (mem_univ _)⟩,rfl⟩
      have hd (i : Fin n) : dist (Z i) (ISO.graphEnergyAngle v (P i))≤ρ := by
        simpa only [Z,P,ISO.graphEnergyAngle,ISO.graphAngles,Prod.dist_eq,dist_self,
          max_eq_left (dist_nonneg : 0≤dist E (x:ℂ))] using hdist.le.trans (min_le_right _ _)
      have hh := hprotect _ (hP i) _ (hP j) _ _ (hd i) (hd j)
      exact ⟨hh.1,norm_pos_iff.mp (hδ.trans_le hh.2.2)⟩
    have heq : (∑ B∈Finset.range (A+1),(fejerHat L ((B:ℝ)-(k':ℝ)*(L:ℝ)):ℂ)*w B*F B)=
        ∑ B∈Finset.range (A+1),(fejerHat L ((B:ℝ)-(m:ℝ)):ℂ)*sectorEndpointWeight A B*
          Angular.kernelSign neg^B*ISO.siteGraphCoefficient n A B x c v E := by
      apply Finset.sum_congr rfl
      intro B _
      simp only [w,F,(hDg x hx n A B c hc).2.1 hEB,m,Nat.cast_mul]
      ring
    rw [heq,signed_group_graph (ha.trans_le hx.1) (hx.2.trans_lt hb) hL hm hmA E neg
      (fun r hr i => (hg r hr i i).1) (fun r hr i j => (hg r hr i j).2)]
    have HH := (Hg m c hc hs').2 L neg Q hQ (fun r => hloc L A hL hL₂ l k x hx c hc r _)
    refine HH.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ.le (le_max_right _ _) _) (mul_nonneg hN hK)) hmass)
      (fejerCenterWeight_nonneg _ _ _ _)
  have hσ : |Angular.momentAngle neg|≤Real.pi := by cases neg <;> simp [Angular.momentAngle,Real.pi_pos.le]
  have hsum := fejer_sector_sum_bound hA hL hn hD hU hL₁ hσ w F (ISO.phaseSlope x) cs hw hF
    (fun i hi => by rw [abs_of_nonpos (hcs i hi).1.2]; linarith [Real.arccos_le_pi (x/2),(hcs i hi).1.1])
    (fun i hi => (hcs i hi).2)
    (fun i hi j hj => hLip x hx _ (hcs i hi).1 _ (hcs j hj).1) hGk
  have hhat : graphSector neg n A x v E=∑ B∈Finset.range (A+1),w B*F B := by
    unfold graphSector primedSegmentSum
    apply Finset.sum_congr rfl
    intro B _
    dsimp [w,F,sectorEndpointWeight]
    ring
  rw [hhat]
  have hpc := fejerSectorConstant_pos D
  have hsc : fejerSectorCost D n≤(7:ℝ)^n*fejerSectorConstant D :=
    (fejerSectorCost_le hn D).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast fejer_card_cost_pow hn) hpc.le)
  have hfinal := mul_le_mul (mul_le_mul_of_nonneg_right hL₃ hU) hsc
    (by unfold fejerSectorCost; positivity [fejerLatticeMass_pos]) (by positivity : 0≤2*Real.sqrt (A:ℝ)*U)
  have hm := normalization_mass n l hβ hAr
  change siteNormalization n*gaussianMass n l (β*(A:ℝ))=c₀*s^n/(n.factorial:ℝ)*
    (Real.sqrt (A:ℝ))⁻¹^(n+2*l.choose 2) at hm
  have hcoeff : 2*c₀*fejerSectorConstant D≤P^n :=
    (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))
  have hy' : Real.exp (-α*(A:ℝ)*(n:ℝ)*y)≤Real.exp (-α*(A:ℝ)*y) := by
    apply Real.exp_le_exp.mpr
    have hnr : (1:ℝ)≤n := by exact_mod_cast hn
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hα.le hAr.le) hy.1) (sub_nonneg.mpr hnr)]
  let Z := (7*C*Q₀*s)^n/(n.factorial:ℝ)*Real.exp (-κ*(n:ℝ)^2)*(A:ℝ)^(-shellExponent n l)
  have hZ : 0≤Z := by dsimp [Z]; positivity
  refine (hsum.trans hfinal).trans ?_
  calc 2*Real.sqrt (A:ℝ)*U*((7:ℝ)^n*fejerSectorConstant D) =
      (2*fejerSectorConstant D)*(7*C*Q₀)^n*Real.exp (-κ*(n:ℝ)^2)*
        Real.exp (-α*(A:ℝ)*(n:ℝ)*y)*Real.sqrt (A:ℝ)*
        (siteNormalization n*gaussianMass n l (β*A)) := by
          dsimp only [U,K]
          rw [mul_pow,mul_pow]
          ring
       _ = (2*c₀*fejerSectorConstant D)*Z*Real.exp (-α*(A:ℝ)*(n:ℝ)*y) := by
          rw [hm]
          dsimp only [Z]
          rw [←sqrt_shell_power hAr,mul_pow]
          ring
       _ ≤ P^n*Z*Real.exp (-α*(A:ℝ)*y) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcoeff hZ) hy' (Real.exp_pos _).le (by positivity)
       _ = _ := by dsimp only [Z,C',n]; rw [mul_pow]; ring

end
end LinIsing.UISDC.EqualRatio

