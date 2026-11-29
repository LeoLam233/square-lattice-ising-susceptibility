import IsingCommon.UISDCNoncollinearModulus
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv

/-! UISDC 1344–1355. Uniformly summable horizontal derivatives
differentiate the actual boundary trace on the real interval. -/
namespace LinIsing.UISDC.Collar
noncomputable section
open Set Filter Complex Metric BoundaryJets.Tails Noncollinear
open scoped Topology BigOperators

theorem horizontal_double_derivative {a b : ℝ} {G H : ℕ→ℕ→ℝ→ℂ} {W A B : ℕ→ℝ}
    (hW : Summable W) (hA : Summable A) (hB : Summable B)
    (hd : ∀ N l x,x∈Ioo a b → HasDerivAt (G N l) (H N l x) x)
    (h0 : ∀ N l x,x∈Ioo a b → ‖G N l x‖≤W N*A l)
    (h1 : ∀ N l x,x∈Ioo a b → ‖H N l x‖≤W N*B l) {x : ℝ} (hx : x∈Ioo a b) :
    HasDerivAt (fun t=>∑' N,∑' l,G N l t) (∑' N,∑' l,H N l x) x := by
  have inner (N : ℕ) (u : ℝ) (hu : u∈Ioo a b) :
      HasDerivAt (fun t=>∑' l,G N l t) (∑' l,H N l u) u :=
    hasDerivAt_tsum_of_isPreconnected (hB.mul_left (W N)) isOpen_Ioo isPreconnected_Ioo
      (fun l z hz=>hd N l z hz) (fun l z hz=>h1 N l z hz) hu
      (.of_norm_bounded (hA.mul_left (W N)) (fun l=>h0 N l u hu)) hu
  have bound (N : ℕ) (u : ℝ) (hu : u∈Ioo a b) : ‖∑' l,H N l u‖≤W N*∑' l,B l :=
    tsum_of_norm_bounded (hB.hasSum.mul_left (W N)) (fun l=>h1 N l u hu)
  have base (N : ℕ) : ‖∑' l,G N l x‖≤W N*∑' l,A l :=
    tsum_of_norm_bounded (hA.hasSum.mul_left (W N)) (fun l=>h0 N l x hx)
  exact hasDerivAt_tsum_of_isPreconnected (hW.mul_right _) isOpen_Ioo isPreconnected_Ioo
    inner bound hx (.of_norm_bounded (hW.mul_right _) base) hx

theorem physical_horizontal_tail_derivative {d : ℕ} (F : Family d) (hF : Admissible F)
    {K : Set (Fin d→ℂ)} (hK : IsCompact K) (hKP : K⊆parameterSet F)
    {m j : ℕ} (hm : 2≤m) (hj : 2*(j+1)<(m+2)^2-3)
    {η : Fin d→ℂ} (hη : η∈K) {x : ℝ} (hx : x∈Ioo F.a F.b) :
    HasDerivAt (fun b : ℝ=>retainedTrace F (m+2) [] j ((b:ℂ),η))
      (retainedTrace F (m+2) [] (j+1) ((x:ℂ),η)) x := by
  let n:=m+2
  let e:=transferExponent (m+1) n-(j:ℝ)
  have he : 2<e := by
    have h:=transfer_exponent_lt_neg_one (by omega : 2≤m+2) le_rfl hj
    rw [←transferExponent_minimum (m:=m+1)] at h
    push_cast at h
    dsimp only [e,n]
    linarith
  let P : ℕ→ℝ:=fun l=>((l+1:ℕ):ℝ)^(-e)
  let Q : ℕ→ℝ:=fun l=>((l+1:ℕ):ℝ)^(1-e)
  have hP : Summable P:=transfer_pseries_summable (by linarith : 1<e)
  have hQ : Summable Q:=by
    have h:=transfer_pseries_summable (by linarith : 1<e-1)
    simpa only [Q,neg_sub] using h
  obtain ⟨y,hy,HH⟩:=folded_jet_majorant F hF hK hKP
  obtain ⟨W,hW,_,bound⟩:=HH (m+1) (by omega) j
  obtain ⟨_,_,_,bound'⟩:=HH (m+1) (by omega) (j+1)
  have inStrip (u : ℝ) (hu : u∈Ioo F.a F.b) : (u:ℂ)∈strip F.a F.b y := ⟨⟨hu.1.le,hu.2.le⟩,le_rfl,hy.le⟩
  let G:=fun N l (u : ℝ)=>foldedTerm F n N l j η (u:ℂ)
  let H:=fun N l (u : ℝ)=>foldedTerm F n N l (j+1) η (u:ℂ)
  have aux (u : ℝ) (hu : u∈Ioo F.a F.b):=bound η hη u (inStrip u hu)
  have derivative:=horizontal_double_derivative (G:=G) (H:=H) hW hP hQ
    (fun N l u hu=>((aux u hu).1 N l).comp_ofReal)
    (fun N l u hu=>(aux u hu).2.1 N l)
    (fun N l u hu=>(aux u hu).2.2.1 N l) hx
  have e1 : 1<transferExponent (m+1) n-((j+1:ℕ):ℝ) := by push_cast;dsimp only [e] at he;linarith
  rw [(bound' η hη x (inStrip x hx)).2.2.2 e1]
  apply derivative.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
  exact (aux u hu).2.2.2 (by change 1<e;linarith)

end
end LinIsing.UISDC.Collar
