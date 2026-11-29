import IsingCommon.UISDCLineTransversality
import IsingCommon.UISDCManuscriptFaces
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! On the *original prescribed* temperature line, in either transfer
orientation, the first coordinate of the actual joint chart has nonzero
derivative. The genuine prime values are attained within each neighborhood
on that very line. -/
noncomputable section
namespace LinIsing.UISDC.Lines
open Set Filter Metric Complex RegularFace
open scoped Topology

def firstScale (r : ℝ) (sw : Bool) : ℝ := if sw then r else 1
def secondScale (r : ℝ) (sw : Bool) : ℝ := if sw then 1 else r

def orientedLine (r : ℝ) (sw : Bool) (t : ℂ) := orient sw (slice r t)
def physicalLineEdge (r : ℝ) (sw : Bool) (e : ℝ) (t : ℂ) :=
  (edgeChart e (orientedLine r sw t)).1

theorem oriented_axes (r : ℝ) (sw : Bool) (t : ℂ) :
    z (orientedLine r sw t)=(firstScale r sw:ℂ)*t ∧
    w (orientedLine r sw t)=(secondScale r sw:ℂ)*t := by
  cases sw
  · simp [orientedLine,orient,firstScale,secondScale]
  · change w (slice r t)=(r:ℂ)*t ∧ z (slice r t)=(1:ℂ)*t
    simp

theorem physical_line_edge_formula (r : ℝ) (sw : Bool) (e : ℝ) :
    physicalLineEdge r sw e=lineEdge (firstScale r sw) (secondScale r sw) e := by
  funext t
  unfold physicalLineEdge edgeChart shear Frontier.ratioC Frontier.ratioB A S T lineEdge
  simp only [(oriented_axes r sw t).1,(oriented_axes r sw t).2]
  ring

theorem physical_line_strict {r : ℝ} (hr : 0<r) (sw : Bool) {t : ℂ} {e a : ℝ}
    (hS : S (orientedLine r sw t)≠0) (he : |e|=1) (ha : |a|<1)
    (hrep : represents (orientedLine r sw t) a e) :
    physicalLineEdge r sw e t=(a:ℂ) ∧
    HasStrictDerivAt (physicalLineEdge r sw e) (deriv (physicalLineEdge r sw e) t) t ∧
    (secondScale r sw)*Real.sqrt (1-a^2)≤‖deriv (physicalLineEdge r sw e) t‖ ∧
    deriv (physicalLineEdge r sw e) t≠0 := by
  let c := firstScale r sw
  let d := secondScale r sw
  have hc : 0<c := by cases sw <;> simp [c,firstScale,hr]
  have hd : 0<d := by cases sw <;> simp [d,secondScale,hr]
  have hs : Complex.sinh ((c:ℂ)*t)≠0 := by simpa only [S,(oriented_axes r sw t).1] using hS
  have hform := physical_line_edge_formula r sw e
  have hval : physicalLineEdge r sw e t=(a:ℂ) :=
    congrArg Prod.fst (chart_endpoint hS hrep)
  have hg := (signed_axis he).mp ⟨a,abs_le.mp ha.le,hrep⟩
  rw [(oriented_axes r sw t).1,(oriented_axes r sw t).2,Complex.im_ofReal_mul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul] at hg
  have hE : lineEdge c d e t=(a:ℂ) := (congrFun hform t).symm.trans hval
  have hb := line_transverse_bound hc hd he hs (abs_le.mp ha.le) hE hg
  have hpos : 0<1-a^2 := by
    obtain ⟨hm,hp⟩ := abs_lt.mp ha
    nlinarith only [mul_pos (sub_pos.mpr hp) (show 0<1+a by linarith)]
  have hnonzero := (norm_pos_iff.mp ((mul_pos hd (Real.sqrt_pos.mpr hpos)).trans_le hb))
  have lc (k : ℝ) : AnalyticAt ℂ (fun u : ℂ=>(k:ℂ)*u) t := analyticAt_const.mul analyticAt_id
  have hA : AnalyticAt ℂ (lineEdge c d e) t :=
    (((Complex.analyticAt_cosh.comp (lc c)).mul (Complex.analyticAt_cosh.comp (lc d))).sub
     (analyticAt_const.mul (Complex.analyticAt_sinh.comp (lc d)))).div (Complex.analyticAt_sinh.comp (lc c)) hs
  rw [hform] at hval ⊢
  exact ⟨hval,hA.hasStrictDerivAt,hb,hnonzero⟩

/-- The local inverse is in the physical scalar temperature variable; no
constant transfer-ratio restriction on the neighboring point is imposed. -/
theorem same_line_prime_values {r : ℝ} (hr : 0<r) (sw : Bool) {t : ℂ} {e a : ℝ}
    (hS : S (orientedLine r sw t)≠0) (he : |e|=1) (ha : |a|<1)
    (hrep : represents (orientedLine r sw t) a e) :
    ∀ U∈𝓝 t,∀ N : ℕ,∃ x∈U,∃ q k : ℕ,N<q ∧ q.Prime ∧ Odd q ∧
      1≤k ∧ k≤(q-1)/2 ∧ physicalLineEdge r sw e x=(Real.cos (2*Real.pi*(k:ℝ)/q):ℂ) := by
  intro U hU N
  obtain ⟨hv,hd,_,hn⟩ := physical_line_strict hr sw hS he ha hrep
  let f := physicalLineEdge r sw e
  have hneigh : f '' U∈𝓝 (f t) := by
    rw [←hd.map_nhds_eq hn]
    exact Filter.image_mem_map hU
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hneigh
  obtain ⟨q,k,hq,hprime,hodd,hk₁,hk₂,hnear⟩ := prime_phase_mesh (abs_lt.mp ha) hε N
  let a' := Real.cos (2*Real.pi*(k:ℝ)/q)
  have hm : (a':ℂ)∈ball (f t) ε := by
    rw [Metric.mem_ball,show f t=(a:ℂ) from hv,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hnear
  obtain ⟨x,hx,hh⟩ := hb hm
  exact ⟨x,hx,q,k,hq,hprime,hodd,hk₁,hk₂,hh⟩

end LinIsing.UISDC.Lines
