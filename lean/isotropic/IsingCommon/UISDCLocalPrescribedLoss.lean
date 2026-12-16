import IsingCommon.UISDCLocalModelMidpoint
import IsingCommon.UISDCLocalGridChains
import IsingCommon.UISDCLocalMiddleScales

/-! The selected integer J on every prescribed odd particle multiple.
Both chains of physical neighboring models have one common quadratic
penalty at this same derivative order, lines 2602–2614. -/
namespace LinIsing.UISDC.Negative
noncomputable section
open Set Filter BoundaryJets.NegativeEdge
open scoped Topology

theorem resonant_step (p i : ℕ) :
    resonantParticle p (i+1)=resonantParticle p i+2*p := by
  unfold resonantParticle
  ring

theorem resonant_strict {p : ℕ} (hp : 0<p) : StrictMono (resonantParticle p) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [resonant_step]
  omega

theorem resonant_odd {p : ℕ} (hp : Odd p) (i : ℕ) : Odd (resonantParticle p i) :=
  Nat.odd_mul.mpr ⟨hp,⟨i,rfl⟩⟩

theorem all_odd_multiples {p m : ℕ} (hm : Odd m) (hp : p∣m) : ∃ i, m=resonantParticle p i := by
  obtain ⟨q,rfl⟩ := hp
  obtain ⟨i,hi⟩ := (Nat.odd_mul.mp hm).2
  exact ⟨i,congrArg (p*·) hi⟩

theorem middle_between {δ : ℝ} {a b m j : ℕ} (ha : middle δ a j) (hb : middle δ b j)
    (ham : a≤m) (hmb : m≤b) : middle δ m j :=
  ⟨ha.1.trans (pow_le_pow_left₀ (Nat.cast_nonneg a) (Nat.cast_le.mpr ham) 2),
    (pow_le_pow_left₀ (Nat.cast_nonneg m) (Nat.cast_le.mpr hmb) 2).trans hb.2⟩

theorem integer_shape_le_square {m j : ℕ} (h : (m:ℝ)^2≤j) : 2*integerShape m≤j := by
  have hN : m^2≤j := by exact_mod_cast h
  rw [pow_two] at hN
  have hdiv := Nat.div_mul_le_self (m*m-1) 2
  unfold integerShape
  omega

theorem prescribed_quadratic_loss {d : ℕ} {F : Family d} (hF : Admissible F)
    {η : Fin d→ℂ} (hη : η∈parameterSet F) :
    let n := resonantParticle F.denominator
    let J := fun k => nearestSaddleOrder (centerConstant F η) (n k)
    ∃ C : ℝ, ∀ᶠ k in atTop, ∀ m : ℕ, Odd m → F.denominator∣m → middle (1/16) m (J k) →
      logModel F η m (J k)-logModel F η (n k) (J k) ≤
        -(1/4)*((m:ℝ)-(n k:ℝ))^2*Real.log (J k)+C*|(m:ℝ)-(n k:ℝ)| := by
  let p := F.denominator
  let n := resonantParticle p
  let c := centerConstant F η
  let J := fun k => nearestSaddleOrder c (n k)
  have hp : 0<p := by have h := hF.1; change 0<F.denominator;omega
  have hodd : Odd p := hF.2.1
  have hmono : StrictMono n := resonant_strict hp
  obtain ⟨E,_,hbound⟩ := physical_adjacent_model_midpoint hF hη p hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbound
  obtain ⟨hJ,hcenter,_⟩ := prescribed_order_on_every_odd_multiple F hF η
  have hsc := hJ.eventually (all_middle_orders_eventually N)
  have hg := ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).comp hJ).eventually_ge_atTop
    (2*(Real.log 2+2+2*c))
  refine ⟨1+E,?_⟩
  filter_upwards [hsc,hg,hcenter] with k hsc hlog hc m hm hpDiv hmM
  obtain ⟨t,ht⟩ := all_odd_multiples hm hpDiv
  change m=n t at ht
  subst m
  let j := J k
  let x := fun i => (n i:ℝ)
  let f := fun i => logModel F η (n i) j
  have hj : (0:ℝ)<j := by exact_mod_cast hsc.1
  have hxs : StrictMono x := fun a b hab => Nat.cast_lt.mpr (hmono hab)
  have hpos (i) : 0<x i := by dsimp only [x,n,resonantParticle];positivity
  have hone : 1≤x k := by
    change (1:ℝ)≤(n k:ℝ)
    have hnpos : 0<n k := Nat.cast_pos.mp (show (0:ℝ)<(n k:ℝ) from hpos k)
    exact_mod_cast Nat.succ_le_of_lt hnpos
  have hC : |realSlope c j (x k)|≤1 := hc.2.2.1.trans ((div_le_iff₀ (hpos k)).mpr (by linarith))
  have hcen : middle (1/16) (n k) j := hc.2.2.2
  have hsucc (i : ℕ) : n (i+1)=n i+2*p := resonant_step _ _
  have hsuccR (i : ℕ) : x (i+1)=x i+2*(p:ℝ) := by
    change (n (i+1):ℝ)=(n i:ℝ)+2*(p:ℝ)
    exact_mod_cast hsucc i
  have step {a b i : ℕ} (ha : middle (1/16) (n a) j) (hb : middle (1/16) (n b) j)
      (hai : a ≤ i) (hib : i < b) :
      |(f (i+1)-f i)/(x (i+1)-x i)-realSlope c j ((x i+x (i+1))/2)|≤E := by
    have hi := hsc.2.2 (n i) (middle_between ha hb (hmono.monotone hai) (hmono.monotone hib.le))
    have hi' := hsc.2.2 (n (i+1)) (middle_between ha hb (hmono.monotone (by omega)) (hmono.monotone (by omega)))
    have hshape := integer_shape_le_square hi'.2.1
    rw [hsucc] at hshape
    have H := hN (n i) hi.1 (resonant_odd hodd i) j hsc.1 hshape hi.2.2
    rw [show x (i+1)-x i=2*p by rw [hsuccR];ring,
      show (x i+x (i+1))/2=x i+p by rw [hsuccR];ring]
    simpa only [f,x,hsucc,c] using H
  rcases le_total k t with hkt|htk
  · have hh := right_grid_chain x f hxs hkt hj (hpos k) (hsc.2.2 _ hmM).2.1 hlog hC (fun _ => step hcen hmM)
    have hd : 0≤x t-x k := sub_nonneg.mpr (hxs.monotone hkt)
    change f t-f k≤ -(1/4)*(x t-x k)^2*Real.log (j:ℝ)+(1+E)*|x t-x k|
    rw [abs_of_nonneg hd]
    linear_combination hh
  · have hh := left_grid_chain x f hxs htk hj (hpos t) (hsc.2.2 _ hcen).2.1 hlog hC (fun _ => step hmM hcen)
    have hd : x t-x k≤0 := sub_nonpos.mpr (hxs.monotone htk)
    change f t-f k≤ -(1/4)*(x t-x k)^2*Real.log (j:ℝ)+(1+E)*|x t-x k|
    rw [abs_of_nonpos hd]
    linear_combination hh

end
end LinIsing.UISDC.Negative
