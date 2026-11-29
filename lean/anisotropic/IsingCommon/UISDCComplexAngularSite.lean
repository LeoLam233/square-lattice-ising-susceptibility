import IsingCommon.UISDCUnscaledAngular
import IsingCommon.UISDCRealRectangleIdentity
import IsingCommon.UISDCExhaustion

/-! The true lattice sum equals the constrained angular integral on
both full complex physical domains. Multiplication by integer powers
makes the identity regular across the high-temperature transfer axes. -/
noncomputable section
namespace LinIsing.UISDC.RealLattice
open Set Filter Metric Complex
open scoped Topology BigOperators

theorem positive_angular_scaling {s t : ℝ} (hs : 0<s) (ht : 0<t) (n : ℕ) :
    (s:ℂ)^n * exp ((n:ℂ)^2*log (((t/s:ℝ):ℂ))/2)=
      (((s*t:ℝ):ℂ)^((n:ℂ)/2))*((t/s:ℝ):ℂ)^ISO.pairCount n := by
  have hp : (2:ℂ)*(ISO.pairCount n:ℂ)+(n:ℂ)=(n:ℂ)^2 := by
    rw [pow_two];exact_mod_cast ISO.twice_pairCount_add n
  have hn (x : ℝ) (hx : 0<x) (k : ℕ) : (x:ℂ)^k=exp ((k:ℂ)*(Real.log x:ℂ)) := by
    rw [exp_nat_mul,←ofReal_exp,Real.exp_log hx]
  rw [hn s hs,hn _ (div_pos ht hs),Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hs ht).ne'),
    ←exp_add,←exp_add,←Complex.ofReal_log (div_pos ht hs).le,←Complex.ofReal_log (mul_pos hs ht).le,
    Real.log_div ht.ne' hs.ne',Real.log_mul hs.ne' ht.ne']
  push_cast
  rw [←hp]
  ring_nf

theorem real_scaled_site (phase : Phase) {x y : ℝ} (h : realPhase phase x y) (n : ℕ) (hn : 0<n) :
    let K : Coupling:=((x:ℂ),(y:ℂ))
    S K^(n+ISO.pairCount n)*fullSiteSum K n=T K^ISO.pairCount n*unscaledAngular K n := by
  let K : Coupling:=((x:ℂ),(y:ℂ))
  let s:=Real.sinh (2*x)
  let t:=Real.sinh (2*y)
  have hs : 0<s:=Real.sinh_pos_iff.mpr (by linarith only [h.1])
  have ht : 0<t:=Real.sinh_pos_iff.mpr (by linarith only [h.2.1])
  have hS : S K=(s:ℂ) := by simp [K,S,z,s,Complex.ofReal_sinh]
  have hT : T K=(t:ℂ) := by simp [K,T,w,t,Complex.ofReal_sinh]
  have hP : p K=((s*t:ℝ):ℂ):=by rw [p,hS,hT,Complex.ofReal_mul]
  have hB : T K/S K=((t/s:ℝ):ℂ):=by rw [hS,hT,Complex.ofReal_div]
  have hS₀ : S K≠0:=hS ▸ Complex.ofReal_ne_zero.mpr hs.ne'
  have hc:=complete_real_angular phase h n hn
  change (p K)^((n:ℂ)/2)*fullSiteSum K n=Angular.coefficient n false (log (T K/S K)) (angularEnergy K) at hc
  rw [angular_log_scalar (Components.real_point_out phase h) hS₀ n,hP,hB] at hc
  have hscl:=positive_angular_scaling hs ht n
  let a := (((s*t:ℝ):ℂ)^((n:ℂ)/2))
  have ha : a≠0:=Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr (mul_pos hs ht).ne'))
  have raw : (s:ℂ)^n*fullSiteSum K n=((t/s:ℝ):ℂ)^ISO.pairCount n*unscaledAngular K n := by
    apply mul_left_cancel₀ ha
    calc
      _=(s:ℂ)^n*(a*fullSiteSum K n) := by ring
      _=(s:ℂ)^n*(exp ((n:ℂ)^2*log (((t/s:ℝ):ℂ))/2)*unscaledAngular K n) := by rw [hc]
      _=_ := by rw [←mul_assoc,hscl,mul_assoc]
  change S K^(n+ISO.pairCount n)*fullSiteSum K n=T K^ISO.pairCount n*unscaledAngular K n
  rw [hS,hT,pow_add,mul_right_comm,raw,ofReal_div,div_pow]
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne']

theorem real_phase_seed (phase : Phase) : ∃ x y : ℝ,realPhase phase x y := by
  cases phase with
  | high =>
    refine ⟨Real.arsinh (1/2)/2,Real.arsinh (1/2)/2,?_⟩
    have hp := Real.arsinh_pos_iff.mpr (show 0<(1/2:ℝ) by norm_num)
    simp only [realPhase,show 2*(Real.arsinh (1/2)/2)=Real.arsinh (1/2) by ring,Real.sinh_arsinh]
    exact ⟨half_pos hp,half_pos hp,by norm_num,by norm_num⟩
  | low =>
    refine ⟨1,1,by constructor <;> norm_num [realPhase]; nlinarith [Real.self_le_sinh_iff.mpr (show (0:ℝ)≤2 by norm_num)]⟩

theorem real_phase_open (phase : Phase) : IsOpen {p : ℝ×ℝ | realPhase phase p.1 p.2} := by
  have c : Continuous (fun p : ℝ×ℝ=>Real.sinh (2*p.1)*Real.sinh (2*p.2)):=by fun_prop
  cases phase with
  | high => exact (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_const c).inter (isOpen_lt c continuous_const)))
  | low => exact (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_const c))

theorem complex_scaled_site (phase : Phase) (n : ℕ) (hn : 0<n) {K : Coupling} (hK : K∈phaseDomain phase) :
    S K^(n+ISO.pairCount n)*fullSiteSum K n=T K^ISO.pairCount n*unscaledAngular K n := by
  have hD : IsOpen (phaseDomain phase):=by cases phase <;> first | exact DomainTopology.high_open | exact DomainTopology.low_open
  obtain ⟨a,b,h⟩:=real_phase_seed phase
  have hc : IsPreconnected (phaseDomain phase):=by
    rw [Components.physical_component phase h];exact isPreconnected_connectedComponentIn
  let f:=fun L=>S L^(n+ISO.pairCount n)*fullSiteSum L n
  let g:=fun L=>T L^ISO.pairCount n*unscaledAngular L n
  have hf : DifferentiableOn ℂ f (phaseDomain phase):=by
    intro L hl
    have hS : DifferentiableAt ℂ S L:=by unfold S z;fun_prop
    exact ((hS.pow _).mul (InteriorSite.full_site_differentiable n hn (InteriorSite.phase_in_complement phase hl))).differentiableWithinAt
  have hg : DifferentiableOn ℂ g (phaseDomain phase):=by
    intro L hl
    have hT : DifferentiableAt ℂ T L:=by unfold T w;fun_prop
    exact ((hT.pow _).mul (unscaled_angular_differentiable (InteriorSite.phase_in_complement phase hl) n)).differentiableWithinAt
  apply physical_rectangle_identity hD hc hf hg (Components.real_point_mem phase h) _ hK
  filter_upwards [(real_phase_open phase).mem_nhds h] with p hp
  exact real_scaled_site phase hp n hn

theorem complex_angular_site (phase : Phase) {K : Coupling} (hK : K∈phaseDomain phase)
    (hS : S K≠0) (n : ℕ) (hn : 0<n) :
    S K^n*fullSiteSum K n=(T K/S K)^ISO.pairCount n*Angular.coefficient n false 0 (angularEnergy K) := by
  have H:=complex_scaled_site phase n hn hK
  have he:=angular_log_scalar (InteriorSite.phase_in_complement phase hK) hS n 0
  simp only [mul_zero,zero_div,exp_zero,one_mul] at he
  rw [he,div_pow]
  apply (mul_left_cancel₀ (pow_ne_zero (ISO.pairCount n) hS))
  calc
    _=S K^(n+ISO.pairCount n)*fullSiteSum K n := by rw [pow_add];ring
    _=T K^ISO.pairCount n*unscaledAngular K n := H
    _=_ := by field_simp

end LinIsing.UISDC.RealLattice
