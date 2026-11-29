import IsingCommon.UISDCManuscriptCollarJets
import IsingCommon.UISDCCompleteRealAngular
import IsingCommon.UISDCJointRoot

/-! Eliminate the local square root before continuing the angular
identification in both coupling variables. The interior physical root also
covers the zero transfer axis. -/
noncomputable section
namespace LinIsing.UISDC.RealLattice
open Set Complex Metric MeasureTheory
open scoped Topology BigOperators

def complexBase {n : ℕ} (q u : Fin n→ℂ) : ℂ :=
  ((1+∏ i,u i)/(1-∏ i,u i))*(∏ i,Angular.oneBody (u i))*
    ∏ i,∏ j∈Finset.univ.filter (i<·),4*u i*u j*(Complex.sin ((q i-q j)/2))^2/(1-u i*u j)^2

def physicalKernel (n : ℕ) (X : Coupling×(Fin n→ℂ)) : ℂ :=
  complexBase X.2 (fun i=>JointRoot.root (X.1,X.2 i))

theorem strict_prod {n : ℕ} (u : Fin (n+1)→ℂ) (h : ∀ i,‖u i‖<1) : ‖∏ i,u i‖<1 := by
  rw [norm_prod,Fin.prod_univ_castSucc]
  have b:=Finset.prod_le_one₀ (s:=Finset.univ (α:=Fin n)) (fun i _=>norm_nonneg (u i.castSucc)) (fun i _=>(h i.castSucc).le)
  exact (mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans_lt (by simpa using h (Fin.last n))

theorem regular_physical_kernel {n : ℕ} {K : Coupling} (hK : K∉spectrum) (q : Fin (n+1)→ℝ) :
    AnalyticAt ℂ (physicalKernel (n+1)) (K,fun i=>(q i:ℂ)) := by
  let X:=Coupling×(Fin (n+1)→ℂ)
  let v : X:=(K,fun i=>(q i:ℂ))
  let u:=fun (p : X) i=>JointRoot.root (p.1,p.2 i)
  have hq (i : Fin (n+1)) : AnalyticAt ℂ (fun p : X=>p.2 i) v :=
    ((ContinuousLinearMap.proj i : (Fin (n+1)→ℂ)→L[ℂ]ℂ).comp
      (ContinuousLinearMap.snd ℂ Coupling (Fin (n+1)→ℂ))).analyticAt _
  have hu (i) : AnalyticAt ℂ (fun p=>u p i) v :=
    (JointRoot.joint_at_real K hK (q i)).comp_of_eq (analyticAt_fst.prod (hq i)) rfl
  have hnorm (i) : ‖u v i‖<1 := by
    change ‖JointRoot.root (K,(q i:ℂ))‖<1
    rw [JointRoot.on_real _ hK];exact (physicalRoot_spec hK _).2
  have gap {w : ℂ} (h : ‖w‖<1) : 1-w≠0 := by
    intro e;rw [←sub_eq_zero.mp e,norm_one] at h;exact lt_irrefl _ h
  have pairgap (i j) : 1-u v i*u v j≠0 := by
    apply gap
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hnorm j).le (norm_nonneg _)).trans_lt (by simpa using hnorm i)
  have p:=Finset.analyticAt_fun_prod Finset.univ (fun i _=>hu i)
  unfold physicalKernel complexBase
  refine (((analyticAt_const.add p).div (analyticAt_const.sub p) (gap (strict_prod _ hnorm))).mul ?_).mul ?_
  · apply Finset.analyticAt_fun_prod
    intro i _
    exact (analyticAt_const.mul (hu i)).div (analyticAt_const.sub ((hu i).pow 2))
      (by simpa only [pow_two] using pairgap i i)
  · apply Finset.analyticAt_fun_prod
    intro i _
    apply Finset.analyticAt_fun_prod
    intro j _
    apply AnalyticAt.div _ ((analyticAt_const.sub ((hu i).mul (hu j))).pow 2) (pow_ne_zero _ (pairgap i j))
    exact (((analyticAt_const.mul (hu i)).mul (hu j)).mul
      ((Complex.analyticAt_sin.comp (((hq i).sub (hq j)).div_const)).pow 2))

def unscaledAngular (K : Coupling) : ℕ→ℂ
  | 0=>0
  | n+1=>(((n+1).factorial:ℂ)*(2*(Real.pi:ℂ))^n)⁻¹*
      ∫ x in ISO.angularCube n,physicalKernel (n+1) (K,Noncollinear.realSection n x)

theorem unscaled_angular_differentiable {K : Coupling} (hK : K∉spectrum) (n : ℕ) :
    DifferentiableAt ℂ (fun L=>unscaledAngular L n) K := by
  cases n with
  | zero=>exact differentiableAt_const _
  | succ m=>
    apply DifferentiableAt.const_mul
    apply Noncollinear.parameters_under_haar (ISO.cube_compact m) (Noncollinear.real_section_continuous m)
    exact fun x _=>regular_physical_kernel hK (Angular.constrainedAngles 0 x)

theorem physical_kernel_eq {n : ℕ} {K : Coupling} (hK : K∉spectrum) (hS : S K≠0) (x : Fin n→ℝ) :
    physicalKernel (n+1) (K,Noncollinear.realSection n x)=Angular.coefficientIntegrand n false (angularEnergy K) x := by
  have h (i : Fin (n+1)) : JointRoot.root (K, Noncollinear.realSection n x i)=
      Angular.root (angularEnergy K (Angular.constrainedAngles 0 x i)) := by
    rw [Noncollinear.realSection,JointRoot.on_real _ hK,physicalRoot,ite_eq_right hS]
  unfold physicalKernel complexBase Angular.coefficientIntegrand Angular.pair
  simp only [Angular.momentAngle,Angular.kernelSign,Bool.false_eq_true,ite_false,one_mul,h]
  simp only [Noncollinear.realSection,←ofReal_sub,←ofReal_ofNat,←ofReal_div,ofReal_sin]

theorem angular_log_scalar {K : Coupling} (hK : K∉spectrum) (hS : S K≠0) (n : ℕ) (l : ℂ) :
    Angular.coefficient n false l (angularEnergy K)=Complex.exp ((n:ℂ)^2*l/2)*unscaledAngular K n := by
  cases n with
  | zero=>simp [Angular.coefficient,unscaledAngular]
  | succ m=>
    have hi : (∫ x in angularCube m,Angular.coefficientIntegrand m false (angularEnergy K) x)=
      ∫ x in ISO.angularCube m,physicalKernel (m+1) (K,Noncollinear.realSection m x) := by
      have he : ISO.angularCube m = Icc (fun _ : Fin m=>(-Real.pi)) (fun _=>Real.pi) := by
        ext a
        simp only [ISO.angularCube,mem_pi,mem_univ,true_implies,mem_Icc,Pi.le_def]
        exact forall_and
      have hc : angularCube m=ᵐ[(volume : Measure (Fin m→ℝ))] ISO.angularCube m := by
        rw [he]
        exact Measure.univ_pi_Ioc_ae_eq_Icc (μ:=fun _ : Fin m=> (volume : Measure ℝ))
      rw [setIntegral_congr_set hc]
      exact setIntegral_congr_fun (ISO.cube_compact m).measurableSet (fun x _=>(physical_kernel_eq hK hS x).symm)
    change _ / _ * (∫ x in angularCube m,_) = _ * (_⁻¹ * _)
    rw [hi,div_eq_mul_inv,mul_assoc]

end LinIsing.UISDC.RealLattice
