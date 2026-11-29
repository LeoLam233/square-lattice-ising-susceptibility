import IsingCommon.UISDCBoundaryTargets
import IsingCommon.UISDCLocalNamedSusceptibility
import IsingCommon.UISDCParameterJetBounds

/-! The physical lower side in the original edge and auxiliary coordinates, specified for §§2, 5, 7 and 9. -/
namespace LinIsing.UISDC.Orientation
noncomputable section
open Set Filter Complex
open scoped Topology ComplexConjugate

def lowerCollarAdmissible {d : Nat} (F : Collar.Family d) : Prop :=
  -1 < F.a ∧ F.a ≤ F.b ∧ F.b < 1 ∧ (∀ i, 0 < F.polyradius i) ∧
  (∃ U : Set (ℂ × (Fin d → ℂ)), IsOpen U ∧
    Collar.realInterval F.a F.b ×ˢ closure (Collar.parameterSet F) ⊆ U ∧
    DifferentiableOn ℂ (fun z : ℂ × (Fin d → ℂ) => F.chart z.1 z.2) U ∧
    ∃ C : ℝ, ∀ z ∈ U, ‖F.chart z.1 z.2‖ ≤ C) ∧
  ∃ β > (0:ℝ), ∀ b ∈ Icc F.a F.b, ∀ η ∈ Collar.parameterSet F,
    (if F.negativeEndpoint then -1 else 1 : ℝ) * (F.chart (b:ℂ) η).im ≤ -β

def absoluteCollarAdmissible {d : Nat} (F : Collar.Family d) : Prop :=
  -1 < F.a ∧ F.a ≤ F.b ∧ F.b < 1 ∧ (∀ i, 0 < F.polyradius i) ∧
  (∃ U : Set (ℂ × (Fin d → ℂ)), IsOpen U ∧
    Collar.realInterval F.a F.b ×ˢ closure (Collar.parameterSet F) ⊆ U ∧
    DifferentiableOn ℂ (fun z : ℂ × (Fin d → ℂ) => F.chart z.1 z.2) U ∧
    ∃ C : ℝ, ∀ z ∈ U, ‖F.chart z.1 z.2‖ ≤ C) ∧
  ∃ β > (0:ℝ), ∀ b ∈ Icc F.a F.b, ∀ η ∈ Collar.parameterSet F,
    β ≤ |(F.chart (b:ℂ) η).im|


def reflectedCollar {d : ℕ} (F : Collar.Family d) : Collar.Family d where
  a := F.a
  b := F.b
  center := star F.center
  polyradius := F.polyradius
  chart := fun z η => conj (F.chart (conj z) (star η))
  negativeEndpoint := F.negativeEndpoint
  logSheet := -F.logSheet

def lowerStrip (a b y : ℝ) : Set ℂ := conj ⁻¹' Collar.strip a b y

def lowerInside (a b y : ℝ) : Set ℂ := conj ⁻¹' Collar.inside a b y

def lowerLocalHolomorphic (f : ℂ → ℂ) (b : ℝ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ (b:ℂ) ∈ U ∧ ∃ g : ℂ → ℂ,
    DifferentiableOn ℂ g U ∧ EqOn g f (U ∩ {z : ℂ | z.im < 0})

/-- The lower normalized transverse jet evaluated in the original angular integral. -/
def lowerScaled {d : ℕ} (F : Collar.Family d) (n : ℕ) (b ε : ℝ) (η : Fin d→ℂ) : ℂ :=
  let k := ⌊Negative.alpha n⌋₊
  let ν := (k:ℝ) + 1 - Negative.alpha n
  let u := -((ε:ℂ)*I)
  u^(ν:ℂ) * iteratedDeriv k (fun z => Collar.coeff F n z η) ((b:ℂ)+u)

/-- The conjugate of (7.1), after conjugating the complete chart and reversing the logarithm sheet. -/
def lowerPeriod {d : ℕ} (F : Collar.Family d) (η : Fin d→ℂ) (n : ℕ) (φ : ℝ) : ℂ :=
  conj (Targets.leadingPeriod (reflectedCollar F) (star η) n φ)

/-- Common Cauchy estimates for the scaled positive-side first coefficient in all auxiliary directions. -/
def upperMixedTarget : Prop :=
  ∀ (d : ℕ) (F : Collar.Family d), Collar.Admissible F →
  ∀ K : Set (Fin d→ℂ), IsCompact K → K ⊆ Collar.parameterSet F →
  ∀ b ∈ Icc F.a F.b, ∀ m : ℕ, 0<m →
  let k:=⌊Negative.alpha (m+1)⌋₊
  let v:=(k:ℝ)+1-Negative.alpha (m+1)
  ∃ δ>(0:ℝ), ∃ ρ>(0:ℝ), ∃ M>(0:ℝ), ∀ L : List (Fin d), ∀ η∈K, ∀ ε∈Ioo (0:ℝ) δ,
    ‖Collar.parameterDerivative L (fun ξ=>((ε:ℂ)*I)^(v:ℂ)*
      iteratedDeriv k (fun h=>Collar.coeff F (m+1) h ξ) ((b:ℂ)+(ε:ℂ)*I)) η‖ ≤
      Noncollinear.cauchyCost L.length ρ*M

def lowerPeriodsTarget : Prop :=
  ∀ (d : ℕ) (F : Collar.Family d), lowerCollarAdmissible F →
  ∀ K : Set (Fin d→ℂ), IsCompact K → K ⊆ Collar.parameterSet F →
  ∀ p r : ℕ, p.Prime → Odd p → 0<r → 2*r<p → ∀ odd : Bool,
  (F.negativeEndpoint=false ∨ odd=false) →
  let φ := 2*Real.pi*r/p
  let b := Real.cos φ
  b ∈ Icc F.a F.b →
  let n := if odd then p else 2*p
  let k := ⌊Negative.alpha n⌋₊
  (∀ η∈K, lowerPeriod F η n φ ≠ 0) ∧
  TendstoUniformlyOn (lowerScaled F n b) (fun η => lowerPeriod F η n φ) (𝓝[>] (0:ℝ)) K ∧
  (∀ η∈K, ∀ m : ℕ, 0<m → m<n → m%2=n%2 →
    lowerLocalHolomorphic (fun z=>Collar.coeff F m z η) b) ∧
  (∃ C>(0:ℝ), ∃ δ>(0:ℝ), ∀ η∈K, ∀ ε∈Ioo 0 δ,
    ‖iteratedDeriv k (fun z=>Collar.mixedTail F (n+2) z η) ((b:ℂ)-ε*I)‖ ≤ C) ∧
  ∃ δ>(0:ℝ), ∃ ρ>(0:ℝ), ∃ M>(0:ℝ), ∀ L : List (Fin d), ∀ η∈K, ∀ ε∈Ioo 0 δ,
    ‖Collar.parameterDerivative L (lowerScaled F n b ε) η‖ ≤ Noncollinear.cauchyCost L.length ρ*M

section
open Collar IsingManuscript.UISDC
def lowerBudgetTarget : Prop :=
  ∀ (d : Nat) (F : Family d), lowerCollarAdmissible F →
  ∀ K : Set (Fin d → ℂ), IsCompact K → K ⊆ parameterSet F →
  ∀ (m J : Nat), 2 ≤ m → 2*J < (m+2)^2-3 →
  ∃ y > (0:ℝ), ∃ κ > (0:ℝ), ∃ B > (0:ℝ),
  ∃ D S : List (Fin d) → Nat → Nat → ℂ × (Fin d → ℂ) → ℂ,
    (∀ I, ∃ C > (0:ℝ), ∀ N ≥ m+2, N%2=m%2 → ∀ j ≤ J,
      ContinuousOn (D I N j) (lowerStrip F.a F.b y ×ˢ K) ∧
      EqOn (D I N j) (fun z => mixedDerivative I j (coeff F N) z.1 z.2)
        (lowerInside F.a F.b y ×ˢ K) ∧
      ∀ z ∈ lowerStrip F.a F.b y ×ˢ K, ‖D I N j z‖ ≤
        C*(N:ℝ)^J/(N.factorial : ℝ)*Real.exp (-κ*(N:ℝ)^2+B*N*Real.log (N+1))) ∧
    (∀ I j, j ≤ J →
      ContinuousOn (S I (m+2) j) (lowerStrip F.a F.b y ×ˢ K) ∧
      EqOn (S I (m+2) j) (fun z => mixedDerivative I j (mixedTail F (m+2)) z.1 z.2)
        (lowerInside F.a F.b y ×ˢ K) ∧
      uniformSeries (fun N z => if keep (physicalParity m) (m+2) N then D I N j z else 0)
        (S I (m+2) j) (lowerStrip F.a F.b y ×ˢ K)) ∧
    (∀ N, 0 < N → N ≤ m → N%2=m%2 → ∀ η ∈ K, ∀ b ∈ Icc F.a F.b,
      (F.negativeEndpoint = true ∧ Odd N ∨ ¬exceptional b N) →
        lowerLocalHolomorphic (fun z => coeff F N z η) b) ∧
    (∀ η ∈ K, ∀ j ≤ J, ∃ T : ℂ → ℂ,
      ContinuousOn T (lowerStrip F.a F.b y ∩ {z | headAllowed m z.re}) ∧
      EqOn T (iteratedDeriv j (fun z => mixedTail F (if m%2=1 then 1 else 2) z η))
        (lowerInside F.a F.b y ∩ {z | headAllowed m z.re})) ∧
    (J = highestTailDerivative (m+2) → ∀ a' b' y' : ℝ, F.a < a' → a' ≤ b' →
      b' < F.b → 0 < y' → y' < y →
      modulusOn (fun z η => S [] (m+2) J (z,η)) (lowerStrip a' b' y') K (edgeModulus (m+2)) ∧
      ∀ j < J, modulusOn (fun z η => S [] (m+2) j (z,η)) (lowerStrip a' b' y') K id) ∧
    (F.negativeEndpoint = true → ∀ r : Nat, ∀ η ∈ K, ∃ T : ℂ → ℂ,
      ContinuousOn T (lowerStrip F.a F.b y) ∧
      EqOn T (iteratedDeriv r (fun z => mixedTail F 1 z η)) (lowerInside F.a F.b y))

end

section
open Negative
def reflectedNegative {d : ℕ} (F : Family d) : Family d where
  denominator := F.denominator
  numerator := F.numerator
  center := star F.center
  polyradius := F.polyradius
  radius := F.radius
  chart := fun t η=>conj (F.chart (conj t) (star η))
  logSheet := -F.logSheet

/-- The raw hypotheses of §9 for the opposite physical side, in the original
parameter coordinates. The sign of the positive imaginary margin is reversed. -/
def lowerNegativeAdmissible {d : ℕ} (F : Family d) : Prop :=
  3≤F.denominator ∧ Odd F.denominator ∧ 0<F.numerator ∧
  2*F.numerator<F.denominator ∧ F.numerator.Coprime F.denominator ∧
  0<F.radius ∧ (∀ i,0<F.polyradius i) ∧
  DifferentiableOn ℂ (fun z : ℂ×(Fin d→ℂ)=>F.chart z.1 z.2)
    ((Metric.ball 0 F.radius) ×ˢ parameterSet F) ∧
  (∃ C : ℝ,∀ t∈Metric.ball (0:ℂ) F.radius,∀ η∈parameterSet F,‖F.chart t η‖≤C) ∧
  ∃ β : ℝ,0<β ∧ ∀ η∈parameterSet F,β≤(F.chart 0 η).im

def absoluteNegativeAdmissible {d : ℕ} (F : Family d) : Prop :=
  3≤F.denominator ∧ Odd F.denominator ∧ 0<F.numerator ∧
  2*F.numerator<F.denominator ∧ F.numerator.Coprime F.denominator ∧
  0<F.radius ∧ (∀ i,0<F.polyradius i) ∧
  DifferentiableOn ℂ (fun z : ℂ×(Fin d→ℂ)=>F.chart z.1 z.2)
    ((Metric.ball 0 F.radius) ×ˢ parameterSet F) ∧
  (∃ C : ℝ,∀ t∈Metric.ball (0:ℂ) F.radius,∀ η∈parameterSet F,‖F.chart t η‖≤C) ∧
  ∃ β : ℝ,0<β ∧ ∀ η∈parameterSet F,β≤|(F.chart 0 η).im|


/-- The physical inner domain for the negative endpoint when Im B is positive. -/
def lowerNegativeDomain {d : ℕ} (F : Negative.Family d) (η : Fin d→ℂ) (r : ℝ) : Set ℂ :=
  {t | ‖t‖ < r ∧ (F.chart t η*t).im < 0}

def lowerPrescribed {d : ℕ} (G : Negative.Family d) (η : Fin d→ℂ) : Prop :=
    let F:=reflectedNegative G
    let v:=star η
    let M:=fun n j=>conj (model F v n j)
    let n:=resonantParticle G.denominator
    let c:=centerConstant G η
    (∀ j,Tendsto (jetAtRadius G η j) (𝓝[>] (0:ℝ)) (𝓝 (boundaryJet G η j))) ∧
    indicator (boundaryJet G η)=indicatorConstant ∧
    ∃ J : ℕ→ℕ,∃ r : ℕ→ℝ,∃ δ : ℝ,0<δ ∧ δ<1/8 ∧ Tendsto J atTop atTop ∧
      (∀ᶠ k in atTop,slope c (n k) (r k)=0 ∧ |(J k:ℝ)-r k|≤1/2 ∧ middle δ (n k) (J k)) ∧
      Tendsto (fun k=>(J k:ℝ)/(n k:ℝ)^2-Real.log (n k)-Real.log (Real.log (n k))/2+c) atTop (𝓝 0) ∧
      (∃ d>(0:ℝ),∃ C : ℝ,∀ᶠ k in atTop,∀ m : ℕ,Odd m → G.denominator∣m → middle δ m (J k) →
        Real.log ‖M m (J k)‖-Real.log ‖M (n k) (J k)‖ ≤
          -d*((m:ℝ)-(n k:ℝ))^2*Real.log (J k)+C*|(m:ℝ)-(n k:ℝ)|) ∧
      Tendsto (fun k=>otherMiddleMass F v δ (n k) (J k)/‖M (n k) (J k)‖) atTop (𝓝 0) ∧
      Tendsto (fun k=>boundaryJet G η (J k)/M (n k) (J k)) atTop (𝓝 1) ∧
      Tendsto (fun k=>weight (J k)*‖boundaryJet G η (J k)‖^(1/(J k:ℝ))) atTop (𝓝 indicatorConstant)

def lowerNegativeTarget : Prop :=
  ∀ (d : ℕ) (F : Negative.Family d), lowerNegativeAdmissible F →
  ∀ K : Set (Fin d→ℂ), IsCompact K → K ⊆ Negative.parameterSet F →
    (∃ r : ℝ, 0 < r ∧ r ≤ F.radius ∧ ∀ η∈K,
      DifferentiableOn ℂ (full F η) (lowerNegativeDomain F η r) ∧
      (∀ t∈lowerNegativeDomain F η r, Summable (fun m : ℕ =>
        ‖Angular.negativeCoefficient (2*m+1) (phase F) (fun z=>F.chart z η)
          (fun z=>chosenLog F.logSheet (F.chart z η)) t‖)) ∧
      (∀ᶠ ε : ℝ in 𝓝[>] 0, -(ε:ℂ) ∈ lowerNegativeDomain F η r) ∧
      (∀ j, Tendsto (jetAtRadius F η j) (𝓝[>] (0:ℝ)) (𝓝 (boundaryJet F η j))) ∧
      ¬ExtendsOnComponent (full F η) (lowerNegativeDomain F η r) 0) ∧
    (∀ ε>(0:ℝ), ∀ᶠ j in atTop, ∀ η∈K,
      ‖boundaryJet F η j‖ ≤ Real.exp (upperLogScale j+ε*(j:ℝ))) ∧
    ∀ η∈K, lowerPrescribed F η

def lowerTransportTarget : Prop :=
  ∀ (d : Nat) (F : Negative.Family d), lowerNegativeAdmissible F →
  ∀ η ∈ Negative.parameterSet F, ∀ (z₀ : ℂ) (B C pref reg : ℂ → ℂ),
    AnalyticAt ℂ B z₀ → AnalyticAt ℂ C z₀ → AnalyticAt ℂ pref z₀ →
    pref z₀ ≠ 0 → AnalyticAt ℂ reg z₀ →
    B z₀ = F.chart 0 η → C z₀ + B z₀ = (Real.cos (Negative.phase F) : ℂ) →
    deriv (fun z => C z + B z) z₀ ≠ 0 →
    let ψ := fun z => (C z + B z - (Real.cos (Negative.phase F) : ℂ))/B z
    (∀ᶠ z in 𝓝 z₀, B z = F.chart (ψ z) η) →
    ∃ r > (0:ℝ),
      let D := ψ ⁻¹' lowerNegativeDomain F η r
      let f := Quantitative.transportedPhysical (Negative.full F η) pref ψ reg
      (∀ j, Tendsto (fun z => iteratedDeriv j f z / (j.factorial : ℂ))
        (𝓝[D] z₀) (𝓝 (Quantitative.transportedJet f D z₀ j))) ∧
      Negative.indicator (Quantitative.transportedJet f D z₀) =
        Negative.indicatorConstant * ‖deriv (fun z => C z+B z) z₀ / B z₀‖

def physicalNegativeTarget : Prop :=
  ∀ (den num : ℕ) (sw : Bool), 3≤den → Odd den → 0<num → 2*num<den → num.Coprime den →
  ∀ (V : ℂ→Coupling) (z₀ : ℂ), AnalyticAt ℂ V z₀ →
    V z₀∈Targets.regularFace .high sw true →
    Targets.edgeH sw true (V z₀)=(Real.cos (2*Real.pi*num/den):ℂ) →
    deriv (Targets.edgeH sw true∘V) z₀ ≠ 0 →
    ∀ u : ℂ→ℂ, AnalyticAt ℂ u z₀ → u z₀≠0 →
    Negative.Transport.physicalJetGrowth (fun z=>u z*susceptibility .high (V z)) (V ⁻¹' domainH) z₀
      (indicatorConstant*‖deriv (Targets.edgeH sw true∘V) z₀/Targets.edgeB sw (V z₀)‖)

def lineNegativeTarget : Prop :=
  ∀ (den num : ℕ) (sw : Bool), 3≤den → Odd den → 0<num → 2*num<den → num.Coprime den →
  ∀ (ratio Jx : ℝ) (z₀ : ℂ), 0<ratio → 0<Jx → z₀≠0 →
    slice ratio z₀∈Targets.regularFace .high sw true →
    Targets.edgeH sw true (slice ratio z₀)=(Real.cos (2*Real.pi*num/den):ℂ) →
    deriv (Targets.edgeH sw true∘slice ratio) z₀≠0 →
    let c := indicatorConstant*‖deriv (Targets.edgeH sw true∘slice ratio) z₀/Targets.edgeB sw (slice ratio z₀)‖
    Negative.Transport.physicalJetGrowth (lineSusceptibility .high ratio) (Targets.sliceRegion .high ratio) z₀ c ∧
    Negative.Transport.physicalJetGrowth (energySusceptibility .high ratio Jx) (Targets.sliceRegion .high ratio) z₀ c

def collarSidesTarget : Prop := ∀ (d : ℕ) (F : Collar.Family d), absoluteCollarAdmissible F →
  Collar.Admissible F ∨ lowerCollarAdmissible F

def negativeSidesTarget : Prop := ∀ (d : ℕ) (F : Negative.Family d), absoluteNegativeAdmissible F →
  Negative.Admissible F ∨ lowerNegativeAdmissible F

/-- 2.1(iii) with explicit compact-family estimates in both physical orientations. -/
def jointBoundaryTarget : Prop := Targets.jointBoundaryTarget ∧ collarSidesTarget ∧ upperMixedTarget ∧ lowerPeriodsTarget ∧
  lowerBudgetTarget ∧ negativeSidesTarget ∧ lowerNegativeTarget ∧ physicalNegativeTarget

/-- 2.1(vii) including the physical indicator in the original chart at either transfer axis. -/
def sharpTarget : Prop := Quantitative.unifiedVIITarget ∧ negativeSidesTarget ∧ lowerNegativeTarget ∧
  lowerTransportTarget ∧ physicalNegativeTarget ∧ lineNegativeTarget

end
end
end LinIsing.UISDC.Orientation
