import IsoManuscript
import BoundaryJetsManuscript
import PaperAuditSupport

/-! Follow definitions in target statements independently of the proof audit.
Only the project modules are expanded. For a theorem or opaque lemma only its type is read. -/
open Lean Elab Command PaperAuditSupport
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs false
run_cmd do
  let env := (← getEnv).setExporting false
  let mods := env.header.moduleNames
  let mut q : Array Name := #[``LinIsing.ISO.Sharp.revised_isotropic,
    ``LinIsing.UISDC.RealSpin.Equality.revised_anisotropic,
    ``LinIsing.UISDC.RealSpin.Equality.all_sources,
    ``LinIsing.UISDC.IsotropicResponse.manuscript_from_sources,
    ``LinIsing.UISDC.RealPlane.manuscript_from_sources,
    ``LinIsing.UISDC.RealSpin.Equality.full_mixture_all,
    ``LinIsing.UISDC.RealSpin.Equality.all_high_states,
    ``LinIsing.UISDC.RealSpin.Equality.true_box_states,
    ``LinIsing.UISDC.RealSpin.manuscript_anisotropic,
    ``LinIsing.UISDC.RealSpin.manuscript_isotropic,
    ``LinIsing.UISDC.RealSpin.isotropic_sites_and_response,
    ``LinIsing.UISDC.RealSpin.Equality.via_equilibrium,
    ``LinIsing.ISO.Sharp.Five.appendixB,
    ``LinIsing.ISO.Sharp.Five.lagrange]
  let mut seen : NameSet := {}
  while let some n := q.back? do
    q := q.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdxFor? n | continue
    let m := mods[i.toNat]!
    unless m.getRoot == `IsingCommon do continue
    let some info := env.checked.get.find? n | throwError "unknown project constant {n}"
    let mut refs := info.type.getUsedConstantsAsSet
    match info with
    | .defnInfo d => refs := refs.union d.value.getUsedConstantsAsSet
    | .inductInfo d => for k in d.ctors do refs := refs.insert k
    | .axiomInfo _ | .opaqueInfo _ => throwError "assumed/opaque project constant in statement {n}"
    | _ => pure ()
    q := q ++ refs.toArray
    let mut lo := 0
    let mut hi := 0
    if let some r ← Lean.findDeclarationRanges? n then
      lo := r.range.pos.line
      hi := r.range.endPos.line
    logInfo m!"TYPE_REF|{m}|{n}|{constantKind info}|{lo}|{hi}"
run_cmd Lean.logInfo "TARGET_BEGIN|BoundaryJets.Physical.IsingConfiguration"
#print BoundaryJets.Physical.IsingConfiguration
run_cmd Lean.logInfo "TARGET_END|BoundaryJets.Physical.IsingConfiguration"
run_cmd Lean.logInfo "TARGET_BEGIN|BoundaryJets.Physical.LatticeSite"
#print BoundaryJets.Physical.LatticeSite
run_cmd Lean.logInfo "TARGET_END|BoundaryJets.Physical.LatticeSite"
run_cmd Lean.logInfo "TARGET_BEGIN|BoundaryJets.Physical.boxMean"
#print BoundaryJets.Physical.boxMean
run_cmd Lean.logInfo "TARGET_END|BoundaryJets.Physical.boxMean"
run_cmd Lean.logInfo "TARGET_BEGIN|BoundaryJets.Physical.fieldObservable"
#print BoundaryJets.Physical.fieldObservable
run_cmd Lean.logInfo "TARGET_END|BoundaryJets.Physical.fieldObservable"
run_cmd Lean.logInfo "TARGET_BEGIN|BoundaryJets.Physical.horizontalBondAnchors"
#print BoundaryJets.Physical.horizontalBondAnchors
run_cmd Lean.logInfo "TARGET_END|BoundaryJets.Physical.horizontalBondAnchors"
run_cmd Lean.logInfo "TARGET_BEGIN|BoundaryJets.Physical.isingExpectation"
#print BoundaryJets.Physical.isingExpectation
run_cmd Lean.logInfo "TARGET_END|BoundaryJets.Physical.isingExpectation"
run_cmd Lean.logInfo "TARGET_BEGIN|BoundaryJets.Physical.isingHamiltonian"
#print BoundaryJets.Physical.isingHamiltonian
run_cmd Lean.logInfo "TARGET_END|BoundaryJets.Physical.isingHamiltonian"
run_cmd Lean.logInfo "TARGET_BEGIN|BoundaryJets.Physical.isingPartition"
#print BoundaryJets.Physical.isingPartition
run_cmd Lean.logInfo "TARGET_END|BoundaryJets.Physical.isingPartition"
run_cmd Lean.logInfo "TARGET_BEGIN|BoundaryJets.Physical.isingWeight"
#print BoundaryJets.Physical.isingWeight
run_cmd Lean.logInfo "TARGET_END|BoundaryJets.Physical.isingWeight"
run_cmd Lean.logInfo "TARGET_BEGIN|BoundaryJets.Physical.plusSpin"
#print BoundaryJets.Physical.plusSpin
run_cmd Lean.logInfo "TARGET_END|BoundaryJets.Physical.plusSpin"
run_cmd Lean.logInfo "TARGET_BEGIN|BoundaryJets.Physical.squareBox"
#print BoundaryJets.Physical.squareBox
run_cmd Lean.logInfo "TARGET_END|BoundaryJets.Physical.squareBox"
run_cmd Lean.logInfo "TARGET_BEGIN|BoundaryJets.Physical.thirdCumulant"
#print BoundaryJets.Physical.thirdCumulant
run_cmd Lean.logInfo "TARGET_END|BoundaryJets.Physical.thirdCumulant"
run_cmd Lean.logInfo "TARGET_BEGIN|BoundaryJets.Physical.verticalBondAnchors"
#print BoundaryJets.Physical.verticalBondAnchors
run_cmd Lean.logInfo "TARGET_END|BoundaryJets.Physical.verticalBondAnchors"
run_cmd Lean.logInfo "TARGET_BEGIN|IsingBulk.AnisoF002.Isotropic.indexPairs"
#print IsingBulk.AnisoF002.Isotropic.indexPairs
run_cmd Lean.logInfo "TARGET_END|IsingBulk.AnisoF002.Isotropic.indexPairs"
run_cmd Lean.logInfo "TARGET_BEGIN|IsingBulk.AnisoF002.NegativeHT.Angular.Ambient"
#print IsingBulk.AnisoF002.NegativeHT.Angular.Ambient
run_cmd Lean.logInfo "TARGET_END|IsingBulk.AnisoF002.NegativeHT.Angular.Ambient"
run_cmd Lean.logInfo "TARGET_BEGIN|IsingBulk.AnisoF002.NegativeHT.Angular.AngularSphere"
#print IsingBulk.AnisoF002.NegativeHT.Angular.AngularSphere
run_cmd Lean.logInfo "TARGET_END|IsingBulk.AnisoF002.NegativeHT.Angular.AngularSphere"
run_cmd Lean.logInfo "TARGET_BEGIN|IsingBulk.AnisoF002.NegativeHT.Angular.angularSurface"
#print IsingBulk.AnisoF002.NegativeHT.Angular.angularSurface
run_cmd Lean.logInfo "TARGET_END|IsingBulk.AnisoF002.NegativeHT.Angular.angularSurface"
run_cmd Lean.logInfo "TARGET_BEGIN|IsingBulk.AnisoF002.NegativeHT.Angular.angularWeight"
#print IsingBulk.AnisoF002.NegativeHT.Angular.angularWeight
run_cmd Lean.logInfo "TARGET_END|IsingBulk.AnisoF002.NegativeHT.Angular.angularWeight"
run_cmd Lean.logInfo "TARGET_BEGIN|IsingBulk.AnisoF002.NegativeHT.Angular.constrainedPlane"
#print IsingBulk.AnisoF002.NegativeHT.Angular.constrainedPlane
run_cmd Lean.logInfo "TARGET_END|IsingBulk.AnisoF002.NegativeHT.Angular.constrainedPlane"
run_cmd Lean.logInfo "TARGET_BEGIN|IsingBulk.AnisoF002.NegativeHT.Angular.independentChart"
#print IsingBulk.AnisoF002.NegativeHT.Angular.independentChart
run_cmd Lean.logInfo "TARGET_END|IsingBulk.AnisoF002.NegativeHT.Angular.independentChart"
run_cmd Lean.logInfo "TARGET_BEGIN|IsingBulk.AnisoF002.NegativeHT.Angular.independentMeasure"
#print IsingBulk.AnisoF002.NegativeHT.Angular.independentMeasure
run_cmd Lean.logInfo "TARGET_END|IsingBulk.AnisoF002.NegativeHT.Angular.independentMeasure"
run_cmd Lean.logInfo "TARGET_BEGIN|IsingBulk.AnisoF002.NegativeHT.Angular.planeVandermonde"
#print IsingBulk.AnisoF002.NegativeHT.Angular.planeVandermonde
run_cmd Lean.logInfo "TARGET_END|IsingBulk.AnisoF002.NegativeHT.Angular.planeVandermonde"
run_cmd Lean.logInfo "TARGET_BEGIN|IsingBulk.AnisoF002.RegularTail.vandermondeSquared"
#print IsingBulk.AnisoF002.RegularTail.vandermondeSquared
run_cmd Lean.logInfo "TARGET_END|IsingBulk.AnisoF002.RegularTail.vandermondeSquared"
run_cmd Lean.logInfo "TARGET_BEGIN|IsingBulk.Anisotropic.PhysicalField.covariance"
#print IsingBulk.Anisotropic.PhysicalField.covariance
run_cmd Lean.logInfo "TARGET_END|IsingBulk.Anisotropic.PhysicalField.covariance"
run_cmd Lean.logInfo "TARGET_BEGIN|IsingBulk.Anisotropic.PhysicalField.mean"
#print IsingBulk.Anisotropic.PhysicalField.mean
run_cmd Lean.logInfo "TARGET_END|IsingBulk.Anisotropic.PhysicalField.mean"
run_cmd Lean.logInfo "TARGET_BEGIN|IsingManuscript.UISDC.highestTailDerivative"
#print IsingManuscript.UISDC.highestTailDerivative
run_cmd Lean.logInfo "TARGET_END|IsingManuscript.UISDC.highestTailDerivative"
run_cmd Lean.logInfo "TARGET_BEGIN|IsingManuscript.UISDC.radialDerivativeOrder"
#print IsingManuscript.UISDC.radialDerivativeOrder
run_cmd Lean.logInfo "TARGET_END|IsingManuscript.UISDC.radialDerivativeOrder"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.MainContract"
#print LinIsing.ISO.MainContract
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.MainContract"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Phase"
#print LinIsing.ISO.Phase
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Phase"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Phase.casesOn"
#print LinIsing.ISO.Phase.casesOn
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Phase.casesOn"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.PhysicalBoundaryContract"
#print LinIsing.ISO.PhysicalBoundaryContract
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.PhysicalBoundaryContract"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.PhysicalDTContract"
#print LinIsing.ISO.PhysicalDTContract
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.PhysicalDTContract"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.PublishedEnergyResponse"
#print LinIsing.ISO.PublishedEnergyResponse
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.PublishedEnergyResponse"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.PublishedSiteExpansion"
#print LinIsing.ISO.PublishedSiteExpansion
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.PublishedSiteExpansion"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.ReducedBoundaryContract"
#print LinIsing.ISO.ReducedBoundaryContract
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.ReducedBoundaryContract"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.ReducedDTContract"
#print LinIsing.ISO.ReducedDTContract
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.ReducedDTContract"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.ReducedDomainsContract"
#print LinIsing.ISO.ReducedDomainsContract
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.ReducedDomainsContract"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.ExactFirst"
#print LinIsing.ISO.Sharp.ExactFirst
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.ExactFirst"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.Expansion"
#print LinIsing.ISO.Sharp.Expansion
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.Expansion"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.Five.BStar"
#print LinIsing.ISO.Sharp.Five.BStar
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.Five.BStar"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.Five.appendixB"
#check @LinIsing.ISO.Sharp.Five.appendixB
#print axioms LinIsing.ISO.Sharp.Five.appendixB
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.Five.appendixB"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.Five.coeff"
#print LinIsing.ISO.Sharp.Five.coeff
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.Five.coeff"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.Five.coefficient"
#print LinIsing.ISO.Sharp.Five.coefficient
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.Five.coefficient"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.Five.fifth"
#print LinIsing.ISO.Sharp.Five.fifth
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.Five.fifth"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.Five.full"
#print LinIsing.ISO.Sharp.Five.full
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.Five.full"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.Five.lagrange"
#check @LinIsing.ISO.Sharp.Five.lagrange
#print axioms LinIsing.ISO.Sharp.Five.lagrange
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.Five.lagrange"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.Five.lowerHalf"
#print LinIsing.ISO.Sharp.Five.lowerHalf
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.Five.lowerHalf"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.Five.radialCoeff"
#print LinIsing.ISO.Sharp.Five.radialCoeff
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.Five.radialCoeff"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.Five.radialFifth"
#print LinIsing.ISO.Sharp.Five.radialFifth
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.Five.radialFifth"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.Five.radialFull"
#print LinIsing.ISO.Sharp.Five.radialFull
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.Five.radialFull"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.Five.radialPhysical"
#print LinIsing.ISO.Sharp.Five.radialPhysical
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.Five.radialPhysical"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.Five.realExpansion"
#print LinIsing.ISO.Sharp.Five.realExpansion
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.Five.realExpansion"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.Five.sRadial"
#print LinIsing.ISO.Sharp.Five.sRadial
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.Five.sRadial"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.Five.sStar"
#print LinIsing.ISO.Sharp.Five.sStar
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.Five.sStar"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.Five.wEnergy"
#print LinIsing.ISO.Sharp.Five.wEnergy
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.Five.wEnergy"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.FiveParticleAndFull"
#print LinIsing.ISO.Sharp.FiveParticleAndFull
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.FiveParticleAndFull"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.J"
#print LinIsing.ISO.Sharp.J
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.J"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.NoEndpoint"
#print LinIsing.ISO.Sharp.NoEndpoint
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.NoEndpoint"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.T"
#print LinIsing.ISO.Sharp.T
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.T"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.TaylorPart"
#print LinIsing.ISO.Sharp.TaylorPart
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.TaylorPart"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.amplitude"
#print LinIsing.ISO.Sharp.amplitude
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.amplitude"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.base"
#print LinIsing.ISO.Sharp.base
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.base"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.constant"
#print LinIsing.ISO.Sharp.constant
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.constant"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.evenIntegral"
#print LinIsing.ISO.Sharp.evenIntegral
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.evenIntegral"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.mu"
#print LinIsing.ISO.Sharp.mu
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.mu"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.physicalSide"
#print LinIsing.ISO.Sharp.physicalSide
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.physicalSide"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.revised_isotropic"
#check @LinIsing.ISO.Sharp.revised_isotropic
#print axioms LinIsing.ISO.Sharp.revised_isotropic
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.revised_isotropic"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sharp.upperValue"
#print LinIsing.ISO.Sharp.upperValue
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sharp.upperValue"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sign"
#print LinIsing.ISO.Sign
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sign"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Sign.casesOn"
#print LinIsing.ISO.Sign.casesOn
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Sign.casesOn"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Site"
#print LinIsing.ISO.Site
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Site"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.Spins"
#print LinIsing.ISO.Spins
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.Spins"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.actualPairs"
#print LinIsing.ISO.actualPairs
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.actualPairs"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.anglePoint"
#print LinIsing.ISO.anglePoint
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.anglePoint"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.angleRoot"
#print LinIsing.ISO.angleRoot
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.angleRoot"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.angularCube"
#print LinIsing.ISO.angularCube
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.angularCube"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.bondSum"
#print LinIsing.ISO.bondSum
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.bondSum"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.bondTerm"
#print LinIsing.ISO.bondTerm
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.bondTerm"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.boundaryPhase"
#print LinIsing.ISO.boundaryPhase
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.boundaryPhase"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.box"
#print LinIsing.ISO.box
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.box"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.bulkDensity"
#print LinIsing.ISO.bulkDensity
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.bulkDensity"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.collisionCenters"
#print LinIsing.ISO.collisionCenters
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.collisionCenters"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.complexDomain"
#print LinIsing.ISO.complexDomain
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.complexDomain"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.constrainedAngles"
#print LinIsing.ISO.constrainedAngles
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.constrainedAngles"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.cosineSite"
#print LinIsing.ISO.cosineSite
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.cosineSite"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.criticalOrder"
#print LinIsing.ISO.criticalOrder
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.criticalOrder"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.diskRoot"
#print LinIsing.ISO.diskRoot
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.diskRoot"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.endpointAngle"
#print LinIsing.ISO.endpointAngle
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.endpointAngle"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.energy"
#print LinIsing.ISO.energy
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.energy"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.extendsThrough"
#print LinIsing.ISO.extendsThrough
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.extendsThrough"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.exteriorBetaBranch"
#print LinIsing.ISO.exteriorBetaBranch
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.exteriorBetaBranch"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.finiteMagnetization"
#print LinIsing.ISO.finiteMagnetization
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.finiteMagnetization"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.finitePair"
#print LinIsing.ISO.finitePair
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.finitePair"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.fullEnergy"
#print LinIsing.ISO.fullEnergy
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.fullEnergy"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.gibbsMean"
#print LinIsing.ISO.gibbsMean
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.gibbsMean"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.haarFactor"
#print LinIsing.ISO.haarFactor
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.haarFactor"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.hasGermRelation"
#print LinIsing.ISO.hasGermRelation
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.hasGermRelation"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.hasRationalGermRelation"
#print LinIsing.ISO.hasRationalGermRelation
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.hasRationalGermRelation"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.highBeta"
#print LinIsing.ISO.highBeta
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.highBeta"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.infiniteMagnetization"
#print LinIsing.ISO.infiniteMagnetization
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.infiniteMagnetization"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.infinitePair"
#print LinIsing.ISO.infinitePair
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.infinitePair"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.instDecidableEqPhase"
#print LinIsing.ISO.instDecidableEqPhase
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.instDecidableEqPhase"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.isCollision"
#print LinIsing.ISO.isCollision
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.isCollision"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.jetArguments"
#print LinIsing.ISO.jetArguments
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.jetArguments"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.leastResonantOrder"
#print LinIsing.ISO.leastResonantOrder
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.leastResonantOrder"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.lowExponential"
#print LinIsing.ISO.lowExponential
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.lowExponential"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.magnetizationSquared"
#print LinIsing.ISO.magnetizationSquared
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.magnetizationSquared"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.normalizedSeries"
#print LinIsing.ISO.normalizedSeries
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.normalizedSeries"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.onGrid"
#print LinIsing.ISO.onGrid
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.onGrid"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.oneBody"
#print LinIsing.ISO.oneBody
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.oneBody"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.openUpper"
#print LinIsing.ISO.openUpper
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.openUpper"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.pairCount"
#print LinIsing.ISO.pairCount
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.pairCount"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.pairProduct"
#print LinIsing.ISO.pairProduct
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.pairProduct"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.pairSquared"
#print LinIsing.ISO.pairSquared
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.pairSquared"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.particleCoefficient"
#print LinIsing.ISO.particleCoefficient
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.particleCoefficient"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.particleNumber"
#print LinIsing.ISO.particleNumber
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.particleNumber"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.physicalOrder"
#print LinIsing.ISO.physicalOrder
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.physicalOrder"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.plusSpin"
#print LinIsing.ISO.plusSpin
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.plusSpin"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.prefactor"
#print LinIsing.ISO.prefactor
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.prefactor"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.quadraticRoot"
#print LinIsing.ISO.quadraticRoot
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.quadraticRoot"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.rationalJetEvaluation"
#print LinIsing.ISO.rationalJetEvaluation
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.rationalJetEvaluation"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.ray"
#print LinIsing.ISO.ray
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.ray"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.realBeta"
#print LinIsing.ISO.realBeta
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.realBeta"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.realConnected"
#print LinIsing.ISO.realConnected
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.realConnected"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.realFieldResponse"
#print LinIsing.ISO.realFieldResponse
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.realFieldResponse"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.realInterval"
#print LinIsing.ISO.realInterval
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.realInterval"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.realSusceptibility"
#print LinIsing.ISO.realSusceptibility
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.realSusceptibility"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.reduced"
#print LinIsing.ISO.reduced
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.reduced"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.reducedCoupling"
#print LinIsing.ISO.reducedCoupling
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.reducedCoupling"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.resonantOrder"
#print LinIsing.ISO.resonantOrder
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.resonantOrder"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.rightNeighbor"
#print LinIsing.ISO.rightNeighbor
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.rightNeighbor"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.signAngle"
#print LinIsing.ISO.signAngle
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.signAngle"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.signValue"
#print LinIsing.ISO.signValue
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.signValue"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.spinSum"
#print LinIsing.ISO.spinSum
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.spinSum"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.unitNaturalBoundary"
#print LinIsing.ISO.unitNaturalBoundary
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.unitNaturalBoundary"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.ISO.upNeighbor"
#print LinIsing.ISO.upNeighbor
run_cmd Lean.logInfo "TARGET_END|LinIsing.ISO.upNeighbor"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.A"
#print LinIsing.UISDC.A
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.A"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Angular.coefficient"
#print LinIsing.UISDC.Angular.coefficient
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Angular.coefficient"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Angular.coefficientIntegrand"
#print LinIsing.UISDC.Angular.coefficientIntegrand
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Angular.coefficientIntegrand"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Angular.constrainedAngles"
#print LinIsing.UISDC.Angular.constrainedAngles
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Angular.constrainedAngles"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Angular.kernelSign"
#print LinIsing.UISDC.Angular.kernelSign
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Angular.kernelSign"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Angular.momentAngle"
#print LinIsing.UISDC.Angular.momentAngle
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Angular.momentAngle"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Angular.negativeCoefficient"
#print LinIsing.UISDC.Angular.negativeCoefficient
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Angular.negativeCoefficient"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Angular.negativeComplete"
#print LinIsing.UISDC.Angular.negativeComplete
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Angular.negativeComplete"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Angular.noncollinearCoefficient"
#print LinIsing.UISDC.Angular.noncollinearCoefficient
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Angular.noncollinearCoefficient"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Angular.oneBody"
#print LinIsing.UISDC.Angular.oneBody
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Angular.oneBody"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Angular.pair"
#print LinIsing.UISDC.Angular.pair
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Angular.pair"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Angular.root"
#print LinIsing.UISDC.Angular.root
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Angular.root"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Angular.rootEquation"
#print LinIsing.UISDC.Angular.rootEquation
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Angular.rootEquation"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Angular.signedIsotropicCoefficient"
#print LinIsing.UISDC.Angular.signedIsotropicCoefficient
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Angular.signedIsotropicCoefficient"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.Admissible"
#print LinIsing.UISDC.Collar.Admissible
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.Admissible"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.Family"
#print LinIsing.UISDC.Collar.Family
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.Family"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.Family.a"
#print LinIsing.UISDC.Collar.Family.a
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.Family.a"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.Family.b"
#print LinIsing.UISDC.Collar.Family.b
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.Family.b"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.Family.center"
#print LinIsing.UISDC.Collar.Family.center
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.Family.center"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.Family.chart"
#print LinIsing.UISDC.Collar.Family.chart
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.Family.chart"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.Family.logSheet"
#print LinIsing.UISDC.Collar.Family.logSheet
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.Family.logSheet"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.Family.negativeEndpoint"
#print LinIsing.UISDC.Collar.Family.negativeEndpoint
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.Family.negativeEndpoint"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.Family.polyradius"
#print LinIsing.UISDC.Collar.Family.polyradius
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.Family.polyradius"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.allCutoffBudget"
#print LinIsing.UISDC.Collar.allCutoffBudget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.allCutoffBudget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.coeff"
#print LinIsing.UISDC.Collar.coeff
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.coeff"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.edgeModulus"
#print LinIsing.UISDC.Collar.edgeModulus
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.edgeModulus"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.exceptional"
#print LinIsing.UISDC.Collar.exceptional
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.exceptional"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.headAllowed"
#print LinIsing.UISDC.Collar.headAllowed
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.headAllowed"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.inside"
#print LinIsing.UISDC.Collar.inside
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.inside"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.isotropicBudgetTarget"
#print LinIsing.UISDC.Collar.isotropicBudgetTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.isotropicBudgetTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.keep"
#print LinIsing.UISDC.Collar.keep
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.keep"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.mixedDerivative"
#print LinIsing.UISDC.Collar.mixedDerivative
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.mixedDerivative"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.mixedTail"
#print LinIsing.UISDC.Collar.mixedTail
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.mixedTail"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.modulusOn"
#print LinIsing.UISDC.Collar.modulusOn
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.modulusOn"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.noncollinearBudgetTarget"
#print LinIsing.UISDC.Collar.noncollinearBudgetTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.noncollinearBudgetTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.parameterDerivative"
#print LinIsing.UISDC.Collar.parameterDerivative
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.parameterDerivative"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.parameterSet"
#print LinIsing.UISDC.Collar.parameterSet
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.parameterSet"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.physicalParity"
#print LinIsing.UISDC.Collar.physicalParity
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.physicalParity"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.realInterval"
#print LinIsing.UISDC.Collar.realInterval
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.realInterval"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.strip"
#print LinIsing.UISDC.Collar.strip
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.strip"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.tail"
#print LinIsing.UISDC.Collar.tail
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.tail"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.uniformSeries"
#print LinIsing.UISDC.Collar.uniformSeries
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.uniformSeries"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Collar.upperLocalHolomorphic"
#print LinIsing.UISDC.Collar.upperLocalHolomorphic
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Collar.upperLocalHolomorphic"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Coupling"
#print LinIsing.UISDC.Coupling
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Coupling"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.EnergyField.thermalMagnetization"
#print LinIsing.UISDC.EnergyField.thermalMagnetization
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.EnergyField.thermalMagnetization"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.EqualRatio.shortPhase"
#print LinIsing.UISDC.EqualRatio.shortPhase
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.EqualRatio.shortPhase"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.External.Configuration"
#print LinIsing.UISDC.External.Configuration
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.External.Configuration"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.External.conditionalWeight"
#print LinIsing.UISDC.External.conditionalWeight
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.External.conditionalWeight"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.External.correlation"
#print LinIsing.UISDC.External.correlation
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.External.correlation"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.External.finiteLocalEnergy"
#print LinIsing.UISDC.External.finiteLocalEnergy
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.External.finiteLocalEnergy"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.External.gamma"
#print LinIsing.UISDC.External.gamma
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.External.gamma"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.External.homogeneousGibbs"
#print LinIsing.UISDC.External.homogeneousGibbs
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.External.homogeneousGibbs"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.External.plusMean"
#print LinIsing.UISDC.External.plusMean
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.External.plusMean"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.External.publishedONGP"
#print LinIsing.UISDC.External.publishedONGP
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.External.publishedONGP"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.External.publishedSiteParticle"
#print LinIsing.UISDC.External.publishedSiteParticle
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.External.publishedSiteParticle"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.External.realB"
#print LinIsing.UISDC.External.realB
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.External.realB"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.External.realP"
#print LinIsing.UISDC.External.realP
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.External.realP"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.External.realPrefix"
#print LinIsing.UISDC.External.realPrefix
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.External.realPrefix"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.External.realW"
#print LinIsing.UISDC.External.realW
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.External.realW"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.External.spin"
#print LinIsing.UISDC.External.spin
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.External.spin"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.External.splice"
#print LinIsing.UISDC.External.splice
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.External.splice"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.FixedJets.boundaryDerivatives"
#print LinIsing.UISDC.FixedJets.boundaryDerivatives
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.FixedJets.boundaryDerivatives"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Gibbs.boundaryMean"
#print LinIsing.UISDC.Gibbs.boundaryMean
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Gibbs.boundaryMean"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Gibbs.fillBox"
#print LinIsing.UISDC.Gibbs.fillBox
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Gibbs.fillBox"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Gibbs.finiteLaw"
#print LinIsing.UISDC.Gibbs.finiteLaw
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Gibbs.finiteLaw"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Gibbs.flip"
#print LinIsing.UISDC.Gibbs.flip
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Gibbs.flip"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Gibbs.flipEquiv"
#print LinIsing.UISDC.Gibbs.flipEquiv
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Gibbs.flipEquiv"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Gibbs.localSpins"
#print LinIsing.UISDC.Gibbs.localSpins
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Gibbs.localSpins"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Gibbs.zeroFieldDLR"
#print LinIsing.UISDC.Gibbs.zeroFieldDLR
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Gibbs.zeroFieldDLR"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Graph.UnorderedEdge"
#print LinIsing.UISDC.Graph.UnorderedEdge
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Graph.UnorderedEdge"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Graph.exponent"
#print LinIsing.UISDC.Graph.exponent
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Graph.exponent"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Graph.publishedFiniteGraphGHS"
#print LinIsing.UISDC.Graph.publishedFiniteGraphGHS
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Graph.publishedFiniteGraphGHS"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Graph.publishedSimpleGraphGHS"
#print LinIsing.UISDC.Graph.publishedSimpleGraphGHS
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Graph.publishedSimpleGraphGHS"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Graph.sgn"
#print LinIsing.UISDC.Graph.sgn
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Graph.sgn"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Graph.simpleExponent"
#print LinIsing.UISDC.Graph.simpleExponent
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Graph.simpleExponent"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Graph.weights"
#print LinIsing.UISDC.Graph.weights
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Graph.weights"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.IsotropicResponse.IsotropicBoundaryValues"
#print LinIsing.UISDC.IsotropicResponse.IsotropicBoundaryValues
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.IsotropicResponse.IsotropicBoundaryValues"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.IsotropicResponse.PeriodicExpansion"
#print LinIsing.UISDC.IsotropicResponse.PeriodicExpansion
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.IsotropicResponse.PeriodicExpansion"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.IsotropicResponse.manuscript_from_sources"
#check @LinIsing.UISDC.IsotropicResponse.manuscript_from_sources
#print axioms LinIsing.UISDC.IsotropicResponse.manuscript_from_sources
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.IsotropicResponse.manuscript_from_sources"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.Admissible"
#print LinIsing.UISDC.Negative.Admissible
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.Admissible"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.ExtendsOnComponent"
#print LinIsing.UISDC.Negative.ExtendsOnComponent
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.ExtendsOnComponent"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.Family"
#print LinIsing.UISDC.Negative.Family
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.Family"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.Family.center"
#print LinIsing.UISDC.Negative.Family.center
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.Family.center"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.Family.chart"
#print LinIsing.UISDC.Negative.Family.chart
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.Family.chart"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.Family.denominator"
#print LinIsing.UISDC.Negative.Family.denominator
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.Family.denominator"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.Family.logSheet"
#print LinIsing.UISDC.Negative.Family.logSheet
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.Family.logSheet"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.Family.numerator"
#print LinIsing.UISDC.Negative.Family.numerator
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.Family.numerator"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.Family.polyradius"
#print LinIsing.UISDC.Negative.Family.polyradius
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.Family.polyradius"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.Family.radius"
#print LinIsing.UISDC.Negative.Family.radius
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.Family.radius"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.SameSequence"
#print LinIsing.UISDC.Negative.SameSequence
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.SameSequence"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.Transport.jetAt"
#print LinIsing.UISDC.Negative.Transport.jetAt
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.Transport.jetAt"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.Transport.physicalJetGrowth"
#print LinIsing.UISDC.Negative.Transport.physicalJetGrowth
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.Transport.physicalJetGrowth"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.alpha"
#print LinIsing.UISDC.Negative.alpha
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.alpha"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.boundaryJet"
#print LinIsing.UISDC.Negative.boundaryJet
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.boundaryJet"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.centerConstant"
#print LinIsing.UISDC.Negative.centerConstant
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.centerConstant"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.chosenLog"
#print LinIsing.UISDC.Negative.chosenLog
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.chosenLog"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.factorialProduct"
#print LinIsing.UISDC.Negative.factorialProduct
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.factorialProduct"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.full"
#print LinIsing.UISDC.Negative.full
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.full"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.indicator"
#print LinIsing.UISDC.Negative.indicator
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.indicator"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.indicatorConstant"
#print LinIsing.UISDC.Negative.indicatorConstant
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.indicatorConstant"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.inwardDomain"
#print LinIsing.UISDC.Negative.inwardDomain
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.inwardDomain"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.jetAtRadius"
#print LinIsing.UISDC.Negative.jetAtRadius
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.jetAtRadius"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.logModel"
#print LinIsing.UISDC.Negative.logModel
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.logModel"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.middle"
#print LinIsing.UISDC.Negative.middle
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.middle"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.model"
#print LinIsing.UISDC.Negative.model
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.model"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.modelH"
#print LinIsing.UISDC.Negative.modelH
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.modelH"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.negativeIndicatorTarget"
#print LinIsing.UISDC.Negative.negativeIndicatorTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.negativeIndicatorTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.otherMiddleMass"
#print LinIsing.UISDC.Negative.otherMiddleMass
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.otherMiddleMass"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.parameterSet"
#print LinIsing.UISDC.Negative.parameterSet
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.parameterSet"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.phase"
#print LinIsing.UISDC.Negative.phase
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.phase"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.resonantParticle"
#print LinIsing.UISDC.Negative.resonantParticle
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.resonantParticle"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.slope"
#print LinIsing.UISDC.Negative.slope
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.slope"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.tau"
#print LinIsing.UISDC.Negative.tau
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.tau"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.upperLogScale"
#print LinIsing.UISDC.Negative.upperLogScale
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.upperLogScale"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Negative.weight"
#print LinIsing.UISDC.Negative.weight
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Negative.weight"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Noncollinear.cauchyCost"
#print LinIsing.UISDC.Noncollinear.cauchyCost
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Noncollinear.cauchyCost"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.absoluteCollarAdmissible"
#print LinIsing.UISDC.Orientation.absoluteCollarAdmissible
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.absoluteCollarAdmissible"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.absoluteNegativeAdmissible"
#print LinIsing.UISDC.Orientation.absoluteNegativeAdmissible
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.absoluteNegativeAdmissible"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.collarSidesTarget"
#print LinIsing.UISDC.Orientation.collarSidesTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.collarSidesTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.jointBoundaryTarget"
#print LinIsing.UISDC.Orientation.jointBoundaryTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.jointBoundaryTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.lineNegativeTarget"
#print LinIsing.UISDC.Orientation.lineNegativeTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.lineNegativeTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.lowerBudgetTarget"
#print LinIsing.UISDC.Orientation.lowerBudgetTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.lowerBudgetTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.lowerCollarAdmissible"
#print LinIsing.UISDC.Orientation.lowerCollarAdmissible
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.lowerCollarAdmissible"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.lowerInside"
#print LinIsing.UISDC.Orientation.lowerInside
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.lowerInside"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.lowerLocalHolomorphic"
#print LinIsing.UISDC.Orientation.lowerLocalHolomorphic
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.lowerLocalHolomorphic"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.lowerNegativeAdmissible"
#print LinIsing.UISDC.Orientation.lowerNegativeAdmissible
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.lowerNegativeAdmissible"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.lowerNegativeDomain"
#print LinIsing.UISDC.Orientation.lowerNegativeDomain
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.lowerNegativeDomain"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.lowerNegativeTarget"
#print LinIsing.UISDC.Orientation.lowerNegativeTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.lowerNegativeTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.lowerPeriod"
#print LinIsing.UISDC.Orientation.lowerPeriod
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.lowerPeriod"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.lowerPeriodsTarget"
#print LinIsing.UISDC.Orientation.lowerPeriodsTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.lowerPeriodsTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.lowerPrescribed"
#print LinIsing.UISDC.Orientation.lowerPrescribed
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.lowerPrescribed"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.lowerScaled"
#print LinIsing.UISDC.Orientation.lowerScaled
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.lowerScaled"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.lowerStrip"
#print LinIsing.UISDC.Orientation.lowerStrip
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.lowerStrip"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.lowerTransportTarget"
#print LinIsing.UISDC.Orientation.lowerTransportTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.lowerTransportTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.negativeSidesTarget"
#print LinIsing.UISDC.Orientation.negativeSidesTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.negativeSidesTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.physicalNegativeTarget"
#print LinIsing.UISDC.Orientation.physicalNegativeTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.physicalNegativeTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.reflectedCollar"
#print LinIsing.UISDC.Orientation.reflectedCollar
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.reflectedCollar"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.reflectedNegative"
#print LinIsing.UISDC.Orientation.reflectedNegative
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.reflectedNegative"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.sharpTarget"
#print LinIsing.UISDC.Orientation.sharpTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.sharpTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Orientation.upperMixedTarget"
#print LinIsing.UISDC.Orientation.upperMixedTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Orientation.upperMixedTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Phase"
#print LinIsing.UISDC.Phase
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Phase"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Phase.casesOn"
#print LinIsing.UISDC.Phase.casesOn
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Phase.casesOn"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Quantitative.circleArcJets"
#print LinIsing.UISDC.Quantitative.circleArcJets
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Quantitative.circleArcJets"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Quantitative.finitePhysicalJetsTarget"
#print LinIsing.UISDC.Quantitative.finitePhysicalJetsTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Quantitative.finitePhysicalJetsTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Quantitative.physicalTransportTarget"
#print LinIsing.UISDC.Quantitative.physicalTransportTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Quantitative.physicalTransportTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Quantitative.transportedJet"
#print LinIsing.UISDC.Quantitative.transportedJet
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Quantitative.transportedJet"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Quantitative.transportedPhysical"
#print LinIsing.UISDC.Quantitative.transportedPhysical
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Quantitative.transportedPhysical"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Quantitative.unifiedVIITarget"
#print LinIsing.UISDC.Quantitative.unifiedVIITarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Quantitative.unifiedVIITarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.Admissible"
#print LinIsing.UISDC.Radial.Admissible
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.Admissible"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.E"
#print LinIsing.UISDC.Radial.E
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.E"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.H"
#print LinIsing.UISDC.Radial.H
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.H"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.PrimeFamily"
#print LinIsing.UISDC.Radial.PrimeFamily
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.PrimeFamily"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.PrimeFamily.a"
#print LinIsing.UISDC.Radial.PrimeFamily.a
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.PrimeFamily.a"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.PrimeFamily.b"
#print LinIsing.UISDC.Radial.PrimeFamily.b
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.PrimeFamily.b"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.PrimeFamily.high"
#print LinIsing.UISDC.Radial.PrimeFamily.high
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.PrimeFamily.high"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.PrimeFamily.p"
#print LinIsing.UISDC.Radial.PrimeFamily.p
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.PrimeFamily.p"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.angle"
#print LinIsing.UISDC.Radial.angle
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.angle"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.exteriorPhysical"
#print LinIsing.UISDC.Radial.exteriorPhysical
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.exteriorPhysical"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.firstChartAmplitude"
#print LinIsing.UISDC.Radial.firstChartAmplitude
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.firstChartAmplitude"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.g"
#print LinIsing.UISDC.Radial.g
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.g"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.harmonic"
#print LinIsing.UISDC.Radial.harmonic
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.harmonic"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.highExpansion"
#print LinIsing.UISDC.Radial.highExpansion
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.highExpansion"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.lowExpansion"
#print LinIsing.UISDC.Radial.lowExpansion
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.lowExpansion"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.modulus"
#print LinIsing.UISDC.Radial.modulus
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.modulus"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.nAt"
#print LinIsing.UISDC.Radial.nAt
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.nAt"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.pFactor"
#print LinIsing.UISDC.Radial.pFactor
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.pFactor"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.particle"
#print LinIsing.UISDC.Radial.particle
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.particle"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.physicalAmplitude"
#print LinIsing.UISDC.Radial.physicalAmplitude
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.physicalAmplitude"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.radialRemainder"
#print LinIsing.UISDC.Radial.radialRemainder
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.radialRemainder"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.sharpRadialTarget"
#print LinIsing.UISDC.Radial.sharpRadialTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.sharpRadialTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.taylorPart"
#print LinIsing.UISDC.Radial.taylorPart
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.taylorPart"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.theta"
#print LinIsing.UISDC.Radial.theta
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.theta"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Radial.zeta"
#print LinIsing.UISDC.Radial.zeta
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Radial.zeta"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealPlane.BoxStates"
#print LinIsing.UISDC.RealPlane.BoxStates
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealPlane.BoxStates"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealPlane.FiniteBoundaryComparison"
#print LinIsing.UISDC.RealPlane.FiniteBoundaryComparison
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealPlane.FiniteBoundaryComparison"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealPlane.HomogeneousPairMixture"
#print LinIsing.UISDC.RealPlane.HomogeneousPairMixture
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealPlane.HomogeneousPairMixture"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealPlane.OrderedPlaneSeries"
#print LinIsing.UISDC.RealPlane.OrderedPlaneSeries
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealPlane.OrderedPlaneSeries"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealPlane.PlusPairLimit"
#print LinIsing.UISDC.RealPlane.PlusPairLimit
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealPlane.PlusPairLimit"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealPlane.Rectangle"
#print LinIsing.UISDC.RealPlane.Rectangle
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealPlane.Rectangle"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealPlane.Side"
#print LinIsing.UISDC.RealPlane.Side
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealPlane.Side"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealPlane.cylinderPair"
#print LinIsing.UISDC.RealPlane.cylinderPair
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealPlane.cylinderPair"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealPlane.flippedPair"
#print LinIsing.UISDC.RealPlane.flippedPair
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealPlane.flippedPair"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealPlane.freeTwoSpin"
#print LinIsing.UISDC.RealPlane.freeTwoSpin
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealPlane.freeTwoSpin"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealPlane.freeWeight"
#print LinIsing.UISDC.RealPlane.freeWeight
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealPlane.freeWeight"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealPlane.manuscript_from_sources"
#check @LinIsing.UISDC.RealPlane.manuscript_from_sources
#print axioms LinIsing.UISDC.RealPlane.manuscript_from_sources
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealPlane.manuscript_from_sources"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealPlane.periodicPair"
#print LinIsing.UISDC.RealPlane.periodicPair
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealPlane.periodicPair"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealPlane.planePair"
#print LinIsing.UISDC.RealPlane.planePair
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealPlane.planePair"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Edges.east"
#print LinIsing.UISDC.RealSpin.Edges.east
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Edges.east"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Edges.free"
#print LinIsing.UISDC.RealSpin.Edges.free
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Edges.free"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Edges.freePart"
#print LinIsing.UISDC.RealSpin.Edges.freePart
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Edges.freePart"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Edges.inner"
#print LinIsing.UISDC.RealSpin.Edges.inner
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Edges.inner"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Edges.north"
#print LinIsing.UISDC.RealSpin.Edges.north
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Edges.north"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Edges.Λ"
#print LinIsing.UISDC.RealSpin.Edges.Λ
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Edges.Λ"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Equality.Magnetic"
#print LinIsing.UISDC.RealSpin.Equality.Magnetic
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Equality.Magnetic"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Equality.Slices"
#print LinIsing.UISDC.RealSpin.Equality.Slices
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Equality.Slices"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Equality.all_high_states"
#check @LinIsing.UISDC.RealSpin.Equality.all_high_states
#print axioms LinIsing.UISDC.RealSpin.Equality.all_high_states
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Equality.all_high_states"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Equality.all_sources"
#check @LinIsing.UISDC.RealSpin.Equality.all_sources
#print axioms LinIsing.UISDC.RealSpin.Equality.all_sources
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Equality.all_sources"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Equality.combine"
#print LinIsing.UISDC.RealSpin.Equality.combine
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Equality.combine"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Equality.freeLaw"
#print LinIsing.UISDC.RealSpin.Equality.freeLaw
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Equality.freeLaw"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Equality.full_mixture_all"
#check @LinIsing.UISDC.RealSpin.Equality.full_mixture_all
#print axioms LinIsing.UISDC.RealSpin.Equality.full_mixture_all
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Equality.full_mixture_all"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Equality.invert"
#print LinIsing.UISDC.RealSpin.Equality.invert
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Equality.invert"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Equality.measurable_flip"
#check @LinIsing.UISDC.RealSpin.Equality.measurable_flip
#print axioms LinIsing.UISDC.RealSpin.Equality.measurable_flip
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Equality.measurable_flip"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Equality.reverse"
#print LinIsing.UISDC.RealSpin.Equality.reverse
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Equality.reverse"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Equality.revised_anisotropic"
#check @LinIsing.UISDC.RealSpin.Equality.revised_anisotropic
#print axioms LinIsing.UISDC.RealSpin.Equality.revised_anisotropic
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Equality.revised_anisotropic"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Equality.symmetric"
#print LinIsing.UISDC.RealSpin.Equality.symmetric
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Equality.symmetric"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Equality.true_box_states"
#check @LinIsing.UISDC.RealSpin.Equality.true_box_states
#print axioms LinIsing.UISDC.RealSpin.Equality.true_box_states
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Equality.true_box_states"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Equality.via_equilibrium"
#check @LinIsing.UISDC.RealSpin.Equality.via_equilibrium
#print axioms LinIsing.UISDC.RealSpin.Equality.via_equilibrium
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Equality.via_equilibrium"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Plus.Cylinder"
#print LinIsing.UISDC.RealSpin.Plus.Cylinder
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Plus.Cylinder"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Plus.FunctionOnSpins"
#print LinIsing.UISDC.RealSpin.Plus.FunctionOnSpins
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Plus.FunctionOnSpins"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Plus.Realizes"
#print LinIsing.UISDC.RealSpin.Plus.Realizes
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Plus.Realizes"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Plus.extMean"
#print LinIsing.UISDC.RealSpin.Plus.extMean
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Plus.extMean"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Two.Obs"
#print LinIsing.UISDC.RealSpin.Two.Obs
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Two.Obs"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.Two.avg"
#print LinIsing.UISDC.RealSpin.Two.avg
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.Two.avg"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.isotropic_sites_and_response"
#check @LinIsing.UISDC.RealSpin.isotropic_sites_and_response
#print axioms LinIsing.UISDC.RealSpin.isotropic_sites_and_response
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.isotropic_sites_and_response"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.manuscript_anisotropic"
#check @LinIsing.UISDC.RealSpin.manuscript_anisotropic
#print axioms LinIsing.UISDC.RealSpin.manuscript_anisotropic
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.manuscript_anisotropic"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.RealSpin.manuscript_isotropic"
#check @LinIsing.UISDC.RealSpin.manuscript_isotropic
#print axioms LinIsing.UISDC.RealSpin.manuscript_isotropic
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.RealSpin.manuscript_isotropic"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.S"
#print LinIsing.UISDC.S
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.S"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.SeparantProof.scalarEnergy"
#print LinIsing.UISDC.SeparantProof.scalarEnergy
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.SeparantProof.scalarEnergy"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.T"
#print LinIsing.UISDC.T
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.T"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.Extends"
#print LinIsing.UISDC.Targets.Extends
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.Extends"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.Pseudoconvex"
#print LinIsing.UISDC.Targets.Pseudoconvex
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.Pseudoconvex"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.absoluteSiteSum"
#print LinIsing.UISDC.Targets.absoluteSiteSum
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.absoluteSiteSum"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.couplingDomainsTarget"
#print LinIsing.UISDC.Targets.couplingDomainsTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.couplingDomainsTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.differentialTranscendenceTarget"
#print LinIsing.UISDC.Targets.differentialTranscendenceTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.differentialTranscendenceTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.differentialTranscendentalAt"
#print LinIsing.UISDC.Targets.differentialTranscendentalAt
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.differentialTranscendentalAt"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.disk"
#print LinIsing.UISDC.Targets.disk
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.disk"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.edgeB"
#print LinIsing.UISDC.Targets.edgeB
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.edgeB"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.edgeH"
#print LinIsing.UISDC.Targets.edgeH
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.edgeH"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.equalCouplingsTarget"
#print LinIsing.UISDC.Targets.equalCouplingsTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.equalCouplingsTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.exterior"
#print LinIsing.UISDC.Targets.exterior
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.exterior"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.fixedRatioTarget"
#print LinIsing.UISDC.Targets.fixedRatioTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.fixedRatioTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.isoCoefficient"
#print LinIsing.UISDC.Targets.isoCoefficient
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.isoCoefficient"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.isoReduced"
#print LinIsing.UISDC.Targets.isoReduced
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.isoReduced"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.jointBoundaryTarget"
#print LinIsing.UISDC.Targets.jointBoundaryTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.jointBoundaryTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.leadingPeriod"
#print LinIsing.UISDC.Targets.leadingPeriod
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.leadingPeriod"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.lowOnsite"
#print LinIsing.UISDC.Targets.lowOnsite
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.lowOnsite"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.mixedDerivative"
#print LinIsing.UISDC.Targets.mixedDerivative
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.mixedDerivative"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.naturalBoundary"
#print LinIsing.UISDC.Targets.naturalBoundary
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.naturalBoundary"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.noUnramifiedExit"
#print LinIsing.UISDC.Targets.noUnramifiedExit
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.noUnramifiedExit"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.physicalFunctionsTarget"
#print LinIsing.UISDC.Targets.physicalFunctionsTarget
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.physicalFunctionsTarget"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.positiveAndEvenPeriods"
#print LinIsing.UISDC.Targets.positiveAndEvenPeriods
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.positiveAndEvenPeriods"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.profileP"
#print LinIsing.UISDC.Targets.profileP
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.profileP"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.profileQ"
#print LinIsing.UISDC.Targets.profileQ
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.profileQ"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.regularFace"
#print LinIsing.UISDC.Targets.regularFace
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.regularFace"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.selectedPhase"
#print LinIsing.UISDC.Targets.selectedPhase
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.selectedPhase"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.shift"
#print LinIsing.UISDC.Targets.shift
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.shift"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.sliceRegion"
#print LinIsing.UISDC.Targets.sliceRegion
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.sliceRegion"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.Targets.transfer"
#print LinIsing.UISDC.Targets.transfer
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.Targets.transfer"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.angularCube"
#print LinIsing.UISDC.angularCube
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.angularCube"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.circleRadius"
#print LinIsing.UISDC.circleRadius
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.circleRadius"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.circleValue"
#print LinIsing.UISDC.circleValue
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.circleValue"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.dispersion"
#print LinIsing.UISDC.dispersion
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.dispersion"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.domainH"
#print LinIsing.UISDC.domainH
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.domainH"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.domainL"
#print LinIsing.UISDC.domainL
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.domainL"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.doubleSiteAt"
#print LinIsing.UISDC.doubleSiteAt
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.doubleSiteAt"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.energySusceptibility"
#print LinIsing.UISDC.energySusceptibility
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.energySusceptibility"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.finiteTwoSpin"
#print LinIsing.UISDC.finiteTwoSpin
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.finiteTwoSpin"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.fullSiteSum"
#print LinIsing.UISDC.fullSiteSum
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.fullSiteSum"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.globalParticle"
#print LinIsing.UISDC.globalParticle
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.globalParticle"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.globalPrefix"
#print LinIsing.UISDC.globalPrefix
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.globalPrefix"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.instDecidableEqPhase"
#print LinIsing.UISDC.instDecidableEqPhase
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.instDecidableEqPhase"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.lineSusceptibility"
#print LinIsing.UISDC.lineSusceptibility
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.lineSusceptibility"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.p"
#print LinIsing.UISDC.p
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.p"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.pairH"
#print LinIsing.UISDC.pairH
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.pairH"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.particleIndex"
#print LinIsing.UISDC.particleIndex
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.particleIndex"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.phaseDomain"
#print LinIsing.UISDC.phaseDomain
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.phaseDomain"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.realConnected"
#print LinIsing.UISDC.realConnected
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.realConnected"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.realPhase"
#print LinIsing.UISDC.realPhase
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.realPhase"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.realSquaredMagnetization"
#print LinIsing.UISDC.realSquaredMagnetization
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.realSquaredMagnetization"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.realTwoSpin"
#print LinIsing.UISDC.realTwoSpin
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.realTwoSpin"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.safeRadius"
#print LinIsing.UISDC.safeRadius
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.safeRadius"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.siteWeight"
#print LinIsing.UISDC.siteWeight
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.siteWeight"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.slice"
#print LinIsing.UISDC.slice
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.slice"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.spectrum"
#print LinIsing.UISDC.spectrum
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.spectrum"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.susceptibility"
#print LinIsing.UISDC.susceptibility
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.susceptibility"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.w"
#print LinIsing.UISDC.w
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.w"
run_cmd Lean.logInfo "TARGET_BEGIN|LinIsing.UISDC.z"
#print LinIsing.UISDC.z
run_cmd Lean.logInfo "TARGET_END|LinIsing.UISDC.z"
