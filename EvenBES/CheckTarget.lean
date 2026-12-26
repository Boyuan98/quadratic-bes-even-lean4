import TemplateAll
open BES Filter Topology Finset
open scoped Classical

/-! Independent statement test.  There is no admissibility constraint in
    the maximum below apart from the single k-edge condition. -/
theorem rawCheck (k : ℕ) (hk : 8 ≤ k) (e : Even k) :
    Tendsto (fun n : ℕ =>
      (((((univ : Finset (Fin n)).powerset.powerset).filter
        (fun G => (∀ e ∈ G, e.card = 3) ∧ ∀ S ⊆ G, S.card = k →
          k+3 ≤ (S.biUnion id).card)).sup card : ℕ) : ℝ) / (n:ℝ)^2) atTop
      (𝓝 (if ¬ 3 ∣ k then 3/16 else if k % 12 = 6 then 2/11
        else let z := ∑ j ∈ range (k/4), Rec.f (j+1) 1
             (2*(z:ℝ)+1)/(12*(z:ℝ)+4))) := theorem11Raw k hk e

theorem originalTarget : BES.Theorem11 := BES.statementVerified

set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option format.width 118

#print rawCheck
#print axioms rawCheck
#print axioms originalTarget

#print BES.Fam
#print BES.V
#print BES.Triple
#print BES.Tight
#print BES.Adm
#print BES.Avoid
#print BES.Witness
#print BES.pairs
#print BES.systems
#print BES.extremum
#print BES.density
#print BES.admDensity
#print BES.piBES
#print BES.paperMax
#print BES.Theorem11
#print BES.answer
#print BES.Rec.Recurrence41
#print BES.Rec.weighted
#print BES.Rec.coeffZ
#print BES.Rec.zeroZ
#print BES.Rec.oneZ
#print BES.Rec.twoZ
#print BES.Rec.f
#print BES.incoming
#print BES.rows
#print BES.column
#print BES.D
#print BES.Construct.PackAll
#print BES.Construct.Lower
#print BES.Construct.Profitable
#print BES.Seeds.Valid
#print BES.Seeds.Lift
#print BES.PaperSeed
#print BES.Construct.Dense
#print BES.Greedy.Board
#print BES.Greedy.Board.Regular
#print BES.Greedy.Board.Indep
#print BES.Greedy.Board.Wide
#print BES.Assembly.Inputs

#check @BES.theorem11Standalone
#print axioms BES.theorem11Standalone
#check @BES.theorem11Paper
#print axioms BES.theorem11Paper
#check @BES.theorem11Raw
#print axioms BES.theorem11Raw
#check @BES.theorem11Explicit
#print axioms BES.theorem11Explicit
#check @BES.theorem11
#print axioms BES.theorem11
#check @BES.statementVerified
#print axioms BES.statementVerified
#check @BES.lower11
#print axioms BES.lower11
#check @BES.upper11
#print axioms BES.upper11
#check @BES.squeeze11
#print axioms BES.squeeze11
#check @BES.both11
#print axioms BES.both11
#check @BES.value11
#print axioms BES.value11
#check @BES.branches11
#print axioms BES.branches11
#check @BES.greatest
#print axioms BES.greatest
#check @BES.paperMax_eq
#print axioms BES.paperMax_eq
#check @BES.atTwelve
#print axioms BES.atTwelve
#check @BES.sumD
#print axioms BES.sumD
#check @BES.tableD
#print axioms BES.tableD
#check @BES.tablePi
#print axioms BES.tablePi
#check @BES.strictTwelve
#print axioms BES.strictTwelve
#check @BES.error12
#print axioms BES.error12
#check @BES.corollary12Rate
#print axioms BES.corollary12Rate
#check @BES.multiplesLimit
#print axioms BES.multiplesLimit
#check @BES.corollary12
#print axioms BES.corollary12
#check @BES.piTwo
#print axioms BES.piTwo
#check @BES.piFour
#print axioms BES.piFour
#check @BES.piSix
#print axioms BES.piSix
#check @BES.allEven
#print axioms BES.allEven
#check @BES.theorem21
#print axioms BES.theorem21
#check @BES.theorem22
#print axioms BES.theorem22
#check @BES.theorem22Any
#print axioms BES.theorem22Any
#check @BES.packAdmissibleAny
#print axioms BES.packAdmissibleAny
#check @BES.pairsIffConfig
#print axioms BES.pairsIffConfig
#check @BES.girthIff
#print axioms BES.girthIff
#check @BES.supportHalf
#print axioms BES.supportHalf
#check @BES.supportingPack
#print axioms BES.supportingPack
#check @BES.theorem31
#print axioms BES.theorem31
#check @BES.lemma32Any
#print axioms BES.lemma32Any
#check @BES.theorem41
#print axioms BES.theorem41
#check @BES.exact41
#print axioms BES.exact41
#check @BES.pi51
#print axioms BES.pi51
#check @BES.theorem62
#print axioms BES.theorem62
#check @BES.pi91
#print axioms BES.pi91
#check @BES.theorem93
#print axioms BES.theorem93
#check @BES.pi94
#print axioms BES.pi94
#check @BES.Construct.profitable
#print axioms BES.Construct.profitable
#check @BES.Construct.profitableCopies
#print axioms BES.Construct.profitableCopies
#check @BES.Construct.lemma32
#print axioms BES.Construct.lemma32
#check @BES.Construct.liftHalf
#print axioms BES.Construct.liftHalf
#check @BES.Greedy.matching
#print axioms BES.Greedy.matching
#check @BES.Construct.packCovered
#print axioms BES.Construct.packCovered
#check @BES.Construct.packAdmissible
#print axioms BES.Construct.packAdmissible
#check @BES.Construct.packAll
#print axioms BES.Construct.packAll
#check @BES.Construct.packing
#print axioms BES.Construct.packing
#check @BES.Construct.reduction
#print axioms BES.Construct.reduction
#check @BES.Construct.direct
#print axioms BES.Construct.direct
#check @BES.Construct.mainInputs
#print axioms BES.Construct.mainInputs
#check @BES.Construct.throughAssembly
#print axioms BES.Construct.throughAssembly
#check @BES.Construct.finiteAvoid
#print axioms BES.Construct.finiteAvoid
#check @BES.Construct.envelope
#print axioms BES.Construct.envelope
#check @BES.Construct.limitBoth
#print axioms BES.Construct.limitBoth
#check @BES.Construct.upper
#print axioms BES.Construct.upper
#check @BES.Construct.greedyEnds
#print axioms BES.Construct.greedyEnds
#check @BES.Construct.orderIndependent
#print axioms BES.Construct.orderIndependent
#check @BES.Construct.algorithm41
#print axioms BES.Construct.algorithm41
#check @BES.Construct.countIdeals
#print axioms BES.Construct.countIdeals
#check @BES.Construct.lemma42Nodes
#print axioms BES.Construct.lemma42Nodes
#check @BES.Tree.exactRec
#print axioms BES.Tree.exactRec
#check @BES.Tree.countF
#print axioms BES.Tree.countF
#check @BES.Tree.lemma42
#print axioms BES.Tree.lemma42
#check @BES.Rec.exactIncoming
#print axioms BES.Rec.exactIncoming
#check @BES.Rec.divisible
#print axioms BES.Rec.divisible
#check @BES.Rec.allSteps
#print axioms BES.Rec.allSteps
#check @BES.Rec.existsUnique
#print axioms BES.Rec.existsUnique
#check @BES.Rec.Wstep
#print axioms BES.Rec.Wstep
#check @BES.Rec.Wbounds
#print axioms BES.Rec.Wbounds
#check @BES.firstNine
#print axioms BES.firstNine
#check @BES.Growth.paper51
#print axioms BES.Growth.paper51
#check @BES.Incidence.lemma52_paper
#print axioms BES.Incidence.lemma52_paper
#check @BES.Reserve.lemma53
#print axioms BES.Reserve.lemma53
#check @BES.Chains.lemma54
#print axioms BES.Chains.lemma54
#check @BES.TypeA.paper55
#print axioms BES.TypeA.paper55
#check @BES.Growth.paper56
#print axioms BES.Growth.paper56
#check @BES.Growth.paper57
#print axioms BES.Growth.paper57
#check @BES.Six.theorem61
#print axioms BES.Six.theorem61
#check @BES.Six.precise61
#print axioms BES.Six.precise61
#check @BES.Six.theorem62
#print axioms BES.Six.theorem62
#check @BES.Seven.real71
#print axioms BES.Seven.real71
#check @BES.Eight.theorem81
#print axioms BES.Eight.theorem81
#check @BES.Eight.precise81
#print axioms BES.Eight.precise81
#check @BES.Block.lemma82
#print axioms BES.Block.lemma82
#check @BES.Nine.theorem91
#print axioms BES.Nine.theorem91
#check @BES.Nine.claim92
#print axioms BES.Nine.claim92
#check @BES.Nine.finite94
#print axioms BES.Nine.finite94
#check @BES.Nine.remaining
#print axioms BES.Nine.remaining
#check @BES.Ten.lemma101
#print axioms BES.Ten.lemma101
#check @BES.Ten.lemma111
#print axioms BES.Ten.lemma111
#check @BES.Ten.eqNine
#print axioms BES.Ten.eqNine
#check @BES.Obstruction.naiveFails
#print axioms BES.Obstruction.naiveFails

-- Explicit types and dependencies for the manuscript revision.
#check @BES.Revision.admBound
#print axioms BES.Revision.admBound
#check @BES.Revision.revisedUpper
#print axioms BES.Revision.revisedUpper
#check @BES.Revision.revisedLimit
#print axioms BES.Revision.revisedLimit
#check @BES.Revision.alternateStandalone
#print axioms BES.Revision.alternateStandalone
#check @BES.Revision.Blocks.conditionOfOrdinary
#print axioms BES.Revision.Blocks.conditionOfOrdinary
#check @BES.Revision.Blocks.exclude
#print axioms BES.Revision.Blocks.exclude
#check @BES.Revision.Blocks.fiveAtEach
#print axioms BES.Revision.Blocks.fiveAtEach
#check @BES.Revision.Blocks.limit57
#print axioms BES.Revision.Blocks.limit57
#check @BES.Revision.Blocks.fourBlock
#print axioms BES.Revision.Blocks.fourBlock
#check @BES.Revision.Blocks.sixBlock
#print axioms BES.Revision.Blocks.sixBlock
#check @BES.Revision.Blocks.threeContacts
#print axioms BES.Revision.Blocks.threeContacts
#check @BES.Revision.Boundary.singleContact
#print axioms BES.Revision.Boundary.singleContact
#check @BES.Revision.Boundary.firstRows
#print axioms BES.Revision.Boundary.firstRows
#check @BES.Revision.Boundary.halfAndMargins
#print axioms BES.Revision.Boundary.halfAndMargins
#check @BES.Revision.Boundary.lastRows
#print axioms BES.Revision.Boundary.lastRows
#check @BES.Revision.Boundary.threshold
#print axioms BES.Revision.Boundary.threshold
#check @BES.Revision.Boundary.thresholdStart
#print axioms BES.Revision.Boundary.thresholdStart
#check @BES.Revision.Boundary.missing
#print axioms BES.Revision.Boundary.missing
#check @BES.Revision.Boundary.sharedRoot
#print axioms BES.Revision.Boundary.sharedRoot
#check @BES.Revision.Chain.keeps
#print axioms BES.Revision.Chain.keeps
#check @BES.Revision.Chain.enlarge
#print axioms BES.Revision.Chain.enlarge
#check @BES.Revision.Chain.histMem
#print axioms BES.Revision.Chain.histMem
#check @BES.Revision.Chain.histSum
#print axioms BES.Revision.Chain.histSum
#check @BES.Revision.Chain.asTrail
#print axioms BES.Revision.Chain.asTrail
#check @BES.Revision.Chain.splitRows
#print axioms BES.Revision.Chain.splitRows
#check @BES.Revision.Chain.nextStage
#print axioms BES.Revision.Chain.nextStage
#check @BES.Revision.Chain.Plan.next
#print axioms BES.Revision.Chain.Plan.next
#check @BES.Revision.Chain.Plan.exact
#print axioms BES.Revision.Chain.Plan.exact
#check @BES.Revision.Chain.totalCell
#print axioms BES.Revision.Chain.totalCell
#check @BES.Revision.Chain.totalStep
#print axioms BES.Revision.Chain.totalStep
#check @BES.Revision.Chain.staged
#print axioms BES.Revision.Chain.staged
#check @BES.Revision.Chain.withReserves
#print axioms BES.Revision.Chain.withReserves
#check @BES.Revision.Cost.seven
#print axioms BES.Revision.Cost.seven
#check @BES.Revision.Cost.near
#print axioms BES.Revision.Cost.near
#check @BES.Revision.Cost.fourI
#print axioms BES.Revision.Cost.fourI
#check @BES.Revision.Cost.fourII
#print axioms BES.Revision.Cost.fourII
#check @BES.Revision.Cost.sixI
#print axioms BES.Revision.Cost.sixI
#check @BES.Revision.Cost.sixII
#print axioms BES.Revision.Cost.sixII
#check @BES.Revision.Cost.gains
#print axioms BES.Revision.Cost.gains
#check @BES.Revision.RowOne.gainOf
#print axioms BES.Revision.RowOne.gainOf
#check @BES.Revision.RowOne.restoredMass
#print axioms BES.Revision.RowOne.restoredMass
#check @BES.Revision.RowOne.supportedAbove
#print axioms BES.Revision.RowOne.supportedAbove
#check @BES.Revision.RowOne.precise81
#print axioms BES.Revision.RowOne.precise81
#check @BES.Revision.RowOne.theorem81
#print axioms BES.Revision.RowOne.theorem81
#check @BES.Revision.Eighteen.outside
#print axioms BES.Revision.Eighteen.outside
#check @BES.Revision.Eighteen.countInter
#print axioms BES.Revision.Eighteen.countInter
#check @BES.Revision.Eighteen.elevenHits
#print axioms BES.Revision.Eighteen.elevenHits
#check @BES.Revision.Eighteen.matching
#print axioms BES.Revision.Eighteen.matching
#check @BES.Revision.Eighteen.budget
#print axioms BES.Revision.Eighteen.budget
#check @BES.Revision.Eighteen.pointwise
#print axioms BES.Revision.Eighteen.pointwise
#check @BES.Revision.Eighteen.sumPairs
#print axioms BES.Revision.Eighteen.sumPairs
#check @BES.Revision.Eighteen.restore18
#print axioms BES.Revision.Eighteen.restore18
#check @BES.Revision.Sparse.atMostOne
#print axioms BES.Revision.Sparse.atMostOne
#check @BES.Revision.Sparse.describeTwo
#print axioms BES.Revision.Sparse.describeTwo
#check @BES.Revision.Sparse.extensionDiamond
#print axioms BES.Revision.Sparse.extensionDiamond
#check @BES.Revision.Sparse.lockOrRoot
#print axioms BES.Revision.Sparse.lockOrRoot
#check @BES.Revision.Sparse.extensionIff
#print axioms BES.Revision.Sparse.extensionIff
#check @BES.Revision.Sparse.completePrimaries
#print axioms BES.Revision.Sparse.completePrimaries
#check @BES.Revision.Sparse.whenExtra
#print axioms BES.Revision.Sparse.whenExtra
#check @BES.Revision.Sparse.offProper
#print axioms BES.Revision.Sparse.offProper
#check @BES.Revision.Sparse.twoGaps
#print axioms BES.Revision.Sparse.twoGaps
#check @BES.Revision.Sparse.betweenSize
#print axioms BES.Revision.Sparse.betweenSize
#check @BES.Revision.Sparse.sixFromSecondary
#print axioms BES.Revision.Sparse.sixFromSecondary
#check @BES.Revision.Sparse.fourBetween
#print axioms BES.Revision.Sparse.fourBetween
#check @BES.Revision.Sparse.extraGeometry
#print axioms BES.Revision.Sparse.extraGeometry
#check @BES.Revision.Sparse.ruleBoth
#print axioms BES.Revision.Sparse.ruleBoth
#check @BES.Revision.Sparse.gapRequests
#print axioms BES.Revision.Sparse.gapRequests
#check @BES.Revision.Sparse.fiveIsLong
#print axioms BES.Revision.Sparse.fiveIsLong
#check @BES.Revision.Sparse.lateNotFive
#print axioms BES.Revision.Sparse.lateNotFive
#check @BES.Revision.Sparse.lateNotGap
#print axioms BES.Revision.Sparse.lateNotGap
#check @BES.Revision.Sparse.latePath
#print axioms BES.Revision.Sparse.latePath
#check @BES.Revision.Sparse.fixedOffset
#print axioms BES.Revision.Sparse.fixedOffset
#check @BES.Revision.Sparse.atBlock
#print axioms BES.Revision.Sparse.atBlock
#check @BES.Revision.removeMarked
#print axioms BES.Revision.removeMarked
#check @BES.Revision.addGood
#print axioms BES.Revision.addGood
#check @BES.Revision.addMarked
#print axioms BES.Revision.addMarked
#check @BES.Revision.legalDisjoint
#print axioms BES.Revision.legalDisjoint
#check @BES.Revision.markedBijection
#print axioms BES.Revision.markedBijection
#check @BES.Revision.byLeaves
#print axioms BES.Revision.byLeaves
#check @BES.Revision.totalIdeals
#print axioms BES.Revision.totalIdeals
#check @BES.Revision.markedMaxima
#print axioms BES.Revision.markedMaxima
#check @BES.Revision.interchange
#print axioms BES.Revision.interchange
#check @BES.Revision.altFirst
#print axioms BES.Revision.altFirst
#check @BES.Revision.altSecond
#print axioms BES.Revision.altSecond
#check @BES.Revision.divisionFreeA
#print axioms BES.Revision.divisionFreeA
#check @BES.Revision.divisionFreeF
#print axioms BES.Revision.divisionFreeF
#check @BES.Revision.actualCounts
#print axioms BES.Revision.actualCounts
#check @BES.Revision.countsUnique
#print axioms BES.Revision.countsUnique
#check @BES.Revision.Paths.endpoints
#print axioms BES.Revision.Paths.endpoints
#check @BES.Revision.Paths.capNeeded
#print axioms BES.Revision.Paths.capNeeded
#check @BES.Revision.Paths.twoIdeals
#print axioms BES.Revision.Paths.twoIdeals
#check @BES.Revision.Paths.sevenLengths
#print axioms BES.Revision.Paths.sevenLengths
#check @BES.Revision.Paths.noOverlap
#print axioms BES.Revision.Paths.noOverlap
#check @BES.Revision.Paths.twoSevens
#print axioms BES.Revision.Paths.twoSevens
#check @BES.Revision.Paths.simpleFive
#print axioms BES.Revision.Paths.simpleFive
#check @BES.Revision.Paths.sharedContact
#print axioms BES.Revision.Paths.sharedContact
#check @BES.Revision.Sparse.atGaps
#print axioms BES.Revision.Sparse.atGaps
#check @BES.Revision.Sparse.atStop
#print axioms BES.Revision.Sparse.atStop
#check @BES.Revision.Sparse.atEnd
#print axioms BES.Revision.Sparse.atEnd
#check @BES.Revision.Sparse.perPrimary
#print axioms BES.Revision.Sparse.perPrimary
#check @BES.Revision.Sparse.extraSub
#print axioms BES.Revision.Sparse.extraSub
#check @BES.Revision.Sparse.extraCount
#print axioms BES.Revision.Sparse.extraCount
#check @BES.Revision.Sparse.crossInfo
#print axioms BES.Revision.Sparse.crossInfo
#check @BES.Revision.Sparse.crossDisjoint
#print axioms BES.Revision.Sparse.crossDisjoint
#check @BES.Revision.Sparse.levels
#print axioms BES.Revision.Sparse.levels
#check @BES.Revision.Sparse.exactFee
#print axioms BES.Revision.Sparse.exactFee
#check @BES.Revision.Sparse.amountBound
#print axioms BES.Revision.Sparse.amountBound
#check @BES.Revision.Sparse.dominated
#print axioms BES.Revision.Sparse.dominated
#check @BES.Revision.Sparse.splitWeight
#print axioms BES.Revision.Sparse.splitWeight
#check @BES.Revision.Sparse.filled
#print axioms BES.Revision.Sparse.filled
#check @BES.Revision.Sparse.laterCredit
#print axioms BES.Revision.Sparse.laterCredit
#check @BES.Revision.Sparse.sumPoints
#print axioms BES.Revision.Sparse.sumPoints
#check @BES.Revision.Restore.Fork.info
#print axioms BES.Revision.Restore.Fork.info
#check @BES.Revision.Restore.Fork.append
#print axioms BES.Revision.Restore.Fork.append
#check @BES.Revision.Restore.advance
#print axioms BES.Revision.Restore.advance
#check @BES.Revision.Restore.Available.pos
#print axioms BES.Revision.Restore.Available.pos
#check @BES.Revision.Restore.Available.top
#print axioms BES.Revision.Restore.Available.top
#check @BES.Revision.Restore.Available.card
#print axioms BES.Revision.Restore.Available.card
#check @BES.Revision.Restore.Available.small
#print axioms BES.Revision.Restore.Available.small
#check @BES.Revision.Restore.Available.tight
#print axioms BES.Revision.Restore.Available.tight
#check @BES.Revision.Restore.Available.tiny
#print axioms BES.Revision.Restore.Available.tiny
#check @BES.Revision.Restore.Available.range
#print axioms BES.Revision.Restore.Available.range
#check @BES.Revision.Restore.Available.choices
#print axioms BES.Revision.Restore.Available.choices
#check @BES.Revision.Restore.choose
#print axioms BES.Revision.Restore.choose
#check @BES.Revision.Restore.terminates
#print axioms BES.Revision.Restore.terminates
#check @BES.Revision.Restore.outside
#print axioms BES.Revision.Restore.outside
#check @BES.Revision.Restore.extendBundle
#print axioms BES.Revision.Restore.extendBundle
#check @BES.Revision.Restore.overlap63
#print axioms BES.Revision.Restore.overlap63
#check @BES.Revision.Restore.manySpare
#print axioms BES.Revision.Restore.manySpare
#check @BES.Revision.Restore.laterArea
#print axioms BES.Revision.Restore.laterArea
#check @BES.Revision.Restore.Procedure.available
#print axioms BES.Revision.Restore.Procedure.available
#check @BES.Revision.Restore.Procedure.apart
#print axioms BES.Revision.Restore.Procedure.apart
#check @BES.Revision.Restore.afterSub
#print axioms BES.Revision.Restore.afterSub
#check @BES.Revision.Restore.atStep
#print axioms BES.Revision.Restore.atStep
#check @BES.Revision.Restore.finished
#print axioms BES.Revision.Restore.finished
#check @BES.Revision.Restore.noTightD
#print axioms BES.Revision.Restore.noTightD
#check @BES.Revision.Restore.supported
#print axioms BES.Revision.Restore.supported
#check @BES.Revision.Restore.surviving
#print axioms BES.Revision.Restore.surviving
#check @BES.Revision.Restore.oneStep
#print axioms BES.Revision.Restore.oneStep
#check @BES.Revision.Restore.accounting
#print axioms BES.Revision.Restore.accounting
#check @BES.Revision.Restore.lemma63
#print axioms BES.Revision.Restore.lemma63
#check @BES.Revision.Restore.totalGain
#print axioms BES.Revision.Restore.totalGain
#check @BES.Revision.Restore.massBound
#print axioms BES.Revision.Restore.massBound
#check @BES.Revision.Restore.residual
#print axioms BES.Revision.Restore.residual
#check @BES.Revision.Restore.asPick
#print axioms BES.Revision.Restore.asPick
#check @BES.Revision.Restore.payment
#print axioms BES.Revision.Restore.payment
#check @BES.Revision.Restore.theorem91Via63
#print axioms BES.Revision.Restore.theorem91Via63
#check @BES.Revision.Return.gapIff
#print axioms BES.Revision.Return.gapIff
#check @BES.Revision.Return.listedLong
#print axioms BES.Revision.Return.listedLong
#check @BES.Revision.Return.bothOfLong
#print axioms BES.Revision.Return.bothOfLong
#check @BES.Revision.Return.Rules.cover
#print axioms BES.Revision.Return.Rules.cover
#check @BES.Revision.Return.countOwners
#print axioms BES.Revision.Return.countOwners
#check @BES.Revision.Return.balance
#print axioms BES.Revision.Return.balance
#check @BES.Revision.Return.shadowNoLong
#print axioms BES.Revision.Return.shadowNoLong
#check @BES.Revision.Return.largeB
#print axioms BES.Revision.Return.largeB
#check @BES.Revision.Return.sixBudget
#print axioms BES.Revision.Return.sixBudget
#check @BES.Revision.Return.addKinds
#print axioms BES.Revision.Return.addKinds
#check @BES.Revision.Return.areaBound
#print axioms BES.Revision.Return.areaBound
#check @BES.Revision.Return.allContacts
#print axioms BES.Revision.Return.allContacts
#check @BES.Revision.Return.restrictions
#print axioms BES.Revision.Return.restrictions
#check @BES.Revision.Return.otherEnd
#print axioms BES.Revision.Return.otherEnd
#check @BES.Revision.Return.endNotShadow
#print axioms BES.Revision.Return.endNotShadow
#check @BES.Revision.Return.noPairedTransfer
#print axioms BES.Revision.Return.noPairedTransfer
#check @BES.Revision.Return.manyCount
#print axioms BES.Revision.Return.manyCount
#check @BES.Revision.Return.manyContact
#print axioms BES.Revision.Return.manyContact
#check @BES.Revision.Return.fromQuiet
#print axioms BES.Revision.Return.fromQuiet
#check @BES.Revision.Return.slotsSum
#print axioms BES.Revision.Return.slotsSum
#check @BES.Revision.Return.splitFees
#print axioms BES.Revision.Return.splitFees
#check @BES.Revision.Return.contactI
#print axioms BES.Revision.Return.contactI
#check @BES.Revision.Return.fourBudgetI
#print axioms BES.Revision.Return.fourBudgetI
#check @BES.Revision.Return.gapOfLive
#print axioms BES.Revision.Return.gapOfLive
#check @BES.Revision.Return.noTiny
#print axioms BES.Revision.Return.noTiny
#check @BES.Revision.Return.noStarII
#print axioms BES.Revision.Return.noStarII
#check @BES.Revision.Return.contactII
#print axioms BES.Revision.Return.contactII
#check @BES.Revision.Return.fourBudgetII
#print axioms BES.Revision.Return.fourBudgetII
#check @BES.Revision.Return.lemma83II
#print axioms BES.Revision.Return.lemma83II
#check @BES.Revision.Sparse.chooseExtra
#print axioms BES.Revision.Sparse.chooseExtra
#check @BES.Revision.Sparse.crossCredit
#print axioms BES.Revision.Sparse.crossCredit
#check @BES.Revision.Sparse.extraAvailable
#print axioms BES.Revision.Sparse.extraAvailable
#check @BES.Revision.Sparse.extraSeparate
#print axioms BES.Revision.Sparse.extraSeparate
#check @BES.Revision.Sparse.rootCost
#print axioms BES.Revision.Sparse.rootCost
#check @BES.Revision.Sparse.rootSum
#print axioms BES.Revision.Sparse.rootSum
#check @BES.Revision.Sparse.payOnce
#print axioms BES.Revision.Sparse.payOnce
#check @BES.Revision.Sparse.primarySum
#print axioms BES.Revision.Sparse.primarySum
#check @BES.Revision.Sparse.exactTotal
#print axioms BES.Revision.Sparse.exactTotal
#check @BES.Revision.Sparse.exactMass
#print axioms BES.Revision.Sparse.exactMass
#check @BES.Revision.Sparse.noFiveOnEither
#print axioms BES.Revision.Sparse.noFiveOnEither
#check @BES.Revision.Sparse.bothGaps
#print axioms BES.Revision.Sparse.bothGaps
#check @BES.Revision.Sparse.clearBlock
#print axioms BES.Revision.Sparse.clearBlock
#check @BES.Revision.Sparse.fourQuiet
#print axioms BES.Revision.Sparse.fourQuiet
#check @BES.Revision.Sparse.offGap
#print axioms BES.Revision.Sparse.offGap
#check @BES.Revision.Sparse.simpleSplit
#print axioms BES.Revision.Sparse.simpleSplit
#check @BES.Revision.Sparse.satisfies83
#print axioms BES.Revision.Sparse.satisfies83
#check @BES.Revision.Sparse.gainVia83
#print axioms BES.Revision.Sparse.gainVia83
#check @BES.Revision.RowOne.differentTwo
#print axioms BES.Revision.RowOne.differentTwo
#check @BES.Revision.RowOne.separateTwo
#print axioms BES.Revision.RowOne.separateTwo
#check @BES.Revision.RowOne.twoMore
#print axioms BES.Revision.RowOne.twoMore
#check @BES.Revision.RowOne.onlyTwo
#print axioms BES.Revision.RowOne.onlyTwo
#check @BES.Revision.RowOne.filledIff
#print axioms BES.Revision.RowOne.filledIff
#check @BES.Revision.RowOne.childCard
#print axioms BES.Revision.RowOne.childCard
#check @BES.Revision.RowOne.childMem
#print axioms BES.Revision.RowOne.childMem
#check @BES.Revision.RowOne.witnessLarge
#print axioms BES.Revision.RowOne.witnessLarge
#check @BES.Revision.RowOne.twoWays
#print axioms BES.Revision.RowOne.twoWays
#check @BES.Revision.RowOne.fromList
#print axioms BES.Revision.RowOne.fromList
#check @BES.Revision.RowOne.listedIff
#print axioms BES.Revision.RowOne.listedIff
#check @BES.Revision.RowOne.weightedGap
#print axioms BES.Revision.RowOne.weightedGap
#check @BES.Revision.RowOne.extraBound
#print axioms BES.Revision.RowOne.extraBound
#check @BES.Revision.RowOne.independentSum
#print axioms BES.Revision.RowOne.independentSum
#check @BES.Revision.RowOne.lemma71
#print axioms BES.Revision.RowOne.lemma71
#check @BES.Revision.RowOne.pairOfGaps
#print axioms BES.Revision.RowOne.pairOfGaps
#check @BES.Revision.RowOne.gapsOfThree
#print axioms BES.Revision.RowOne.gapsOfThree
#check @BES.Revision.RowOne.loneGap
#print axioms BES.Revision.RowOne.loneGap
#check @BES.Revision.RowOne.ordinary
#print axioms BES.Revision.RowOne.ordinary
#check @BES.Revision.RowOne.useFive
#print axioms BES.Revision.RowOne.useFive
#check @BES.Revision.RowOne.fiveIff
#print axioms BES.Revision.RowOne.fiveIff
#check @BES.Revision.RowOne.atPrimary
#print axioms BES.Revision.RowOne.atPrimary
#check @BES.Revision.RowOne.atThree
#print axioms BES.Revision.RowOne.atThree
#check @BES.Revision.RowOne.dominated
#print axioms BES.Revision.RowOne.dominated
#check @BES.Revision.RowOne.twoFilled
#print axioms BES.Revision.RowOne.twoFilled
#check @BES.Revision.RowOne.oneFilled
#print axioms BES.Revision.RowOne.oneFilled
#check @BES.Revision.RowOne.payPrimary
#print axioms BES.Revision.RowOne.payPrimary
#check @BES.Revision.RowOne.oneComponent
#print axioms BES.Revision.RowOne.oneComponent
#check @BES.Revision.RowOne.receiptsBound
#print axioms BES.Revision.RowOne.receiptsBound
#check @BES.Revision.RowOne.integer71
#print axioms BES.Revision.RowOne.integer71
#check @BES.Revision.SixCase.rootSize
#print axioms BES.Revision.SixCase.rootSize
#check @BES.Revision.SixCase.regionEq
#print axioms BES.Revision.SixCase.regionEq
#check @BES.Revision.SixCase.fortyPairs
#print axioms BES.Revision.SixCase.fortyPairs
#check @BES.Revision.SixCase.atLeast28
#print axioms BES.Revision.SixCase.atLeast28
#check @BES.Revision.SixCase.enoughPairs
#print axioms BES.Revision.SixCase.enoughPairs
#check @BES.Revision.SixCase.layerTable
#print axioms BES.Revision.SixCase.layerTable
#check @BES.Revision.SixCase.tenPairs
#print axioms BES.Revision.SixCase.tenPairs
#check @BES.Revision.SixCase.localLoss
#print axioms BES.Revision.SixCase.localLoss
#check @BES.Revision.SixCase.wtSum
#print axioms BES.Revision.SixCase.wtSum
#check @BES.Revision.SixCase.paySix
#print axioms BES.Revision.SixCase.paySix
#check @BES.Revision.SixCase.initial
#print axioms BES.Revision.SixCase.initial
#check @BES.Revision.SixCase.via63
#print axioms BES.Revision.SixCase.via63
#check @BES.Revision.SixCase.finite62
#print axioms BES.Revision.SixCase.finite62
#check @BES.Revision.SixCase.allCases
#print axioms BES.Revision.SixCase.allCases
#check @BES.Revision.Sparse.sparse101
#print axioms BES.Revision.Sparse.sparse101
#check @BES.Revision.Sparse.lemma101
#print axioms BES.Revision.Sparse.lemma101
#check @BES.Revision.Sparse.gainOf
#print axioms BES.Revision.Sparse.gainOf
#check @BES.Revision.Sparse.byBlocks
#print axioms BES.Revision.Sparse.byBlocks
#check @BES.Revision.Sparse.lemma111
#print axioms BES.Revision.Sparse.lemma111
#check @BES.Revision.Sparse.light
#print axioms BES.Revision.Sparse.light
#check @BES.Revision.Subsums.singleSize
#print axioms BES.Revision.Subsums.singleSize
#check @BES.Revision.Subsums.completeOnes
#print axioms BES.Revision.Subsums.completeOnes
#check @BES.Revision.Subsums.appendOne
#print axioms BES.Revision.Subsums.appendOne
#check @BES.Revision.Subsums.enlarge
#print axioms BES.Revision.Subsums.enlarge
#check @BES.Revision.Subsums.total
#print axioms BES.Revision.Subsums.total
#check @BES.Revision.Subsums.five
#print axioms BES.Revision.Subsums.five
#check @BES.Revision.Subsums.eleven
#print axioms BES.Revision.Subsums.eleven
#check @BES.Revision.Subsums.localBound
#print axioms BES.Revision.Subsums.localBound
#check @BES.Revision.Subsums.local94
#print axioms BES.Revision.Subsums.local94
#check @BES.Revision.Subsums.input94
#print axioms BES.Revision.Subsums.input94
#check @BES.Revision.Subsums.values
#print axioms BES.Revision.Subsums.values
#check @BES.Revision.Subsums.params94
#print axioms BES.Revision.Subsums.params94
#check @BES.Revision.Subsums.finite94
#print axioms BES.Revision.Subsums.finite94
#check @BES.Revision.Return.casesI
#print axioms BES.Revision.Return.casesI
#check @BES.Revision.Return.casesII
#print axioms BES.Revision.Return.casesII
#check @BES.Revision.Return.fewBound
#print axioms BES.Revision.Return.fewBound
#check @BES.Revision.Return.sixBudgetI
#print axioms BES.Revision.Return.sixBudgetI
#check @BES.Revision.RowOne.extendSix
#print axioms BES.Revision.RowOne.extendSix
#check @BES.Revision.RowOne.packingSlack
#print axioms BES.Revision.RowOne.packingSlack
#check @BES.Revision.RowOne.restoredWithSlack
#print axioms BES.Revision.RowOne.restoredWithSlack
#check @BES.Revision.Sampling.Components.inside
#print axioms BES.Revision.Sampling.Components.inside
#check @BES.Revision.Sampling.Components.merge
#print axioms BES.Revision.Sampling.Components.merge
#check @BES.Revision.Sampling.Parameters.gain
#print axioms BES.Revision.Sampling.Parameters.gain
#check @BES.Revision.Sampling.allSizes
#print axioms BES.Revision.Sampling.allSizes
#check @BES.Revision.Sampling.analyze
#print axioms BES.Revision.Sampling.analyze
#check @BES.Revision.Sampling.arbitrarySeed
#print axioms BES.Revision.Sampling.arbitrarySeed
#check @BES.Revision.Sampling.bankSize
#print axioms BES.Revision.Sampling.bankSize
#check @BES.Revision.Sampling.budgetNonneg
#print axioms BES.Revision.Sampling.budgetNonneg
#check @BES.Revision.Sampling.bySize
#print axioms BES.Revision.Sampling.bySize
#check @BES.Revision.Sampling.componentFormula
#print axioms BES.Revision.Sampling.componentFormula
#check @BES.Revision.Sampling.connectedCount
#print axioms BES.Revision.Sampling.connectedCount
#check @BES.Revision.Sampling.connectedOfMany
#print axioms BES.Revision.Sampling.connectedOfMany
#check @BES.Revision.Sampling.costOn
#print axioms BES.Revision.Sampling.costOn
#check @BES.Revision.Sampling.dense
#print axioms BES.Revision.Sampling.dense
#check @BES.Revision.Sampling.eachShares
#print axioms BES.Revision.Sampling.eachShares
#check @BES.Revision.Sampling.exactTransversals
#print axioms BES.Revision.Sampling.exactTransversals
#check @BES.Revision.Sampling.inside
#print axioms BES.Revision.Sampling.inside
#check @BES.Revision.Sampling.lift32
#print axioms BES.Revision.Sampling.lift32
#check @BES.Revision.Sampling.liftWith
#print axioms BES.Revision.Sampling.liftWith
#check @BES.Revision.Sampling.markedSub
#print axioms BES.Revision.Sampling.markedSub
#check @BES.Revision.Sampling.packing
#print axioms BES.Revision.Sampling.packing
#check @BES.Revision.Sampling.profitableOutcome
#print axioms BES.Revision.Sampling.profitableOutcome
#check @BES.Revision.Sampling.project
#print axioms BES.Revision.Sampling.project
#check @BES.Revision.Sampling.selectParameters
#print axioms BES.Revision.Sampling.selectParameters
#check @BES.Revision.Sampling.sharpCopies
#print axioms BES.Revision.Sampling.sharpCopies
#check @BES.Revision.Sampling.sharpProfitable
#print axioms BES.Revision.Sampling.sharpProfitable
#check @BES.Revision.Sampling.supportCount
#print axioms BES.Revision.Sampling.supportCount
#check @BES.Revision.Sampling.valid
#print axioms BES.Revision.Sampling.valid
#check @BES.Revision.revisedLower
#print axioms BES.Revision.revisedLower

#check @BES.Revision.Restore.overlapBound
#print axioms BES.Revision.Restore.overlapBound
#check @BES.Templates.criterion
#print axioms BES.Templates.criterion
#check @BES.Templates.allParameters
#print axioms BES.Templates.allParameters
#check @BES.Templates.allDensities
#print axioms BES.Templates.allDensities
#check @BES.Templates.allFacts
#print axioms BES.Templates.allFacts
#check @BES.Templates.proportional
#print axioms BES.Templates.proportional
#check @BES.Templates.exactRatio
#print axioms BES.Templates.exactRatio
#check @BES.Templates.ratioIff
#print axioms BES.Templates.ratioIff
#check @BES.Templates.coprimeScale
#print axioms BES.Templates.coprimeScale
#check @BES.Templates.blocked
#print axioms BES.Templates.blocked
#check @BES.Templates.shadowStep
#print axioms BES.Templates.shadowStep
#check @BES.Templates.missing
#print axioms BES.Templates.missing
#check @BES.Templates.noRepeatedPair
#print axioms BES.Templates.noRepeatedPair
#check @BES.Templates.closedShadow
#print axioms BES.Templates.closedShadow
#check @BES.Templates.strictForest
#print axioms BES.Templates.strictForest
#check @BES.Templates.chooseLinks
#print axioms BES.Templates.chooseLinks
#check @BES.Templates.chargeStrict
#print axioms BES.Templates.chargeStrict
#check @BES.Templates.strictCore
#print axioms BES.Templates.strictCore
#check @BES.Templates.diamondCounts
#print axioms BES.Templates.diamondCounts
#check @BES.Templates.diamondSeed
#print axioms BES.Templates.diamondSeed
#check @BES.Templates.threeSeed
#print axioms BES.Templates.threeSeed
#check @BES.Templates.strictOdd
#print axioms BES.Templates.strictOdd
#check @BES.Templates.strict51
#print axioms BES.Templates.strict51
#check @BES.Templates.atMostOne
#print axioms BES.Templates.atMostOne
#check @BES.Templates.fewMarks
#print axioms BES.Templates.fewMarks
#check @BES.Templates.allLinks
#print axioms BES.Templates.allLinks
#check @BES.Templates.onNaturals
#print axioms BES.Templates.onNaturals
#check @BES.Templates.positive
#print axioms BES.Templates.positive
#check @BES.Templates.upper
#print axioms BES.Templates.upper
#check @BES.Templates.supremum
#print axioms BES.Templates.supremum
#check @BES.Templates.add
#print axioms BES.Templates.add
#check @BES.Templates.scale
#print axioms BES.Templates.scale
#check @BES.Templates.restoredHalf
#print axioms BES.Templates.restoredHalf
#check @BES.Templates.strictGain
#print axioms BES.Templates.strictGain
#check @BES.Templates.strictRestore
#print axioms BES.Templates.strictRestore
#check @BES.Templates.emptyLoss
#print axioms BES.Templates.emptyLoss
#check @BES.Templates.strict18
#print axioms BES.Templates.strict18
#check @BES.Templates.halfWeights
#print axioms BES.Templates.halfWeights
#check @BES.Templates.strict62
#print axioms BES.Templates.strict62
#check @BES.Templates.oddValue
#print axioms BES.Templates.oddValue
#check @BES.Templates.oddStrict
#print axioms BES.Templates.oddStrict
#check @BES.Templates.saturate
#print axioms BES.Templates.saturate
#check @BES.Templates.smallSizes
#print axioms BES.Templates.smallSizes
#check @BES.Templates.sizeTwo
#print axioms BES.Templates.sizeTwo
#check @BES.Templates.sizeThree
#print axioms BES.Templates.sizeThree
#check @BES.Templates.sizeFour
#print axioms BES.Templates.sizeFour
#check @BES.Templates.sizeSix
#print axioms BES.Templates.sizeSix
#check @BES.Construct.exactPayment
#print axioms BES.Construct.exactPayment
#check @BES.Templates.firstTemplate
#print axioms BES.Templates.firstTemplate
#check @BES.Templates.onlyTwelve
#print axioms BES.Templates.onlyTwelve
#check @BES.Templates.sizeCriterion
#print axioms BES.Templates.sizeCriterion
#check @BES.Templates.attained
#print axioms BES.Templates.attained
#check @BES.Templates.across
#print axioms BES.Templates.across
#check @BES.Templates.combine
#print axioms BES.Templates.combine
#check @BES.Templates.rounding
#print axioms BES.Templates.rounding
#check @BES.Templates.gap
#print axioms BES.Templates.gap
#check @BES.Templates.unboundedSize
#print axioms BES.Templates.unboundedSize
