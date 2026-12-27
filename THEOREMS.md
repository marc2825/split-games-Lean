# Correspondence with the two manuscripts

This guide covers all 36 numbered theorems, propositions, lemmas and corollaries in the two manuscripts. It splits some results into several rows. In the first table, unqualified game theorem names use the prefix `Audit.Game.` and digit theorem names use `Audit.Digit.`. “Complete” refers only to the specified mathematical statement.

## Who splits the heap? A three-value theorem and an inverse digit theorem

| Paper | Status | Formal content |
|---|---|---|
| Definitions 2.1–2.2, opponent protocol | Complete for this protocol | `Audit.SumOf`, `Game` in namespace `Audit`, `Hit`, `Miss`, `IsE`, `value`, `canonical`, `unique` |
| Definition 2.2(ii), mover protocol | Complete | `Force`, `IsF`, `mover`, `moverLaw`, `moverUnique`, `firstActive`, `prefixMex` in Mover.lean |
| Digit definitions | Complete for the definitions used | `Audit.Digit.D`, `Audit.Digit.rep`, `runEq`, `runGe`, `extremes`, `repId`, `repStep` in Digits.lean. `Audit.Digit.repDiv` gives S_h = (b^h−1)/(b−1) |
| Lemma 5.1, identity (5.1) | Complete | `Audit.Digit.sumsetDigits`, `Audit.Digit.sumsetDigitsSet` in DigitSumsets.lean, via `Audit.Digit.trailing` and `Audit.Digit.sumsetFill` |
| Lemma 5.1, identity (5.2) | Complete | `Audit.Digit.diffDigits`, `Audit.Digit.diffDigitsSet` in DigitSumsets.lean |
| Lemma 5.1, special cases h = 0 and b = 2 in the proof | Complete | Covered by the general statements. Recorded as `Audit.Digit.heightZero`, `Audit.Digit.baseTwo`, `Audit.Digit.sumsetBaseTwo` |
| Proposition 2.3, mixed sums | Complete | `Audit.SumGame.mixedXor` via `Can`, `Wins`, `reduceXor` and `chooseHeap` |
| Theorem 3.1 | Complete | `threeValueTheorem`, `support`, `greedyUnique`, `threeValues`, `initial`, `tail`, `memT`, `diameter`, `physical`, `exceptionFormula`, `largeA`, `unitA` |
| Corollary 3.2 | Complete | `Audit.Greedy.physicalStones` via `stoneSupport`, `stoneException`, `nextCut` and `physical` |
| Lemma 4.1 | Complete | `Audit.Digit.forcedGap`, `zeroIff` in ZeroBlocks.lean |
| Theorem 4.2(a) | Complete | `inverseLargeIff` (existence), `inverseLarge` (specified base, including maximality) in Supply.lean |
| Theorem 4.2(b) | Complete | `inverseTwoIff`, `inverseTwo`, `moverValuation` in InverseBinary.lean |
| Lemma 5.2(i) | Complete | `splitIffClash` via `partsExist`, `partsBounds`, `realize`, `reduceRun` |
| Lemma 5.2(ii) | Complete | `safeLargeBase` via `safeArity`, `safeFull`, `safeThin`, `bitsIff` |
| Lemma 5.2(iii) | Complete | `safeEven`, `safeOdd`, `clashZero` |
| Lemma 5.3 | Complete | `active`, `binaryActive` via `consecutive`, `binaryOdd`, `rulesNecessary` |
| Theorem 6.1 | Complete | `sharpPrefix` via `fourNecessary` and `fourSufficient` |
| Proposition 6.2 | Complete | `prefixSharp` instantiates `sharpFamily` with `sharpGame` for every b ≥ 3 |
| Corollary 7.1 | Complete | `ternaryIff`, `countCosts`, `firstChange` |
| Proposition 7.3(i) | Complete | `fixedIff`, `widthFormula`, `singlePhysical` |
| Proposition 7.3(ii) | Complete | `plainIff`, `pairIff`, `evenPlain`, `evenStones` |
| Proposition 7.4 | Complete | `Audit.Game.unbounded` via `Audit.Palette.gaps` |
| Proposition 8.1 | Complete | `endpointTest` via `endsNecessary`, `endsLarge` and `endsBound` |
| Proposition 8.2 | Complete | `shortTest`, `physicalSharp` for every b ≥ 2 |
| Section 4, deletion game (unnumbered) | Complete | `Audit.KeepOne.losing` via `Move`, `Wins` and `smaller` |

A rule is an arity and cost predicate. The fields `valid`, `least`, `first`, `play` and `attains` supply exactly the bounds and witnessing minima s, d, D and A ≥ s. Every finite nonempty rule set of the paper has these minima. The formal result works even for infinite predicates with these witnesses. Constructing a record automatically from a Finset is outside this interface. SumOf permits zeros and repetitions. Miss means that some split avoids the proposed value. The least such value is the mex of the values guaranteed by the mover. Both existence and uniqueness are proved. In the unit case “no divisible cost at most x” includes the empty set of divisible costs. The empty candidate set is handled by the existential definition of exceptional.

For Lemma 5.1, `D b h` is the set D_h of integers in [0, b^h−1] whose h lowest base-b digits are nonzero, expressed by b^i ≤ x mod b^(i+1) for every i < h, so D_0 = {0}. `rep b h` is S_h = 1 + b + ⋯ + b^(h−1). The k-fold sumset kD_h is `SumOf (D b h) k`, a sum of exactly k elements with repetition allowed. The hypotheses are exactly b ≥ 2, k ≥ 2, h ≥ 0. In (5.1) the endpoint k(b^h−1) uses natural subtraction, which is exact since b^h ≥ 1. Identity (5.2) is stated over ℤ. The set D_h − kD_h consists of the integer differences d − y with d ∈ D_h and y ∈ kD_h, and both endpoints are integer expressions. The proof is by induction on h. Appending a nonzero units digit and selecting the summands by quotient and remainder also treats b = 2 and h = 0.

### Reading the statements in Sections 3–6

* In Corollary 3.2 the equation `c + m = k*m` expresses exactly the no-discard cost for k ≥ 2. The threshold is translated by `g.A + m = a`. The minimum arity and a ≥ dm follow in `stoneLeast`. In `Next`, `none` represents the absence of a second arity. Then `Before` imposes no upper cutoff.
* In Sections 4–6 the prefix for unqualified theorem names is `Audit.Digit.`. The base, costs, indices, heap sizes and heights are natural numbers. `g.mover` is the previously constructed mex function. `Bounded` means that both coordinates of the rule predicate have a common finite upper bound, which characterizes finiteness here. `boundedList` obtains the bound from any finite list covering the predicate. The game already supplies a minimum-cost rule. `gapExists` and `maxExists` supply the remaining extrema.
* `Gap` means that q is the **first** missing terminal total from s onward. `MaxPeriod` instead specifies one plus the **largest** terminal total. They may differ. `ZeroTest` writes the upper endpoint condition as an addition followed by a strict inequality. This prevents a spurious case caused by natural subtraction.
* `Parts` accumulates both the sum of the actual heaps and the sum of their block indices. `SameSplit` checks the parent's index against that same list. `Clash` says that the residue of y+p modulo b^(h+1) belongs to D_h for some y in kD_h. This is precisely the difference-set congruence. `clashWindow` uses the integer difference formula. For k>b and b≥3 the proof `largeClash` gives the explicit height h=p+tb with t=⌊(k−1)/b⌋.
* The two directions of the inverse theorem use different arguments. `lastCover` forces the highest arity from a bounded carry and a sufficiently long digit word. `forceLower` constructs a split of each lower positive color by shifting one child. `digitSufficient` then proves both mex clauses. In period two, `twoBase` uses only bounds on rules with a carry. `moverValuation` expresses the exact valuation by factoring x+1 as 2^(F x) times an odd integer.
* `sharpPrefix` proves both equivalences. `Agrees g b q n` quantifies over x < n. `prefixSharp` verifies agreement for x < bq−1 and gives the two distinct values 1 and 2 at bq−1, including the case b=3.

### Strategies and the applications

In the deletion game, a position is a finite list of heap sizes at least m, where m ≥ 1. The move relation requires the entire successor list to be a split of one heap of the current position. All allowed lengths are at least two, so the largest heap strictly decreases. `Audit.KeepOne.losing` tests every current heap against the same set `Audit.Greedy.W K m`.

In Proposition 2.3, each heap has its own rule predicate, threshold and protocol. `Can` expresses the order of choices during a turn. `Wins` recurses on the total size of a list of heaps. The proof first establishes how to reduce a nonzero XOR by changing one component. The equivalence with winning then follows by induction on total size.

For Corollary 7.1, `Added` takes an arbitrary predicate of extra costs. `Counts` is a bijective enumeration. With one forbidden cost of either specified form, `firstChange` gives equality at every smaller slack and a strict increase at slack 21·3^h−1, or 21·3^h stones. In Proposition 7.3, `Fixed` supplies the maximum cost and `Plain` encodes the no-discard cost. `unbounded` applies to any rule whose cost is divisible by its arity minus one, including all binary rules and no-discard rules.

The two extrema in Proposition 8.1 are expressed by existence of witnessing rules in `Ends`. Proposition 8.2 uses the inclusive endpoint L from the paper. Consequently `shortTest` takes agreement for x < L+1. `SharpAt` requires agreement for x < L and a mismatch at L for a physical rule family with the required maximum arity and period parameter.

## Greedy K-sum-free sets. A classification of the two-square model

The lattice and arithmetic results use `Squares.`. The general periodic criterion uses `Audit.Greedy.`.

| Paper | Status | Formal content |
|---|---|---|
| Definition of V and admissibility | Complete | `squareResidues`, `V`, `Grid`, `Grid.Accept` and `Member` |
| Theorem 1.1(a) | Complete as a mathematical criterion | `classificationThree` via `forced`, `Grid.threeBound` and `Grid.exactCriterion` |
| Theorem 1.1(b) | Complete | `classificationNoThree`, `classification` and `classificationUnique` in PartB.lean via `Grid.necessary`, `Model.greedy` and `Grid.forcedSpacing` |
| Lemma 2.1 | Complete | `Grid.coords`, `Grid.uniqueRow`, `Grid.rowIff`, `Grid.separated`, `Grid.distinct`, `Grid.residueCount` and `Grid.runCount` |
| Lemma 2.2 | Complete | `Grid.leastPeriod` via `Grid.markerOrigin`, `Grid.liftShift` and `Grid.rigid` |
| Lemma 2.3 | Complete | `Squares.twoSquareCriterion` via `Audit.Greedy.periodicCriterion`, `liftPeriod`, `reducePeriod` and `unique` |
| Section 2, two tests after Lemma 2.3 (unnumbered) | Complete | `Audit.Greedy.finiteWindow` and `Audit.Greedy.sandwich` |
| Proposition 2.4 | Complete | `residueIff`, `boxTest`, `boxLimits` with arbitrary eligible ρ |
| Lemma 2.5 | Complete | `Grid.tagIff` via `Grid.fromSum`, `Grid.carryRange`, `Grid.fill` |
| Section 2, combined test | Complete | `Grid.exactCriterion` via `twoSquareCriterion` and `Grid.withinIff` |
| Proposition 3.1 | Complete | `advance`, `Grid.firstRow`, `Grid.recovery`, `forced`, `uniqueGrid` |
| Proposition 3.2 | Complete | `Grid.neighbors`, `Grid.threeBound`, `Grid.noThree`, `classificationThree` |
| Lemma 3.3 | Complete | `Seam.copiesIff`, `Seam.decompose`, `Seam.reachIff`, `Seam.step`, `Seam.main`, `Seam.ends`, `Seam.middle` and `Seam.holes` |
| Lemma 3.4 | Complete | `Grid.upper` via `largeBox`, `Grid.collisionFree` and `Seam.main` |
| Proposition 3.5 | Complete | `Grid.second`, `Grid.necessaryGaps`, `edgeMiss`, `edgeFill` and `checksIff` |
| Proposition 4.1 | Complete | `Grid.required` via `rowSums`, `sliceLimits`, `smallSlice` and `critical` |
| Proposition 4.2 | Complete | `Model.excludeM` via `missingSlice` and `spacingGap` |
| Proposition 5.1 | Complete | `Model.uniformCoverage` includes both ordinary first-period coverage and the stronger conclusion for row zero. See `Model.covered` and `Model.tag`. |
| Proposition 6.1 | Complete | `collisionCriterion` via `geometricBox`, `determinant`, `winding`, `excludeLast`, `zeroBox`, `boxCriterion` |
| Corollary 7.1 | Complete | `stableMembership` via `stableChecks`, `sharpRay` and `sharpCutoff` |
| Proposition 8.1, first sentence | Complete for this sentence | `thirdBranchCollision` (pointwise) and `thirdBranchLengths` (set {3, 9, t−1}) in ThirdBranch.lean, via `thirdBranchTest`, `thirdBranchValues` and `collisionCriterion` |
| Proposition 8.1, membership and rays | Complete | `thirdIff`, `Third.ten`, `thirdRay` via `gapMono` and `thirdBranchTest` |
| Corollary 8.3 | Complete | `extremal` via `thirdBound`, `Ordered.rankBound`, `starSize`, `starStructure`, `starGaps` and `firstMaxima` |
| Proposition 9.1 | Complete | `fiveClassification` via `fiveTests` and the explicit predicate `FiveTable` |
| Proposition 9.2 | Complete | `Small.through16` via `Small.enumerate`, `Small.sound`, `Small.exclusive`, `Small.thirdExplicit` and `Small.histogram` |
| Proposition 9.3 | Complete | `Strips.criterion`, `Strips.widthSpec`, `Strips.least`, `Strips.allThresholds` and `Strips.eventually` |

### Thresholds and admissible grids

The greedy recursion is realized by `Audit.Greedy.W`. The hypothesis that allowed lengths are at least two ensures that all terms in a positive sum are smaller than the total. The proof of Lemma 2.3 works for arbitrary residue patterns and any positive threshold and period. The specialization `Squares.V` uses both signed lattice representatives, takes the remainder after forming the entire expression, and then imposes the threshold. Condition (A) uses sums of canonical residues. Condition (B) uses actual sums. These tests characterize the greedy set without assuming that either test passes. `residueIff` identifies the modular test with the signed formulation for general parameters. `branchBridge` connects it to `Squares.Collision` when the three coefficients have the prescribed values.

The displacement x in `Grid.Hit` is measured from the threshold a. `Grid.Counted` supplies a bijection with an initial integer interval by a graph that is total in both directions and has unique coordinates. The two values of the Boolean in `Grid.runCount` count left endpoints of runs with linear and cyclic boundary conventions. For Lemma 2.2 the proof uses the first and last origins following a long gap. Both must remain such origins under an eventual period, even for L = 1.

In Lemma 2.5 all tag coordinates are signed integers. The letter w is the translation count, written h in the paper. `Grid.fill` constructs summands for each permitted aggregate with total row index at most L. `Grid.Within` specializes the general search bounds to ρ = 1, valid for every admissible grid. `Grid.Covered` requires tags for precisely the missing first-period positions. These requirements are independent of the classification into branches.

`nextPoint` is the least missing sum above a supplied last element. `nextBound` bounds the search whenever that element bounds the input set. `searchBounds` supplies all three bounds before admissibility is checked. `Candidate` specifies all three coefficients from successive searches. The existential grid in `classificationThree` packages admissibility proofs for those fixed numbers. The use of an upper bound t allows t = max K. This is a proof of the finite criterion. The definitions use predicates and classical least witnesses, so the project does not supply a Lean executable that enumerates all thresholds.

Collision states that the difference between a sum of n point representatives and a target representative equals an arbitrary integer multiple of the period. Inputs recursively chooses all three coordinates independently for every point. This is the residue formulation, so there is no restriction on the sign of the representative. The period used in Collision is (a−1)M+H. The expanded polynomial P is used in determinant estimates. W is the integer ceiling of (k−3)/(m+d), Z its prescribed parity bit, and B the integer coefficient in the paper. Test has the direction “collision”. Checks negates Test. Branch covers exactly (6,0), (6,1) and (7,−1). Theorem collisionCriterion quantifies over a ≥ 2, t ≥ 7 and 2 ≤ n ≤ t without requiring a set K or assuming coverage. The auxiliary density estimate in the paper is not a conclusion of this theorem.

### Reading Theorem 1.1(b)

* `Family K t` requires all selected lengths to be at least two, excludes 3 and supplies t as an attained upper bound. An attained upper bound represents a finite nonempty subset of the naturals with that maximum. `Member K a` quantifies over all admissible triples with threshold a and requires equality with the recursively defined greedy set on all natural numbers.
* `Layout K t m d` combines these standing hypotheses with condition 1. Its `Choice` field encodes all three rows of the branch table. `chooseBranch` and `uniqueBranch` give existence and uniqueness for any K. The weaker predicate `Branch` only lists the numerical pairs.
* `Checks K m d a` is exactly the conjunction of conditions 2 and 3. `checksIff` changes the gap inequality to a bound on the next length and splits off the condition `Clear`. `coefficientFormulas` proves the ceiling inequalities, the uniqueness of the parity bit and exact divisibility of the numerator defining B. These identities use signed arithmetic.
* `classificationNoThree` quantifies over the pair (m,d). `classification` takes the pair selected by the table. Both give an equivalence. `classificationUnique` constructs an admissible grid with the stated coefficients and proves uniqueness among **all** admissible grids realizing the greedy set at a. `thresholdInterval` proves the interval consequence following the theorem.

### Dependency of the spacing argument

A grid known to realize the greedy set first yields the two isolated points and the adjacent length condition. The first-row sum bounds force the required lengths. At this point the proof has conditions 1 and 2. It constructs a separate candidate with the proposed spacing. For this candidate, `Model.excludeM` excludes the proposed row origin from the row-zero sumsets, and `Model.uniformCoverage` supplies the sums immediately before it. `Model.nextOrigin` therefore computes the next missing sum. The two grids have the same initial row, which forces their spacings to agree in `Grid.forcedSpacing`. Only then does `Grid.necessary` use the closed collision criterion for that spacing. This separates the arithmetic hypotheses used for coverage from the greedy equality being proved.

### The four holes in Proposition 5.1

`Band` describes a tag interval in coordinates Y after translation by q(g−a). `Model.tag` converts a witness into the original signed tag. The proof uses integer intervals and induction over consecutive lengths, without a finite upper bound on a or t fixed by the implementation.

| Part | Main declarations |
|---|---|
| Zero band, row zero | `Seam.flank`, `edgeFill`, `rowStart`, `Plan.startTail` |
| Zero band, positive rows | `Plan.shortBridges`, `Plan.longBridge`, `Plan.lastBridge`, `Plan.baseBand` |
| Intermediate positive bands | `Plan.oneStep`, `Plan.translate`, `Plan.active`, `Plan.insert`, `Plan.positive` |
| Terminal band and the four holes | `Plan.terminal`, `Plan.fourth`, `Plan.secondHole`, `Plan.thirdHole`, `Model.covered` |

The last row has only the first hole. `Plan.lastBridge` supplies the single point that the ordinary sweep can miss there. `Model.uniformCoverage` proves the stronger row-zero statement by restricting the actual summands below the next row.

### Interpretation of the final sections

* In `stableMembership` the lower bound on a is expressed by 2 ≤ a and t ≤ 4a. `sharpRay` identifies the exact threshold set in the family indexed by j ≥ 12. `sharpCutoff` produces a maximum t beyond every proposed bound and proves different membership values at ⌈t/4⌉−1 and ⌈t/4⌉.
* `thirdBranchLengths` gives the collision set for t ≥ 9. `thirdIff` characterizes actual membership on the third branch. `Third` expresses (8.1), including the excluded lengths. `Third.ten` forces t ≥ 10 and `thirdRay` gives the least threshold when the set is nonempty.
* `Sized K n` specifies cardinality by an increasing enumeration of n terms with image K. The zero-based index j in `peak a j` corresponds to T_{6+j}. `firstPeak` and `peakStep` prove positivity and the integer upper bounds in this recurrence. `extremal` supplies both the universal upper bound and the attaining family `Star a j` of size 6+j.
* `fiveClassification` works for all t ≥ 11. The proof first excludes the entire range t ≥ 34 by a sign argument. It reduces the remaining cases symbolically in a. The threshold parameter has no upper bound.
* `Small.Flags` supplies one Boolean per length from 5 through 16, with 2 and 4 fixed. `Small.enumerate` and `Small.included` identify the resulting cube exactly with the prescribed inputs. `Small.sound` proves the decision tree correct for actual membership, using stabilization for every threshold above four. The outcome classes are disjoint by `Small.exclusive`. `Small.thirdExplicit` proves equality with the family parametrized by J and E in the paper.
* `Small.cube` sums over twelve binary choices. `Small.count` sums the indicator of one outcome. `Subcubes.lean` evaluates the sixteen disjoint groups of 256 choices with `decide +kernel`. `Small.histogram` recombines them and `Small.through16` gives the full partition. This is a finite proof of a finite claim. The general classification is proved independently of this enumeration.

### Two intervals

In Proposition 9.3, `Strips.Family K u t` includes length 2, witnesses u and t in K and bounds every other length between u and t, with 5 ≤ u ≤ t. The case u = t is allowed. `Strips.Copies a t` consists of nonnegative translates of [a,2a−1] ∪ [4a−1,5a−2]. The identity in `widthSpec` converts the period t(5a−2)+1−a to (5t−1)a−(2t−1). `Links` tests consecutive pairs of longer lengths only. The criterion requires both the links and u = 5 or u = 6. `least` gives periodicity from a onward and a lower bound on every positive period valid beyond any cutoff. The universal and eventual criteria quantify over thresholds a for a fixed K.

### Scope

The correspondence covers the numbered results in the two manuscripts. General explanatory claims, references, historical comparisons, open questions and examples are outside that inventory. In particular the project does not certify the unnumbered asymptotic estimate following Corollary 8.3, the density discussion, or a comparison with external experimental archives. Lean checks the formal statements. Their fidelity to the manuscripts is a separate mathematical review task.
