# Correspondence with the paper

The references below use the numbering in the 83-page submission version *Whittaker coefficients of cuspidal representations of G₂*, as finalized on 28 December 2026 (Acknowledgments on p. 82). Section, equation and lemma numbers are the printed numbers; backticked labels are the corresponding LaTeX source labels. Unnumbered calculations are located by subsection and description. If pagination differs in an arXiv build, the section and statement numbers and source labels take precedence over the page locators.

This is a map of the checked **algebraic inputs** to the proofs, not a claim that every displayed identity, lemma or proposition at the cited locations is formalized. In particular, the analytic assertions in those statements remain outside the scope of these Lean checks.

Each declaration below is given by its fully qualified Lean name and links to its source line. The [complete theorem index](verification/THEOREM_INDEX.tsv) lists all 717 named theorem/lemma declarations, their files, source lines and recorded transitive axiom dependencies. All are included in [Check.lean](Check.lean). The entries are representative, and each module is accessible via its file link.

To inspect a statement, use `#check` with its fully qualified name; to inspect the transitive axiom dependencies, use `#print axioms`. For the complete build and checking instructions, see the [README](README.md#reproduce-the-checks).

## Map of algebraic inputs

### 1. Split octonions and Albert root coordinates

**Paper:** §9.1.1 (Albert coordinates, pp. 46–47), §9.1.2 (action and quotient differential, pp. 47–48), Appendix A.1 (root derivations, the $Y_i$ table and bracket table, p. 71); Eq. (9.1) (`eq:albert-d`) and the algebraic part of Eq. (A.1) (`eq:pin1`).

**Checked algebraic input:** Split octonion multiplication, trace, norm, derivations and the concrete root-coordinate dictionary.

**Lean declarations**
- [`G2/Oct.lean`](G2/Oct.lean): [`G2.Oct.conjProduct`](G2/Oct.lean#L63), [`G2.Oct.normProduct`](G2/Oct.lean#L68), [`G2.Oct.normMultiplicative`](G2/Oct.lean#L73), [`G2.Oct.polarization`](G2/Oct.lean#L79), [`G2.Oct.T₂T₃`](G2/Oct.lean#L85), [`G2.Oct.pairing`](G2/Oct.lean#L104), [`G2.Oct.products`](G2/Oct.lean#L114), [`G2.Oct.restrictedChart`](G2/Oct.lean#L225), [`G2.Oct.restrictedFiber`](G2/Oct.lean#L251).
- [`G2/Deriv.lean`](G2/Deriv.lean): [`G2.Oct.allRootsDerivations`](G2/Deriv.lean#L90), [`G2.Oct.allBrackets`](G2/Deriv.lean#L96).
- [`G2/Dictionary.lean`](G2/Dictionary.lean): [`G2.Pin.dictionary`](G2/Dictionary.lean#L35), [`G2.Pin.fullDeck`](G2/Dictionary.lean#L53), [`G2.Pin.allOperators`](G2/Dictionary.lean#L70), [`G2.Pin.rootPairing`](G2/Dictionary.lean#L72).
- [`G2/Albert.lean`](G2/Albert.lean): [`G2.Albert.centralComparison`](G2/Albert.lean#L201).
- [`G2/AlbertOrth.lean`](G2/AlbertOrth.lean): [`G2.Hyper.pairedUnits`](G2/AlbertOrth.lean#L38), [`G2.Hyper.oppositeCoroot`](G2/AlbertOrth.lean#L46), [`G2.Hyper.generators`](G2/AlbertOrth.lean#L59), [`G2.Hyper.bracketDerivation`](G2/AlbertOrth.lean#L81).

### 2. Root system, integral root strings and Chevalley pinning

**Paper:** Appendix A.2 (root-system description, pp. 72–73) and A.3 (simple-root and pinned-coordinate tables, pp. 73–74), especially the divided-power expansion in Eq. (A.5) (`eq:pin5`).

**Checked algebraic input:** Root-system enumeration, integral root strings, signs, brackets, Jacobi and the fixed pinning.

**Lean declarations**
- [`G2/Roots.lean`](G2/Roots.lean): [`G2.Roots.gradingCounts`](G2/Roots.lean#L61), [`G2.Roots.simpleSystem`](G2/Roots.lean#L84).
- [`G2/RootClosure.lean`](G2/RootClosure.lean): [`G2.Pin.normTwo`](G2/RootClosure.lean#L131), [`G2.Pin.closedStrings`](G2/RootClosure.lean#L171).
- [`G2/Cocycle.lean`](G2/Cocycle.lean): [`G2.Pin.cocycle`](G2/Cocycle.lean#L52), [`G2.Pin.rootJacobi`](G2/Cocycle.lean#L144), [`G2.Pin.cartanJacobi`](G2/Cocycle.lean#L156).
- [`G2/PinLaws.lean`](G2/PinLaws.lean): [`G2.Pin.edges`](G2/PinLaws.lean#L52), [`G2.Pin.jacobiOnRoots`](G2/PinLaws.lean#L77), [`G2.Pin.unitString`](G2/PinLaws.lean#L102).
- [`G2/Pinning.lean`](G2/Pinning.lean): [`G2.Pin.lattice`](G2/Pinning.lean#L18), [`G2.Pin.serre`](G2/Pinning.lean#L41).
- [`G2/RootDivided.lean`](G2/RootDivided.lean): [`G2.Pin.RootGroup.dividedPower`](G2/RootDivided.lean#L105), [`G2.Pin.RootGroup.rootAdditive`](G2/RootDivided.lean#L148), [`G2.Pin.RootGroup.rootInverse`](G2/RootDivided.lean#L161), [`G2.Pin.RootGroup.rootCubic`](G2/RootDivided.lean#L165).

### 3. Schur chart and Albert translations

**Paper:** §9.1.1 (unnumbered Schur-complement identity, p. 47); §9.4, proof of Lemma 9.4 (`lem:albert-tests`, p. 52); §10.2, proof of Proposition 10.1 (`ex:phase`, p. 54), paragraph **The Albert constant** (translations by $-T_2,-T_3$ and the unit determinant). See also the elementary Levi translations in Eq. (A.2) (`eq:pin2`).

**Checked algebraic input:** Schur chart on the invertible pivot; actual octonion translations preserve the chart, invert with negative parameter, and take the specified frame to the pivot.

**Lean declarations**
- [`G2/ChartNormalization.lean`](G2/ChartNormalization.lean): [`G2.ChartNormalization.chartMoveY`](G2/ChartNormalization.lean#L35), [`G2.ChartNormalization.chartMoveZ`](G2/ChartNormalization.lean#L41), [`G2.ChartNormalization.moveYInv`](G2/ChartNormalization.lean#L47), [`G2.ChartNormalization.moveZInv`](G2/ChartNormalization.lean#L54), [`G2.ChartNormalization.frameToPivot`](G2/ChartNormalization.lean#L61), [`G2.ChartNormalization.translationDet`](G2/ChartNormalization.lean#L176).
- [`G2/ScalingNormalization.lean`](G2/ScalingNormalization.lean): [`G2.ScalingNormalization.chartDet17`](G2/ScalingNormalization.lean#L38).

### 4. Weyl representative and signed coordinate changes

**Paper:** §9.2, paragraph **A Weyl representative** and the complementary-coordinate description (pp. 48–49); §10.2, proof of Proposition 10.1 (`ex:phase`, pp. 54–55), including the algebraic coordinate changes used before Eq. (10.2) (`ex:e3`).

**Checked algebraic input:** Six-factor Weyl word sends the 27 signed Albert directions to the prescribed target; diagonal and 16 incident directions and remaining ten directions; trace-dual coordinate basis and determinant tests.

**Lean declarations**
- [`G2/AlbertCoordinates.lean`](G2/AlbertCoordinates.lean): [`G2.Pin.AlbertCoordinates.wordSignedPermutation`](G2/AlbertCoordinates.lean#L129), [`G2.Pin.AlbertCoordinates.imageDegrees`](G2/AlbertCoordinates.lean#L132), [`G2.Pin.AlbertCoordinates.actualPivot`](G2/AlbertCoordinates.lean#L138), [`G2.Pin.AlbertCoordinates.incidentImage`](G2/AlbertCoordinates.lean#L140), [`G2.Pin.AlbertCoordinates.rawWeylValue`](G2/AlbertCoordinates.lean#L201), [`G2.Pin.AlbertCoordinates.traceDeck`](G2/AlbertCoordinates.lean#L161), [`G2.Pin.AlbertCoordinates.traceWeylValue`](G2/AlbertCoordinates.lean#L205), [`G2.Pin.AlbertCoordinates.determinant27`](G2/AlbertCoordinates.lean#L145), [`G2.Pin.AlbertCoordinates.determinant17`](G2/AlbertCoordinates.lean#L148), [`G2.Pin.AlbertCoordinates.traceCoordinateDet`](G2/AlbertCoordinates.lean#L180).

### 5. The five root exchanges and the common subgroup

**Paper:** §9.2, the five complementary pairs, their eleven-dimensional intersection and commutator Eq. (9.2) (`ex:comm`, p. 49), $[a(u),c(v)]=x_\beta(\sum_{ij\in\mathcal P_4}u_{ij}v_{ij})$; §10.2, proof of Proposition 10.1 (`ex:phase`, pp. 54–56), specifically the algebraic commutators and group words used in the exchange; Appendix A.3 (pinned root vectors and signs, pp. 73–74).

**Checked algebraic input:** Five paired roots and eleven common roots; selected pinned operators, complete exchange word and Heisenberg product/inverse/commutator on the 133 valid coordinates.

**Lean declarations**
- [`G2/Exchange.lean`](G2/Exchange.lean): [`G2.Pin.fiveByFive`](G2/Exchange.lean#L76), [`G2.Pin.bilinearCentral`](G2/Exchange.lean#L78).
- [`G2/FiniteRootAction.lean`](G2/FiniteRootAction.lean): [`G2.Pin.RootGroup.actRestrict`](G2/FiniteRootAction.lean#L49), [`G2.Pin.RootGroup.foldInverse`](G2/FiniteRootAction.lean#L94), [`G2.Pin.RootGroup.rootFPaired`](G2/FiniteRootAction.lean#L116), [`G2.Pin.RootGroup.rootFOffPair`](G2/FiniteRootAction.lean#L126), [`G2.Pin.RootGroup.rootFCenter`](G2/FiniteRootAction.lean#L136).
- [`G2/CommonGroup.lean`](G2/CommonGroup.lean): [`G2.Pin.RootGroup.commonNormalData`](G2/CommonGroup.lean#L12), [`G2.Pin.RootGroup.commonComm`](G2/CommonGroup.lean#L42), [`G2.Pin.RootGroup.iAF`](G2/CommonGroup.lean#L98), [`G2.Pin.RootGroup.iCF`](G2/CommonGroup.lean#L102), [`G2.Pin.RootGroup.exchangeF`](G2/CommonGroup.lean#L119).
- [`G2/ExchangeComposite.lean`](G2/ExchangeComposite.lean): [`G2.Pin.RootGroup.fiveExchange`](G2/ExchangeComposite.lean#L114).
- [`G2/WeylConjugation.lean`](G2/WeylConjugation.lean): [`G2.Pin.RootGroup.weylFConjugation`](G2/WeylConjugation.lean#L88).
- [`G2/HeisenbergProduct.lean`](G2/HeisenbergProduct.lean): [`G2.Pin.RootGroup.normalMultiply`](G2/HeisenbergProduct.lean#L15), [`G2.Pin.RootGroup.normalInverse`](G2/HeisenbergProduct.lean#L57), [`G2.Pin.RootGroup.fiveCommutator`](G2/HeisenbergProduct.lean#L73).

### 6. Weights, scaling determinants and divided-power actions

**Paper:** §9.3.1, Lemma 9.1 (`an:chart`, p. 50), Eqs. (9.4) (`an:four`) and (9.5) (`an:sch`), and the scalar weight calculation in §9.3.2, Lemma 9.3 (`an:stab`, pp. 51–52), with weight sums $6\theta+5\beta$ and $16\theta$ in §9.2; Appendix A.2 (coordinate identification, Eq. (A.3), `eq:pin3`). These are algebraic inputs to the Fourier and measure formulas, not formalizations of the integrals.

**Checked algebraic input:** Scalar weights, five-coordinate Fourier scaling determinant and sixteen-coordinate scaling determinant; comparison of the integral divided-power actions in the two coordinate realizations.

**Lean declarations**
- [`G2/ChartNormalization.lean`](G2/ChartNormalization.lean): [`G2.ChartNormalization.torusWeightAccount`](G2/ChartNormalization.lean#L197).
- [`G2/ScalingNormalization.lean`](G2/ScalingNormalization.lean): [`G2.ScalingNormalization.diagonalDet`](G2/ScalingNormalization.lean#L15), [`G2.ScalingNormalization.inverseScale5`](G2/ScalingNormalization.lean#L33), [`G2.ScalingNormalization.negativeScale16`](G2/ScalingNormalization.lean#L29).
- [`G2/AlbertPacketsFull.lean`](G2/AlbertPacketsFull.lean): [`G2.Pin.AlbertPackets.diagCompatibility`](G2/AlbertPacketsFull.lean#L14), [`G2.Pin.AlbertPackets.full27Compatibility`](G2/AlbertPacketsFull.lean#L42).
- [`G2/SpinPacketGroup.lean`](G2/SpinPacketGroup.lean): [`G2.Pin.SpinPacket.allSpinColumns`](G2/SpinPacketGroup.lean#L21), [`G2.Pin.SpinPacket.spinPacketCompatibility`](G2/SpinPacketGroup.lean#L23).
- [`G2/ModelAction.lean`](G2/ModelAction.lean): [`G2.Pin.ModelAction.samePacket`](G2/ModelAction.lean#L13), [`G2.Pin.ModelAction.simultaneousCompatibility`](G2/ModelAction.lean#L51), [`G2.Pin.ModelAction.albertWord`](G2/ModelAction.lean#L63).

### 7. Symplectic graph coordinates and the exterior model

**Paper:** §9.3.2, the graph-coordinate description preceding Eq. (9.6) (`an:arone`, p. 51); §10.3.1 (pp. 56–57); Appendix A.3, Eqs. (A.5) (`eq:pin5`) and (A.6) (`eq:pin6`, p. 74).

**Checked algebraic input:** Symplectic graph coordinates (the alternating matrix $J_WX$ and its inverse coordinate identification by $-J_W$); fifteen independent alternating entries; all 32 even exterior graph coefficients agree with the actual opposite-pair root word.

**Lean declarations**
- [`G2/ScalingNormalization.lean`](G2/ScalingNormalization.lean): [`G2.ScalingNormalization.graphCoordinateInverse`](G2/ScalingNormalization.lean#L101), [`G2.ScalingNormalization.graphSelfAdjoint`](G2/ScalingNormalization.lean#L108), [`G2.ScalingNormalization.recoverEntries`](G2/ScalingNormalization.lean#L116).
- [`G2/GraphCoordinates.lean`](G2/GraphCoordinates.lean): [`G2.Pin.GraphCoordinates.graphWordColumns`](G2/GraphCoordinates.lean#L40), [`G2.Pin.GraphCoordinates.graphCharacter`](G2/GraphCoordinates.lean#L139).
- [`G2/GraphBridge.lean`](G2/GraphBridge.lean): [`G2.Pin.GraphBridge.graphOnActualSlots`](G2/GraphBridge.lean#L52), [`G2.Pin.GraphBridge.graphLeading`](G2/GraphBridge.lean#L59), [`G2.Pin.GraphBridge.graphEntry`](G2/GraphBridge.lean#L66).

### 8. Pfaffian polynomial, character restrictions and the orbit slice

**Paper:** §10.3.1 (graph character restrictions, pp. 56–57) and §10.3.2 (orbit and stabilizer characters, p. 57), in particular the unnumbered Pfaffian identity $\operatorname{pf}(J_W(I-tX))/\operatorname{pf}(J_W)=1$, the condition $X^3=0$, and the slice $P_{12}=P_{23}=1$ with $P_{13}$ free; Appendix A.2, Eq. (A.4) (`eq:pin4`), and A.3, Eqs. (A.5) (`eq:pin5`) and (A.6) (`eq:pin6`).

**Checked algebraic input:** Signed polynomial and Pfaffian coefficients, graph tests, nilpotent cubic, explicit root moment restrictions. The algebraic slice calculation is also used in §10.3.2.

**Lean declarations**
- [`G2/Frequency.lean`](G2/Frequency.lean): [`G2.Pin.sameFrequency`](G2/Frequency.lean#L72).
- [`G2/Pencil.lean`](G2/Pencil.lean): [`G2.Pencil.expand`](G2/Pencil.lean#L44), [`G2.Pencil.degree0`](G2/Pencil.lean#L89), [`G2.Pencil.degree1`](G2/Pencil.lean#L97), [`G2.Pencil.degree2`](G2/Pencil.lean#L105), [`G2.Pencil.degree3`](G2/Pencil.lean#L113).
- [`G2/PureResult.lean`](G2/PureResult.lean): [`G2.Chart.fullCube`](G2/PureResult.lean#L72).
- [`G2/Complete.lean`](G2/Complete.lean): [`G2.Pin.cubeFromBrackets`](G2/Complete.lean#L37), [`G2.Pin.exactRestrictions`](G2/Complete.lean#L48), [`G2.Pin.exactSlice`](G2/Complete.lean#L55), [`G2.Pin.rawMixedLinear`](G2/Complete.lean#L64).

### 9. Albert orbit and its tangent determinant

**Paper:** §11.1, Lemma 11.1, **The orbit of $A_0$** (`frame:measure`, pp. 60–61), particularly the unnumbered differential identities and the signed-permutation Jacobian calculation in its proof.

**Checked algebraic input:** Explicit frame, differential, stabilizer calculations and algebraic unit determinant in the regular fiber.

**Lean declarations**
- [`G2/Frame.lean`](G2/Frame.lean): [`G2.Oct.frameConstants`](G2/Frame.lean#L43), [`G2.Oct.frameUnimodular`](G2/Frame.lean#L92), [`G2.Oct.inverseFrameUnimodular`](G2/Frame.lean#L99).
- [`G2/Orbit.lean`](G2/Orbit.lean): [`G2.Coord.frameMatrix`](G2/Orbit.lean#L11), [`G2.Coord.frameJac`](G2/Orbit.lean#L18), [`G2.Coord.stabilizer`](G2/Orbit.lean#L81).
- [`G2/TransportFrame.lean`](G2/TransportFrame.lean): [`G2.Oct.frame_exact`](G2/TransportFrame.lean#L173), [`G2.Oct.frame_jet_transport`](G2/TransportFrame.lean#L198), [`G2.Oct.frame_open`](G2/TransportFrame.lean#L214).

### 10. Regular nilpotent chains, centralizer and quotient determinant

**Paper:** §12.1, paragraph **The remaining twisted coinvariants** (pp. 63–64), including the unnumbered normalization $w\mapsto w-qXw+(q^2-q')X^2w$ of the cyclic chains; §12.2, Lemma 12.3 (`nil:density`, p. 64), in particular $dD_{X_0}(Z_0)$, $[L,X_0]$ and the diagonal-block determinant in its proof.

**Checked algebraic input:** Pure spinor chart, symplectically self-adjoint operator, nilpotent chain matrix and explicit centralizer; tangent and quotient determinant.

**Lean declarations**
- [`G2/PureNil.lean`](G2/PureNil.lean): [`G2.Pure.nilDet`](G2/PureNil.lean#L47), [`G2.Pure.nilMinors`](G2/PureNil.lean#L63), [`G2.Pure.nilTrace`](G2/PureNil.lean#L84), [`G2.Pure.blockIffNil`](G2/PureNil.lean#L108).
- [`G2/RegularChains.lean`](G2/RegularChains.lean): [`G2.Density.Chains.normalize_pairs`](G2/RegularChains.lean#L128), [`G2.Density.Chains.chain_certificate`](G2/RegularChains.lean#L155), [`G2.Density.Chains.rational_chain`](G2/RegularChains.lean#L205), [`G2.Density.Chains.ring_chain`](G2/RegularChains.lean#L240), [`G2.Density.Chains.primitive_chain`](G2/RegularChains.lean#L275).
- [`G2/RegularCentralizer.lean`](G2/RegularCentralizer.lean): [`G2.Density.centralizerShape`](G2/RegularCentralizer.lean#L19), [`G2.Density.lineShape`](G2/RegularCentralizer.lean#L30), [`G2.Density.unipCentralizer`](G2/RegularCentralizer.lean#L44), [`G2.Density.radicalTranslation`](G2/RegularCentralizer.lean#L54), [`G2.Density.lineDet`](G2/RegularCentralizer.lean#L64), [`G2.Density.full_line`](G2/RegularCentralizer.lean#L149), [`G2.Density.full_point`](G2/RegularCentralizer.lean#L178).
- [`G2/Density.lean`](G2/Density.lean): [`G2.Density.tangent_unimodular`](G2/Density.lean#L183), [`G2.Density.quotient_determinants`](G2/Density.lean#L197), [`G2.Density.trace_split`](G2/Density.lean#L213), [`G2.Density.tangent_kernel`](G2/Density.lean#L225), [`G2.Density.transverse`](G2/Density.lean#L264).

### 11. Flag and short-root quotient coordinates

**Paper:** §12.3.1, Lemma 12.4 (`an:qd`, pp. 65–66), item (1), Eq. (12.2) (`eq:rev-QD`), which has determinant powers $|\det A|_k^2$ and $|\det A|_k^3$, and the algebraic change of variables used in item (2), Eq. (12.3) (`eq:rev-QF`). The actual densities and Fourier transform still use the paper's analytic argument.

**Checked algebraic input:** Symplectic line and flag coordinate calculations; polynomial, Levi and quotient determinant identities underlying the powers of (det A) in the densities.

**Lean declarations**
- [`G2/Quad.lean`](G2/Quad.lean): [`G2.Density.levi_jacobians`](G2/Quad.lean#L116), [`G2.Density.density_balance`](G2/Quad.lean#L126), [`G2.Density.line_conjugation`](G2/Quad.lean#L141), [`G2.Density.line_change`](G2/Quad.lean#L153).
- [`G2/TransportRadical.lean`](G2/TransportRadical.lean): [`G2.Density.opposite_jacobians`](G2/TransportRadical.lean#L96), [`G2.Density.flag_density_transport`](G2/TransportRadical.lean#L105).
- [`G2/TransportRatio.lean`](G2/TransportRatio.lean): [`G2.Density.flag_ratio`](G2/TransportRatio.lean#L33).

The theorem index also includes auxiliary algebraic identities not explicitly cited in this map. For transport, read the hypotheses of the Lean declarations: e.g. a lemma about an action with specified properties does not construct the abstract group or prove every property of its minimal representation.

## Limits of the formalization

- The root-group results concern the explicitly pinned adjoint coordinate operators, not a formalized analytic representation $\Pi$.
- Coordinate determinants and weight sums do not establish the absolute normalization of its invariant measure, in particular $m(-1)=1$.
- Fourier-Plancherel, integration over local and adelic quotients, the global equality $c_A=c_C$, the product of the local scalars, and convergence are not Lean statements in this project.
- The smooth-vector and singular-support arguments in §§9.3, 11.3 and 12.4, the pairing identities in §§11–13, and the analytic estimates in Appendix B remain mathematical proofs in the paper.
- The code includes the algebraic ingredients of these steps where listed above, but the refined Whittaker formula and the local adjunction theorem as a whole are not formalized.
