# Correspondence with the paper

The references below are to *Whittaker coefficients of cuspidal representations of G₂*, source revision of 25 December 2026. The references identify the algebraic inputs in the indicated sections; LaTeX source labels are included where available. Formula labels in parentheses are the LaTeX source labels, provided to make the correspondence unambiguous. This is a map of the algebraic inputs to the proofs, not a claim that every statement of the indicated section is formalized.

The fully qualified Lean names can be found by searching `verification/THEOREM_INDEX.tsv` for the module and declaration listed below. Every named theorem is included in `Check.lean`.

| Paper location | Checked algebraic input | Lean module and representative declaration(s) |
|---|---|---|
| Appendix A.1; §9.1 | Split octonion multiplication, trace, norm, derivations and the concrete root-coordinate dictionary | `Oct`, `Deriv.allRootsDerivations`, `Deriv.allBrackets`, `Dictionary`, `Albert.centralComparison`, `AlbertOrth` |
| Appendix A.2–A.3 | Root-system enumeration, integral root strings, signs, brackets, Jacobi and the fixed pinning | `Roots.gradingCounts`, `Roots.simpleSystem`, `RootClosure`, `Cocycle`, `PinLaws`, `Pinning`, `RootDivided` |
| §9.1; §9.4 (Albert translations) | Schur chart on the invertible pivot; actual octonion translations preserve the chart, invert with negative parameter, and take the specified frame to the pivot | `ChartNormalization.chartMoveY`, `chartMoveZ`, `moveYInv`, `moveZInv`, `frameToPivot`, `translationDet`, `ScalingNormalization.chartDet17` |
| §9.2; §10.2 | Six-factor Weyl word sends the 27 signed Albert directions to the prescribed target; diagonal and 16 incident directions and remaining ten directions; trace-dual coordinate basis and determinant tests | `AlbertCoordinates.wordSignedPermutation`, `imageDegrees`, `actualPivot`, `incidentImage`, `rawWeylValue`, `traceDeck`, `traceWeylValue`, `determinant27`, `determinant17`, `traceCoordinateDet` |
| §9.2; §10.2; Appendix A.3 | Five paired roots and eleven common roots; selected pinned operators, complete exchange word and Heisenberg product/inverse/commutator on the 133 valid coordinates | `Exchange.fiveByFive`, `Exchange.bilinearCentral`, `FiniteRootAction`, `CommonGroup`, `ExchangeComposite.fiveExchange`, `WeylConjugation.weylFConjugation`, `HeisenbergProduct.normalMultiply`, `normalInverse`, `fiveCommutator` |
| §9.3 (an:sch, an:four, an:stab); Appendix A.2 | Scalar weights, five-coordinate Fourier scaling determinant and sixteen-coordinate scaling determinant; comparison of the integral divided-power actions in the two coordinate realizations | `ChartNormalization.torusWeightAccount`, `ScalingNormalization.diagonalDet`, `inverseScale5`, `negativeScale16`, `AlbertPacketsFull`, `SpinPacketGroup`, `ModelAction` |
| §9.3 (an:arone); §10.3.1; Appendix A.3 (pin5, pin6) | Symplectic graph coordinates (Z=J_WX), (X=-J_WZ); fifteen independent alternating entries; all 32 even exterior graph coefficients agree with the actual opposite-pair root word | `ScalingNormalization.graphCoordinateInverse`, `graphSelfAdjoint`, `recoverEntries`, `GraphCoordinates.graphWordColumns`, `graphCharacter`, `GraphBridge.graphOnActualSlots`, `graphLeading`, `graphEntry` |
| §10.3.1; Appendix A.3 (pin5, pin6) | Signed polynomial and Pfaffian coefficients, graph tests, nilpotent cubic, explicit root moment restrictions | `Frequency.sameFrequency`, `Pencil`, `PureResult.fullCube`, `Complete.cubeFromBrackets`, `exactRestrictions`, `exactSlice`, `rawMixedLinear` |
| §11.1 (Frame orbit lemma) | Explicit frame, differential, stabilizer calculations and algebraic unit determinant in the regular fiber | `Frame.frameConstants`, `frameUnimodular`, `inverseFrameUnimodular`, `Orbit.frameMatrix`, `frameJac`, `stabilizer`, `TransportFrame.frame_exact`, `frame_jet_transport`, `frame_open` |
| §12.1–12.2 (regular nilpotent orbit, nil:density) | Pure spinor chart, symplectically self-adjoint operator, nilpotent chain matrix and explicit centralizer; tangent and quotient determinant | `PureNil`, `RegularChains`, `RegularCentralizer`, `Density.tangent_unimodular`, `quotient_determinants`, `trace_split`, `tangent_kernel`, `transverse` |
| §12.3 (an:qd; eq:rev-QD) | Symplectic line and flag coordinate calculations; polynomial, Levi and quotient determinant identities underlying the powers of (det A) in the densities | `Quad.levi_jacobians`, `density_balance`, `line_conjugation`, `line_change`, `TransportRadical.opposite_jacobians`, `flag_density_transport`, `TransportRatio.flag_ratio` |

The theorem index also includes auxiliary algebraic identities not explicitly cited in this table. For transport, read the hypotheses of the Lean declarations: e.g. a lemma about an action with specified properties does not construct the abstract group or prove every property of its minimal representation.

## Limits of the formalization

- The root-group results concern the explicitly pinned adjoint coordinate operators, not a formalized analytic representation $\Pi$.
- Coordinate determinants and weight sums do not establish the absolute normalization of its invariant measure, in particular $m(-1)=1$.
- Fourier-Plancherel, integration over local and adelic quotients, the global equality $c_A=c_C$, the product of the local scalars, and convergence are not Lean statements in this project.
- The smooth-vector and singular-support arguments in §§9.3, 11.3 and 12.4, the pairing identities in §§11–13, and the analytic estimates in Appendix B remain mathematical proofs in the paper.
- The code includes the algebraic ingredients of these steps where listed above, but the refined Whittaker formula and the local adjunction theorem as a whole are not formalized.
