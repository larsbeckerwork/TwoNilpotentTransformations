# Proof guide

[Theorems 1 and 2](../Nilpotent/Main.lean) assert almost everywhere convergence and bounds for the jump counts of two double averages. The hypotheses and the order of the quantifiers appear in [Statements.lean](../Nilpotent/Statements.lean). The numbering throughout this guide follows *Pointwise convergence of double ergodic averages for nilpotent actions*.

## Theorem 1. From selected jumps to a varying test

A witness to $J$ jumps gives $2J$ endpoints. Assign each increment a phase so that it contributes its absolute value. The resulting coefficient function in time has total variation at most $2J$ pointwise. Consecutive jump intervals may share an endpoint. The [jump lemmas](../Nilpotent/Ergodic/JumpEvents.lean) handle that case before rounding the endpoints.

The [spline identity](../Nilpotent/Averages/Splines.lean) replaces adjacent averages by a convolution with a mean-zero kernel. [Averaging over the origins](../Nilpotent/Averages/Discretization.lean) recovers the increment. The common exceptional set in Proposition 3 makes it possible to do this averaging with the same set discarded at each choice of origins.

The remaining estimate has order $\sqrt J\log(2+J)$ times the volume of the box. On the event under consideration the sum of the selected jumps exceeds $\delta J$. Division gives the factor $J^{-1/2}\log(2+J)$, with constants allowed to depend on $\delta$ and $d$.

[Transference.lean](../Nilpotent/Ergodic/Transference.lean) contains both the lattice argument and the passage to an arbitrary probability space. The free model is fixed by the class bound. Its construction uses [Lyndon brackets](../Nilpotent/Groups/LyndonBrackets.lean), [integral coordinates](../Nilpotent/Groups/IntegralModel.lean) and the [universal property](../Nilpotent/Groups/UniversalProperty.lean). The abstract hypotheses on the product, axes and brackets are discharged for that model.

## Theorem 2. From integer times to all real times

The [sampling argument](../Nilpotent/Ergodic/Sampling.lean) first treats a finite family of rational times. The discrete estimate holds uniformly for the time maps of each common mesh. Convergence of the samples transfers the estimate to these rational times. Path continuity then permits the approximation of real jump witnesses by rational ones, with common endpoints kept equal.

In both time domains, the jump bound implies the Cauchy criterion almost everywhere for bounded inputs. [Convergence.lean](../Nilpotent/Ergodic/Convergence.lean) proves the truncation and maximal estimates used to extend the conclusion to the full exponent range.

## Proposition 3. A common exceptional set for all origins

Fix a graded model with $d\ge 2$ and a sufficiently large power of two $L$. Let $C_0,D\ge 1$, $K\in\mathbb N$ and $L^{K+1}\le D$. Each of $P,S,H_0,\ldots,H_K$ has modulus at most one and is supported in the box
$|x|,|y|\le D$, $|u_i|\le D^{w_i}$, where $w_i$ is the weight of the vertical coordinate $u_i$.

For each choice of origins $\gamma\in\mathbb Z^3$, put $t_k=L^{K+1-k}$. At level $0\le k\le K$ the [allowed triples](../Nilpotent/Testing/AbsoluteConvergence.lean#L21) are the points $a\in\gamma+t_k\mathbb Z^3$ with $|a_1+a_2+a_3|\le C_0t_k$. Write $\Lambda_{t_k,a}$ for the [signed trilinear form](../Nilpotent/Statements.lean#L115) over the three intervals of length $t_k$ starting at $a_1,a_2,a_3$. Its normalization is $1/t_k$.

For every $J_0\ge 1$ and every pair $P,S$, the [testing theorem](../Nilpotent/Testing/AbsoluteConvergence.lean) gives a finite set $E$ with $\#E\lesssim D^{\mathsf q}/J_0$ such that

$$
\sum_{k,a}|\Lambda_{t_k,a}(P,\mathbf{1}_{E^c}H_k,S)|
\lesssim D^{\mathsf q}\sqrt{J_0}\log(2+J_0)
$$

for every choice of the three grid origins and all tests satisfying $\sum_{k<K}|H_{k+1}-H_k|\le 2J_0$ pointwise. The sum runs over the allowed triples at levels $0\le k\le K$. The set $E$ may depend on $K,P,S$ and the numerical parameters. It is chosen before the origins and the tests. Here $\mathsf q$ is the homogeneous dimension. A fixed test satisfies the bound $O(D^{\mathsf q})$ without an exceptional set. The implied constants depend only on the model, $L$ and $C_0$.

The [three-band argument](../Nilpotent/Testing/ThreeBands.lean) telescopes the changes of the two truncated matrices and the test approximation. The [matrix estimate](../Nilpotent/Estimates/MatrixBands.lean) controls the changes in either matrix. The [incidence estimate](../Nilpotent/Testing/IncidenceEstimate.lean) controls the change in the test approximation. The latter estimate compares approximations at consecutive dyadic accuracies.

## Results by number

The public statements use the namespace `NilpotentActions`. The definitions of the specializations and of the polynomial lift example are in [Actions.lean](../Nilpotent/Applications/Actions.lean). The unconditional specializations are in [Main.lean](../Nilpotent/Main.lean).

| Manuscript | Declarations in `NilpotentActions` | What to check |
|---|---|---|
| Theorem 1 | [`discreteJumps`](../Nilpotent/Main.lean#L37), [`discreteLimit`](../Nilpotent/Main.lean#L40) | The integer average starts at zero. The last term has index $N-1$. |
| Theorem 2 | [`continuousJumps`](../Nilpotent/Main.lean#L43), [`continuousLimit`](../Nilpotent/Main.lean#L46) | Jointly measurable flows, integration on $[0,R]$, and a limit over all real $R\to\infty$. |
| Proposition 3 | [`GradedModel.testing`](../Nilpotent/Main.lean#L32), [`GradedModel.testingSeries`](../Nilpotent/Testing/AbsoluteConvergence.lean#L105) | For each fixed graded model the dyadic threshold precedes the offset bound. The exceptional set precedes the varying tests and the three grid origins. |
| Introduction and specializations | [`affine`](../Nilpotent/Main.lean#L48), [`fromOne`](../Nilpotent/Main.lean#L50), [`sampled`](../Nilpotent/Main.lean#L52) | The affine statement imposes the class bound just on the two step elements. |
| Proposition 5 | [`powers`](../Nilpotent/Main.lean#L55), [`virtuallyNilpotent`](../Nilpotent/Main.lean#L57) | The jump constant may depend on the exponent. The subgroup of finite index need not be normal. |
| Proposition 35 | [`liftObstruction`](../Nilpotent/Applications/Actions.lean#L82), [`liftAverageObstruction`](../Nilpotent/Applications/Actions.lean#L94), [`finiteLiftVanishing`](../Nilpotent/Applications/Actions.lean#L112) | A lift has one common conull set for all nonnegative times. The proposed lift needs no nilpotence assumption. |
| Circle examples | [`circle_limits_differ`](../Nilpotent/Applications/Actions.lean#L326), [`squareSkewExtension`](../Nilpotent/Applications/Actions.lean#L66), [`liftedFourierExpansion`](../Nilpotent/Applications/Actions.lean#L219), [`squareOrbitAverage_fourier`](../Nilpotent/Applications/Actions.lean#L237), [`liftedModes`](../Nilpotent/Main.lean#L67) | The Fourier expansion has sum of absolute coefficients $e$. For a fixed rotation the modes converge on a common conull set. The conclusion concerns the specified circle test. |

The actions use permutations, with the transformation and its inverse measure preserving. The flow laws hold pointwise. The nilpotency condition is on the subgroup generated by the two transformations or by the union of both flow ranges. The limit statements take $1\le p,q\le\infty$ and $1/p+1/q\le1$. The quantitative statements take functions bounded by one almost everywhere. The constant depends on $d,\delta$ and precedes the system, inputs and jump count.

A jump witness has strictly positive starting times and a strict threshold. Consecutive intervals may share their endpoint. The probability in `JumpBound` is written using `Measure.real`. The discrete event is compared on measurable representatives in [JumpEvents.lean](../Nilpotent/Ergodic/JumpEvents.lean). For real times, [Sampling.lean](../Nilpotent/Ergodic/Sampling.lean) reduces finite witnesses to rational endpoints on continuous paths, and [Convergence.lean](../Nilpotent/Ergodic/Convergence.lean) establishes local orbit integrability almost everywhere.

### Intermediate results

The remaining entries use `NilpotentActions.GradedModel` unless qualified.

| Number | Lean declarations and comparison |
|---|---|
| 4 | [`NilpotentActions.splineApproximation`](../Nilpotent/Applications/Actions.lean#L405) supplies one compact approximation and a primitive for each pair of adjacent dilations, uniformly over all positive scales. |
| 6 | [`packedMass_tsum`](../Nilpotent/Operators/Truncation.lean#L2079) and [`packedMass_two_tsum`](../Nilpotent/Operators/Truncation.lean#L2129) include the pre-change and post-change choices. |
| 7–8 | [`patchBoundary`](../Nilpotent/Geometry/PolynomialBoundary.lean#L1257) treats the finite lattice pieces near the real frontier. [`incidenceBoundary`](../Nilpotent/Geometry/CellBoundary.lean#L1060) uses open balls. Both exponents are independent of the ratio. |
| 9 | [`wordDecay_uniform`](../Nilpotent/Arithmetic/WordDecay.lean#L2126) treats signed words with distinct variable indices and a sufficiently long alternating subsequence. |
| 10 | [`wordLocalLimit_full`](../Nilpotent/Estimates/WordAverages.lean#L1378) gives a common compact support, uniform density and point-mass bounds, and derivatives in auxiliary parameters. The real cutoff $Q$ enters the order sum through $\lfloor Q\rfloor$. |
| 11 | [`weightedIncidence_translated`](../Nilpotent/Estimates/WordAverages.lean#L1845) chooses the even exponent before the window bounds. The two moments and the rectangle estimate use the same exponent. The lattice may be right translated by a real point. |
| 12 | [`listResult_with_roots`](../Nilpotent/Testing/ListApproximation.lean#L3129) includes all retained roots, even those with empty reports. Spatial level $k$ uses report $k+1$. The ordered lists in [`ListResult`](../Nilpotent/Testing/ListApproximation.lean#L1249) consist of functions of the physical rows. |
| Matrix estimate | [`matrix_bands`](../Nilpotent/Estimates/MatrixBands.lean#L703) chooses a common exponent before the ratio and offset bound. It covers both orders, independent companion thresholds in $[\sigma,2\sigma]$, unmasked raw tests, fixed tests and one exceptional set for moving tests. [`MatrixPairBound.tsum`](../Nilpotent/Estimates/MatrixBands.lean#L647) bounds the series over all allowed triples. |
| 13 | [`factorWithChanges`](../Nilpotent/Matrix/FactorChanges.lean#L1558) supplies the factors for both orders, a charge budget $5V_0/(2\sigma^2)$, and a per-level mass budget $30V_0/\sigma$. |
| 14 | [`sampledRowMax`](../Nilpotent/Matrix/RowSamples.lean#L811) controls both running maxima and the displaced maximum. |
| 15 | [`compareSamples`](../Nilpotent/Matrix/WindowRanks.lean#L1384) gives the two rank comparisons. The restrictions and operator bounds are used in [`replacementError_bound`](../Nilpotent/Matrix/ColumnVariance.lean#L606) and [`columnWindow_change`](../Nilpotent/Matrix/ColumnVariance.lean#L1350). |
| 16 | [`affectedWeak`](../Nilpotent/Matrix/AffectedWindows.lean#L1235) bounds the distribution of frozen mass on every finite collection of affected windows. |
| 17 | [`lineRawCoarse`](../Nilpotent/Matrix/ExceptionalLines.lean#L736), [`commonMask`](../Nilpotent/Matrix/ExceptionalLines.lean#L973), [`rawTestVariation_uniform`](../Nilpotent/Estimates/MatrixBands.lean#L156) and [`jointMask_lines_uniform`](../Nilpotent/Estimates/MatrixBands.lean#L176) give a common positive exponent before the grid parameters. The same exceptional set works for both orders. |
| 18 | [`horizontalSingle_real`](../Nilpotent/Estimates/WordAverages.lean#L759) uses real $Q\ge2$ in both mollifiers. The finite order sum ends at $\lfloor Q\rfloor$. |
| 19 | [`fixedInputMax`](../Nilpotent/Maximal/FixedInput.lean#L2467) controls the countable supremum for Hilbert-valued inputs. |
| 20 | [`markIntervalEnergy`](../Nilpotent/Matrix/MarkEnergy.lean#L885) sums over disjoint count intervals. |
| 21 | [`movingCovarianceMax`](../Nilpotent/Matrix/BandEstimates.lean#L77) is uniform over kernels. [`movingHighMax`](../Nilpotent/Matrix/BandEstimates.lean#L191) specializes it to the horizontal difference. |
| 22 | [`quartic_translated_uniform`](../Nilpotent/Estimates/MatrixBands.lean#L961) permits an arbitrary integer column origin and measurable target windows with bounded overlap. [`quarticTestingWindows_uniform`](../Nilpotent/Quartic/TestingWindows.lean#L1911) handles the truncated kernels. |
| 23 | [`posteriorLocal`](../Nilpotent/Quartic/RowObservations.lean#L1582) and [`historyRatio`](../Nilpotent/Quartic/RowObservations.lean#L1060) give localization and stability on either vertex. [`posterior_translate`](../Nilpotent/Estimates/MatrixBands.lean#L1067) transports the conditional laws. |
| 24 | [`conditionalGramChange`](../Nilpotent/Quartic/ConditionalGram.lean#L1690), [`NilpotentActions.RowObservation.gramLag_trace`](../Nilpotent/Quartic/ConditionalGram.lean#L1835), [`gramGridEstimates`](../Nilpotent/Quartic/LagDifferences.lean#L1240) handle the trace, variation and norm estimates. See also [`translatedGram_bounds`](../Nilpotent/Estimates/MatrixBands.lean#L1155). |
| 25 | [`lagSquareSum`](../Nilpotent/Quartic/LagDifferences.lean#L1530) bounds changes of lag. [`childSquareSum`](../Nilpotent/Quartic/LagDifferences.lean#L1324) bounds the changes on passage to children. [`translatedSquare_bounds`](../Nilpotent/Estimates/MatrixBands.lean#L1423) combines the estimates on translated grids. |
| 26 | [`nearRowSquare`](../Nilpotent/Quartic/NearbyRows.lean#L1042) uses a pair of counting-measure marginals bounded by one. See [`translatedPair_bounds`](../Nilpotent/Estimates/MatrixBands.lean#L1238). |
| 27 | [`mixedPairingChange`](../Nilpotent/Quartic/MixedPairings.lean#L1970) and [`translatedMixed_bounds`](../Nilpotent/Estimates/MatrixBands.lean#L1340) bound both comparison errors for all admissible shifts. |
| 28 | [`realIncidence`](../Nilpotent/Incidence/RealKernel.lean#L2726), [`origin_trace_form`](../Nilpotent/Incidence/OriginAverages.lean#L873). The sign convention at knots uses the right derivative. |
| 29 | [`physicalGridCounts`](../Nilpotent/Testing/GridCoordinates.lean#L1826) transports counts and character frequencies to the original coordinates on each side. |
| 30 | [`tensor_error`](../Nilpotent/Incidence/TensorApproximation.lean#L1131), [`tensor_diff`](../Nilpotent/Incidence/TensorApproximation.lean#L1439), [`gridAccuracy`](../Nilpotent/Testing/GridCoordinates.lean#L74). The difference estimate is used between consecutive dyadic resolutions. |
| 31 | [`fit_bounds`](../Nilpotent/Fitting/LagEstimates.lean#L1126) uses the same starting depth for all three estimates. [`FitTests.fine_product_bound`](../Nilpotent/Testing/FineScales.lean#L805) proves the terminal position condition even for a single level. Empty lists are padded with zeros. |
| 32 | [`gain_by_lag`](../Nilpotent/Fitting/StoppedGains.lean#L1773) groups the gains by lag using finite measurable partitions. |
| 33 | [`fit_fixed_lag`](../Nilpotent/Fitting/LagEstimates.lean#L104) controls one lag uniformly up to the stopping depth. |
| 34 | [`incidenceBand`](../Nilpotent/Testing/IncidenceEstimate.lean#L525) gives the integral of the absolute window trace with independently chosen $0<\sigma\le1$, $0<\theta\le1$, and $\theta\le\theta'\le2\theta$. [`incidenceBands`](../Nilpotent/Main.lean#L61) specializes to the dyadic lists and bounds the sum of absolute forms. |
| §18 | [`testing_of_scheduled_charts`](../Nilpotent/Testing/ThreeBands.lean#L1637) sums the three bands. [`NilpotentActions.chartEstimate`](../Nilpotent/Main.lean#L24) supplies the charts. |

In the quartic estimates the origin is an arbitrary integer. The column indexed by $z$ has physical coordinate $z+a$. The row measures are $dr/t^b$ and $ds/t^b$. At levels $0\le k\le K$ the scale is $t_k=L^{K+1-k}$. In the matrix bands the parameter $n\ge0$ represents $\sigma=2^{-(n+1)}$.

The vertical summations in Lemma 34 run over finite sets containing the physical rows. [`IncidenceGrid.extend`](../Nilpotent/Testing/FittedTrace.lean#L1366) shows how to include those rows on both sides and preserve the tested forms. For $0<\epsilon\le\epsilon_0$ the exponent is $\min(2/p,2\epsilon,1)$. The group fixes $p$ and $\epsilon_0$ before the dyadic ratio, offset bound and list parameters. The exponent $p$ is the larger of the exponents used for the short and exceptional terms.
