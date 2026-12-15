# Pointwise convergence of double ergodic averages for nilpotent actions

Let $T,S$ be invertible measure-preserving transformations of a probability space $(\Omega,\mu)$. If they generate a nilpotent group of class at most $d$, then

$$
A_N(x)=\frac{1}{N}\sum_{n=0}^{N-1} F(T^n x)\,G(S^n x)
$$

converges almost everywhere as $N\to\infty$ for complex-valued $F\in L^p$, $G\in L^q$, $1\le p,q\le\infty$ and $1/p+1/q\le1$. This includes the endpoints $L^1\times L^\infty$ and $L^\infty\times L^1$.

For two jointly measurable measure-preserving flows whose ranges together generate a nilpotent group of class at most $d$, the same conclusion holds as $R\to\infty$ through all positive real numbers for

$$
B_R(x)=\frac{1}{R}\int_0^R F(T_t x)\,G(S_t x)\,dt.
$$

Both orbits start at $x$. The action laws and nilpotency relations hold pointwise. Neither theorem requires ergodicity.

## Jump bound

For each $x$, let $a_x$ denote either the path $N\mapsto A_N(x)$ on the positive integers or the path $R\mapsto B_R(x)$ on the positive reals. For $\delta>0$, let $N_\delta(a_x)$ be the supremum of the positive integers $J$ for which there exist times $r_j,R_j$ in the domain of $a_x$ satisfying

```math
\begin{aligned}
0 < r_j < R_j,\quad \lvert a_x(R_j)-a_x(r_j)\rvert &> \delta && (1\le j\le J),\\
R_j &\le r_{j+1} && (1\le j<J).
\end{aligned}
```

The count is zero if there are no such jumps. If $|F|,|G|\le 1$ almost everywhere, then for every integer $J\ge 1$,

```math
\mu\bigl\{x \in \Omega \mid N_\delta(a_x) \ge J\bigr\}
\le C_{d,\delta}\,\frac{\log(2+J)}{\sqrt{J}}.
```

The constant depends only on $d$ and $\delta$.

## Lean declarations

[Challenge.lean](Challenge.lean) imports only Mathlib and contains the four statements with `sorry` placeholders. The library and [Solution.lean](Solution.lean) are independent of this file. The following declarations belong to the namespace `NilpotentActions`.

| Result | Theorem in the library | Theorem in `Solution.lean` |
|---|---|---|
| Theorem 1, discrete jump bound | [`discreteJumps`](Nilpotent/Main.lean#L37) | [`discrete_jump_bound`](Solution.lean#L23) |
| Theorem 1, discrete convergence | [`discreteLimit`](Nilpotent/Main.lean#L40) | [`discrete_convergence`](Solution.lean#L31) |
| Theorem 2, continuous jump bound | [`continuousJumps`](Nilpotent/Main.lean#L43) | [`continuous_jump_bound`](Solution.lean#L39) |
| Theorem 2, continuous convergence | [`continuousLimit`](Nilpotent/Main.lean#L46) | [`continuous_convergence`](Solution.lean#L47) |

The [proof guide](docs/ProofGuide.md) links each numbered result to its Lean declarations. The central estimate is [Proposition 3](Nilpotent/Testing/AbsoluteConvergence.lean). For moving tests it gives a single exceptional set chosen before the tests and the three grid origins. This order of quantifiers allows the proof to average over origins after selecting jumps.

## Build

The project uses Lean 4.36.0 and the Mathlib revision in [lake-manifest.json](lake-manifest.json).

```sh
lake exe cache get
lake build
```

## Verification

```sh
lake env lean scripts/CheckAxioms.lean
lake env lean --run scripts/Replay.lean Solution
```

The first command checks the exported declarations for axiom dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. The second replays the project's proof terms in a fresh kernel environment initialized with the pinned external dependencies.

Statement comparison on Linux requires Bubblewrap and unprivileged user namespaces.

```sh
lake build Challenge Solution
lake comparator --config comparator.json
```

## Source and license

The mathematical source is the manuscript *Pointwise convergence of double ergodic averages for nilpotent actions*. [Project metadata](formalization.yaml) records the source version, authorship, use of AI and review status.

[Apache License 2.0](LICENSE).
