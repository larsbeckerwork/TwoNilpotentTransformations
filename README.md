# Pointwise convergence of double ergodic averages for nilpotent actions

Let $T,S$ be invertible measure-preserving transformations of a probability space. If they generate a nilpotent group of class at most $d$, then

$$
A_N(x)=\frac{1}{N}\sum_{n=0}^{N-1} F(T^n x)\,G(S^n x)
$$

converges almost everywhere as $N\to\infty$ for complex-valued $F\in L^p$, $G\in L^q$, $1\le p,q\le\infty$ and $1/p+1/q\le1$. This includes the endpoints $L^1\times L^\infty$ and $L^\infty\times L^1$.

For two jointly measurable measure-preserving flows whose ranges together generate a nilpotent group of class at most $d$, the same conclusion holds as $R\to\infty$ through all positive real numbers for

$$
B_R(x)=\frac{1}{R}\int_0^R F(T_t x)\,G(S_t x)\,dt.
$$

Both averages start their two orbits at the **same point** $x$. Applying the pointwise ergodic theorem on the product space would give convergence for almost every pair $(x,y)$, which can leave the entire diagonal untreated. The jump bound below controls the averages on the diagonal itself. No ergodicity assumption is needed.

## Jump bound

A path $a$ has at least $J$ jumps of size greater than $\delta$ if there are times

$$
0<r_1<R_1\le r_2<R_2\le\cdots\le r_J<R_J,
\qquad |a(R_j)-a(r_j)|>\delta.
$$

Write $N_\delta(a)$ for the supremum of these jump counts. For inputs of modulus at most one almost everywhere and either family of averages, the formalization proves

$$
\mu\{x:N_\delta(a(x))\ge J\}
\le C_{d,\delta}\frac{\log(2+J)}{\sqrt J},
\qquad \delta>0,\quad J\in\mathbb N,\quad J\ge1.
$$

The constant is uniform in the system, the functions and the number of jumps. The definition of a witness permits two adjacent intervals to share an endpoint.

## Where to read the proofs

[Challenge.lean](Challenge.lean) gives the four statements and the definitions they use in one short file importing only Mathlib. [Solution.lean](Solution.lean) proves those statements by applying the results in [Nilpotent/Main.lean](Nilpotent/Main.lean). All names below are in the namespace `NilpotentActions`.

| Result | Theorem in the library | Independent comparison statement |
|---|---|---|
| Theorem 1, discrete jump bound | [`discreteJumps`](Nilpotent/Main.lean#L37) | [`discrete_jump_bound`](Solution.lean#L23) |
| Theorem 1, discrete convergence | [`discreteLimit`](Nilpotent/Main.lean#L40) | [`discrete_convergence`](Solution.lean#L31) |
| Theorem 2, continuous jump bound | [`continuousJumps`](Nilpotent/Main.lean#L43) | [`continuous_jump_bound`](Solution.lean#L39) |
| Theorem 2, continuous convergence | [`continuousLimit`](Nilpotent/Main.lean#L46) | [`continuous_convergence`](Solution.lean#L47) |

The [proof guide](docs/ProofGuide.md) links each numbered result to its Lean declarations. The central estimate is [Proposition 3](Nilpotent/Testing/AbsoluteConvergence.lean). For moving tests it gives a single exceptional set chosen before the tests and the three grid origins. This order of quantifiers allows the proof to average over origins after selecting jumps.

## Using the library

Install [elan](https://lean-lang.org/install/) and run these commands from the repository root. The project pins Lean 4.36.0 and the corresponding Mathlib release in [lake-manifest.json](lake-manifest.json).

```sh
lake exe cache get
lake build
```

To use the main theorems in another file, import the library.

```lean
import Nilpotent

open NilpotentActions

#check discreteJumps
#check discreteLimit
#check continuousJumps
#check continuousLimit
#check GradedModel.testingSeries
```

## Verification

```sh
lake env lean scripts/CheckAxioms.lean
lake env lean --run scripts/Replay.lean Solution
```

The first command checks the exported declarations for axiom dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. The second replays the project's proof terms in a fresh kernel environment initialized with the pinned external dependencies.

For [Palomar](https://palomar-registry.org/how-to-submit), the independent statements in `Challenge.lean` have four intentional `sorry` placeholders. The proof library and `Solution.lean` do not import that file. To compare the statement and proof on Linux with Bubblewrap installed and unprivileged user namespaces enabled, run

```sh
lake build Challenge Solution
lake comparator --config comparator.json
```

## Source and license

The mathematical source is the manuscript *Pointwise convergence of double ergodic averages for nilpotent actions*. [Project metadata](formalization.yaml) records the source version, authorship, use of AI and review status.

Maintained by Lars Becker. Released under the [Apache License 2.0](LICENSE).
