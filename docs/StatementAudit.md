# Statement audit of Theorems 1 and 2

The four [solution declarations](../Solution.lean#L23) give the conclusions of
Theorems 1 and 2 for pointwise actions. I compared them with lines 93–140 of
`nilpotent_actions.tex`, whose SHA-256 matches the manuscript identifier in
[formalization.yaml](../formalization.yaml). The scope of the action laws is
the one point worth making explicit in the manuscript.

## Which actions are covered?

[ClassLE](../Nilpotent/Statements.lean#L20) tests the subgroup generated in
the permutation group. Mathlib starts its lower central series at the
subgroup and takes the commutator with that subgroup at each step.
Thus class zero forces triviality and class one allows every commuting pair.
The real-time hypothesis uses the union of both full ranges. Neither theorem
requires faithfulness, ergodicity, or a standard probability space.

If transformations are interpreted modulo null sets, the discrete result
has a short additional reduction. Given measurable representatives and
measurable representatives of the inverses, choose a measurable conull set
on which the inverse identities and all word relations hold. There are only
countably many words. Intersect its preimages under all words, including
the empty word. The resulting conull set is invariant under all four maps.
Restrict there and extend by the identity on the complement. The new maps
satisfy the relations everywhere and preserve the averages almost everywhere.

For [Flow](../Nilpotent/Statements.lean#L26), the group laws hold for every
time and point. A separate exceptional set for each pair of real times
cannot be removed by the preceding countable intersection. The exported
theorem does not supply a realization of such actions. The manuscript's
left-action convention supports the pointwise reading. To remove ambiguity,
add “We take the action laws and the nilpotency relations to hold pointwise.”

## Averages, jumps and limits

* Both factors start at the same point. The discrete sum runs from zero
  through \(N-1\). The integral uses Lebesgue measure on \([0,R]\).
  Positive left endpoints exclude the zero-radius values of both definitions.
* [Jumps](../Nilpotent/Statements.lean#L34) asks for a witness of length
  \(J\). Truncation gives all shorter lengths, so this is equivalent to
  \(N_\delta\ge J\), including infinite counts. The size inequality is strict
  and successive intervals may touch. The constant precedes the system,
  inputs and count. The bound is \(C\log(2+J)/\sqrt J\) for every integer
  \(J\ge1\). For real thresholds one can round up and absorb the bounded
  change in the logarithm.
* [Admissible](../Nilpotent/Statements.lean#L44) uses extended nonnegative
  reals, so the reciprocal of infinity is zero. Both endpoint pairs and
  the strict Hölder range are included. The complex limit may depend on
  the point. The real filter is at infinity over all real radii.
* Lean assigns zero to a nonintegrable Bochner integral.
  [Local integrability](../Nilpotent/Ergodic/Convergence.lean#L404)
  holds for every radius on one conull set under the stated hypotheses.
  Bounded inputs qualify with both exponents infinite.
  [Changing representatives](../Nilpotent/Ergodic/JumpEvents.lean#L506)
  preserves the entire path almost everywhere.
* The probability bound uses outer measure converted to a real number.
  Finiteness prevents infinity from converting to zero. On an incomplete
  space the raw event need only be measurable in the completion. For
  measurable representatives use countably many integer or rational
  witnesses. [Rational approximation](../Nilpotent/Ergodic/Sampling.lean#L711)
  preserves shared endpoints on continuous paths. The outer bound thus
  gives the claimed probability bound in the completion.

## Proposition 3

[testingSeries](../Nilpotent/Testing/AbsoluteConvergence.lean#L105)
allows real radii and the full sum. The exceptional set precedes the
varying tests and the origins. The threshold precedes the offset bound
but follows the graded model. Fixing the integral Lyndon model for each
class gives dependence on the class alone. Uniformity over arbitrary
coordinate models does not follow from that quantifier order.

## Verification

The definitions shared by the challenge and the library agree after
removing comments and normalizing whitespace. All four challenge signatures
agree with the solution. Lean 4.36.0 accepted the four solution theorems
against independently written types expanding the averages, exponent
conditions, jumps, rates, limits, preservation and subgroup conditions.
I inspected the flow structure separately.

The [axiom check](../scripts/CheckAxioms.lean) passed for 14,569 exported
declarations in 89 modules. Each main theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`. These checks used the
existing compiled library. The audit did not include a clean rebuild,
kernel replay or Palomar comparison.
