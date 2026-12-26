# More than 9.0830965892ⁿ triangulations of planar point sets

For every sufficiently large integer $n$, there exists a set $P$ of $n$ points in the real plane, no three collinear, with

$$
\operatorname{tr}(P) > (9.0830965892)^n.
$$

Here $\operatorname{tr}(P)$ counts the inclusion-maximal crossing-free straight-line graphs on that fixed set. The proof also gives a strict lower bound on the growth constant in [problem 111a](https://github.com/teorth/optimizationproblems/blob/ce3f5bfc89f32f8264a8f468eabc867f92e5a777/constants/111a.md),

$$
C_{111}=\limsup_{n\to\infty}\left(\max_{|P|=n}\operatorname{tr}(P)\right)^{1/n}>9.0830965892,
$$

where the maximum ranges over sets in general position.

[Independent statement](Challenge.lean) · [Lean proof](Solution.lean) · [Proof guide](notes/proof.md) · [中文核对页](notes/核对.md) · [Metadata](formalization.yaml)

## What the two theorems say

* `Triangulations.lower_bound` takes the limsup in the extended nonnegative reals. This allows for infinity and avoids assuming any exponential upper bound. The separate real-valued corollary `Koch.c111_real` assumes eventual boundedness of the roots.
* `Triangulations.constructions` gives the all-sizes claim directly. It compares $90830965892^n$ with $10000000000^n\operatorname{tr}(P)$ in the natural numbers. The proof gives no explicit starting size.

Both comparison targets are unconditional. Placements are injective functions on $n$ labels. Labels identify the vertices on a fixed placement. Each undirected edge is stored with its smaller endpoint first, and distinct edges must have disjoint relative interiors. The maximum is attained since admissible placements exist and there are only finitely many possible edge sets. The value of the root at size zero has no effect on either result.

## How the proof works

Start with a segment. Reflect two copies of the chain, glue their endpoints and shear the second copy upward. At nine points the example has 424 triangulations, five fewer than a convex nonagon. One more iteration gives 975,419,632 triangulations on 17 points, over 100 times the count in convex position. The [small examples](evidence/geometry.log) were enumerated separately in Python.

The Lean proof constructs the coordinates, characterizes crossings and injects compatible trees into maximal plane graphs. To count the trees, record the number of visible pieces in a polynomial and substitute $X=1+t$. One join sends indices $i,j$ to $i+j$. The other gives one copy of each index from $|i-j|$ through $i+j$. Both rules preserve an order defined by increasing concave tests with a boundary condition at zero.

[Replay.lean](Koch/Replay.lean) uses that order to certify conservative rounding through 46 levels. It checks two alternating paths of rows starting from a single edge. The terminal lower bound on the product of the two masses satisfies

$$
50\,860\,359\cdot 2^{223\,996\,676\,172\,541}
>\left(\frac{90\,830\,965\,892}{10\,000\,000\,000}\right)^{2^{46}}.
$$

The [growth argument](Koch/Envelope.lean) transfers this finite estimate to the limiting rate of the tree counts. The [geometric construction](Koch/Construction.lean) gives the result along a subsequence. [Supermultiplicativity](Koch/Amplify.lean) fills the remaining sizes.

## Checking the result

Use Elan with the committed Lean 4.36.0 toolchain and Mathlib revision. From the repository root run

```sh
lake exe cache get
lake build Challenge Solution
lake env lean Audit.lean
lake comparator
```

The cache command is optional with cached dependencies. Comparator requires its sandbox to be available. The two `sorry` placeholders in the independent Challenge specify the targets. The solution never imports Challenge. Its [axiom report](evidence/axioms.log) lists only `propext`, `Quot.sound` and `Classical.choice`. The numerical steps use `decide +kernel`. A local build with dependencies cached used about 7.5 GiB peak resident memory for the largest process. Allow additional memory for the operating system and for other checkers.

The following optional checks run separately. The Python scripts require only the standard library. The first reproduces the schedule and terminal bound, the second checks crossings and small counts. Neither supplies input to Lean.

```sh
python3 -I -S scripts/lower.py
python3 -I -S scripts/geometry.py
bash scripts/verify-comparator.sh nanoda
bash scripts/verify-comparator.sh con-ron
```

## Sources and authorship

* [Daniel Rutschmann and Manuel Wettstein, *Chains, Koch Chains, and Point Sets with many Triangulations*](https://arxiv.org/abs/2203.07584v4), [JACM 2023](https://doi.org/10.1145/3585535). The construction, visible-edge enumeration and generating functions come from this paper. Lemma 39 also leads to the interval product by changing variables. Here the product follows directly from path counting. The lower bound needs only an injection into triangulations.
* [Nakul Tiruviluamala, *Zero-float monotone lower bound*](https://github.com/theslyprofessor/opt-certs-2026-12/tree/2c23ad9e8aaf3cea253842fe8b0950d6d6e2f8d3/C_111a_lb_v1). The linked problem snapshot lists $9.0830965$ with an asterisk and reports $9.083096506$ in the comment. This earlier Python verifier informed the use of convolution, coarsening and directed rounding.
* This repository contains the Lean development, including the geometric realization, tree injection, comparison order and the full 46-level computation. It uses no earlier Lean formalization of this result. The exact optimum, priority and novelty remain open here. No independent human review or endorsement by the cited authors is claimed.

Zichao Wei is the author and responsible maintainer. He set the research goal, requested a parallel investigation of public problems and chose the 46-level version for release. OpenAI Codex (GPT-6) and its agents selected problem 111a, studied the sources, developed the argument and certificate, wrote the proofs and scripts, ran mechanical checks and prepared the documentation. The repository is released under the [MIT License](LICENSE).
