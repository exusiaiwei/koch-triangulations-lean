# How the certificate reaches the geometric problem

The proof in [Koch.lean](../Koch.lean) connects two kinds of finite objects. A tree specifies straight chords on a set of points. A polynomial counts forests of those trees, grouped by the number of roots. This guide follows the proof dependencies, starting with the geometry.

## 1. Which chords cross?

Number a chain with $m$ edges by $0,\ldots,m$. At the next level reflect two copies. They share vertex $m$, and the second copy is sheared upward by a sufficiently large amount. More explicitly, given heights $y_i$, take $x_i=i$ and use the heights

$$
y'_i=
\begin{cases}
-y_i & i\le m,\\
-y_m-y_{i-m}+y_0+H(i-m)&i\ge m .
\end{cases}
$$

For $i<j<k$ in one block, the signed area changes sign. For $i<m<k$ the area is affine in $H$ with positive coefficient, either $(j-i)(k-m)$ or $(m-i)(k-j)$. There are finitely many constraints, so a common $H$ exists. Induction proves general position and the stronger fact that the sign for each triple depends only on the two outer indices. This sign is the side of the chord. The side assigned to a unit edge never matters.

Two distinct segments intersect in their relative interiors exactly when their endpoint indices interleave and their sides agree. For nested intervals the inner endpoints lie on the same side of the outer line. For interleaving indices compare the affine heights on the common horizontal interval. The signs at its ends are opposite precisely in the same-side case.

See [Color](../Koch/Color.lean), [Geometry](../Koch/Geometry.lean) and [Realized](../Koch/Realized.lean). The actual graph predicates use disjoint open segments in $\mathbb R^2$, as specified in [Bridge](../Koch/Bridge.lean).

## 2. Why a tree count is a lower bound

A leaf denotes a unit edge. Each internal node spans an interval and contributes the straight chord joining its endpoints. A tree fits a side if every internal chord is on that side. The intervals in a tree are nested or disjoint up to endpoints.

At level $s+1$ take one upper tree on the full chain and two lower trees, one on each half. The latter are copies of upper trees at level $s$ because the sign in each half flips. No required edges cross. Any such finite drawing extends to a maximal one by selecting a superset of maximum cardinality.

This extension introduces no overcounting. For two trees on the same interval $[x,y]$, distinct root splits $i<j$ force the interleaving chords $(i,y)$ and $(x,j)$. No planar graph can contain both. Equal splits reduce the comparison to the two subtrees. Thus a completed triangulation determines all three trees. See [Maximal](../Koch/Maximal.lean).

## 3. Count partial forests at the join

A forest is a list of consecutive trees. Its roots are the visible pieces. Concatenation is always possible at a join. On the convex side we can additionally merge the two adjacent roots, then keep merging the new root with its left or right neighbor. We can stop after any number of steps. Every new chord spans the common boundary, so all these merges are allowed.

For input lengths $a,b$ the outcome with no merge has $a+b$ roots. After the first merge, $i$ additional left merges and $j$ right merges give $a+b-1-i-j$ roots in $\binom{i+j}{i}$ ways. The resulting polynomial is

$$
X^{a+b}+\sum_{0\le i<a,\ 0\le j<b}
\binom{i+j}{i}X^{a+b-1-i-j}.
$$

Uniqueness is important. Whenever a merge has occurred, exactly one root strictly straddles the boundary. Splitting it undoes the last move. Repeating this recovers the initial forest pair, and at each stage it distinguishes the two possible continuations. [Undo](../Koch/Undo.lean), [Grow](../Koch/Grow.lean), [Combine](../Koch/Combine.lean) and [Counts](../Koch/Counts.lean) establish the disjoint unions behind the formula. Existence of these forests suffices. No converse classification of arbitrary triangulations is required.

## 4. A change of basis and the limit

Substitute $X=1+t$. Concatenation remains ordinary multiplication. In the new coordinates the convex operation becomes

$$
t^i\star t^j=\sum_{r=|i-j|}^{i+j}t^r .
$$

Indeed if $F(i,j)=t^i\star t^j$, then $F(i+1,j+1)=F(i,j)+t^{i+j+1}+t^{i+j+2}$. Expanding both inputs $(1+t)^{a+1}$ and $(1+t)^{b+1}$ now gives the same recursion and boundary values as the path count above. [Fusion](../Koch/Fusion.lean) proves this for all lengths against arbitrary natural-valued test functions. [Profiles](../Koch/Profiles.lean) lifts it to the full recursive construction.

Write $P_s,Q_s$ for the two polynomials. Both start at $1+t$, and the update is $(Q_s\star Q_s,P_s^2)$. Put $M(A)=\sum a_i$ and $W(A)=\sum(2i+1)a_i$. In one step the product $Z_s=M(P_s)M(Q_s)$ grows at least by squaring. A companion upper quantity
$Y_s=4M(P_s)^2 M(Q_s) W(P_s) W(Q_s)^2$
grows at most by squaring. The ratio $Y_s/Z_s^3$ is at most $2^{3s+8}$. Consequently $Z_s^{1/2^s}$ and $Y_s^{1/(3\cdot 2^s)}$ bracket a common limit $\kappa$.

The full tree count $T_s$ used in the injection satisfies

$$
T_s\le Z_s\le 2^{12s+3} T_s.
$$

For the second inequality retain a large diagonal entry in the one-root convex sum. The maximal binomial coefficient of order $2i$ is at least $4^i/(2i+1)$. The resulting loss is polynomial in the chain length. [Envelope](../Koch/Envelope.lean) proves the inequalities and convergence, including the normalization by $2^s+1$ vertices. [Construction](../Koch/Construction.lean) yields $\kappa\le C_{111}$.

## 5. A finite, kernel-checked calculation

The rows can be rounded down in a stronger sense than deleting coefficients. Compare two rows under every increasing concave natural-valued test $g$ on the integers with $g(1)\le 3g(0)$. Both products preserve this order separately. The extra condition handles the change in the lower endpoint at $i=j$ for the interval product. Without it, $g(i)=i$ and $j=1$ give test values $1,3,6$, which fail concavity.

On the grid of spacing $d$, spread the mass of each intervening integer linearly between the bracketing grid vertices. This lowers the value of every concave test. The restriction of a test to a grid needs only concavity for this operation. The stronger boundary condition is applied on the original integer lattice when propagating the product order. See [Order](../Koch/Order.lean) and [Thin](../Koch/Thin.lean).

For an input row $a$, form its ordinary convolution $S$ and its gap polynomial $D$ with coefficients $D_k=\sum_{|i-j|=k} a_i a_j$. Let $Y$ be **twice** the projected row of the interval product, and evaluate all three polynomials at $B=2^{128}$. Summing a finite geometric progression gives

$$
(B-1)\big(Y(B)+(d-1)(D(B)+S(B))\big)+2dD(B)=2dB S(B).
$$

The checker bounds the total mass on both sides of the underlying coefficient identity by a number strictly below $B$. Uniqueness of radix digits then certifies the whole row. It obtains $D(B)$ from the high digits of a product with the reversed input. [Packing](../Koch/Packing.lean), [Products](../Koch/Products.lean) and [Fast](../Koch/Fast.lean) justify this step.

Each row at level $s+1$ depends on only one row at level $s$. In an even number of steps the upper and lower dependency paths have the same respective endpoints as at the start. In [Replay.lean](../Koch/Replay.lean) each path is verified separately. At every step the unused row is checked with a zero-length prefix, a valid lower approximation. This changes neither of the coefficients needed by the selected path. Recombination uses the two separate proofs at a common final grid spacing $2^{29}$.

The 46-level check keeps unit spacing through level 17 and a precision schedule of $\max(12,54-s)$ bits. The two terminal rows of mantissas in increasing index order are

$$
(488,1946,2053,964,181,11),\qquad (182,2084,4079,2258,392,18).
$$

Their binary exponents are $107811902346628$ and $116184773825913$. Hence the product of masses gives

$$
Z_{46}\ge 50860359\cdot 2^{223996676172541}
> (90830965892/10^{10})^{2^{46}}.
$$

The [proposal generator](../scripts/lower.py) chooses a common right shift for each row and trims trailing zeroes. Lean checks the shifts, retained prefixes and exponents at each step. The final comparison uses a dyadic upper bound after each squaring. Cancelling common exponents avoids materializing astronomically long integers. See [Replay](../Koch/Replay.lean), [Finish](../Koch/Finish.lean) and [Power](../Koch/Power.lean). Since $Z_{46}^{1/2^{46}}$ is a lower bound for the limiting rate, the strict comparison transfers to the limsup.

## 6. Fill the missing sizes

Two arbitrary finite sets in general position can be separated horizontally by a translation that avoids every new collinear triple. For example, choose a direction not parallel to any edge within either set. Each mixed triple then excludes at most one translation distance. Complete the union of two independent triangulations to a maximal graph. Its restrictions to the two sets recover the inputs by maximality. Thus $a_{m+n}\ge a_m a_n$ for $a_n=\operatorname{tr}_{\max}(n)$.

Choose a fixed $m$ such that $a_m>x^m$ for $x=9.0830965892$. For $n=km+r$, $0\le r<m$, the ratio $x^n/a_n$ is bounded above by $(x^m/a_m)^k(1+x)^m$. This tends to zero uniformly in $r$. See [Separate](../Koch/Separate.lean), [Multiply](../Koch/Multiply.lean), [AllSizes](../Koch/AllSizes.lean) and [Amplify](../Koch/Amplify.lean).
