# Short intervals for Sun’s four-square condition

Fix a positive modulus $m$, a residue $r$, and integers $K\ge1$ and $L\ge0$.
**Every sufficiently large interval $(X,X+cX^{1/4}]$ contains a single integer $N\equiv r\pmod m$ with at least $K$ distinct representations**

$$
N=x^2+y^2+z^2+w^2,\qquad x^4+1680y^3z=s^2,\qquad L < w < x < y < z .
$$

The coordinates are integers. The first coordinates $x$ distinguish the representations. The constant and the threshold may depend on the four fixed parameters.

[Sun.short_intervals](Sun/Short.lean) proves this in Lean with $K=k+1$, natural $X$, and $(N-X)^4\le CX$. A [second theorem](Sun/Many.lean) gives arbitrarily many representations at one integer in each progression with the order $L<x<y<w<z$.

[Zhi-Wei Sun’s conjecture](https://oeis.org/A280831) asks for at least one representation of **every specified** nonnegative integer with no ordering condition. That question remains open here. The [finite computation](search/README.md) verifies the conjecture through $10^{10}$ with a separate integer checker.

## Proof

### A seed in every progression

Choose $z=b(x^2+420by^3)$. Then

$$
x^4+1680y^3z=(x^2+840by^3)^2 .
$$

Write $Q=x^2+y^2+z^2+w^2$. Suppose first that $4\nmid r$.

* [Odd prime powers](Sun/Odd.lean). Take $b=0$. Starting with $a^2+d^2\equiv-1$ modulo an odd prime, lift from an odd modulus $h$ to $h^2$ by multiplying both coordinates by $1+(h+1)(a^2+d^2+1)/2$. With this pair modulo any odd prime power, write $r=((r+1)/2)^2-((r-1)/2)^2$ and use the pair to replace the negative square by two positive-sign squares.
* [Powers of two](Sun/Two.lean). With $x=1$, the choices $(y,w,b)=(0,0,0),(1,0,0),(1,1,0),(0,2,0),(1,2,0),(1,2,1)$ give residues $1,2,3,5,6,7$ modulo eight. For odd $x$ and $j\ge3$, adding $2^{j-1}$ to $x$ increases $Q$ by $2^j$ modulo $2^{j+1}$.
* [Combination](Sun/Residues.lean). Apply the Chinese remainder theorem to the four parameters separately. Increasing the parameters by multiples of $m$ gives $0<x<y<w<z$. In general use the positive representative $r+m$, remove powers of four first, then restore them by doubling all four coordinates once per factor. The quartic scales by 16.

### A common multiplier

Put $q=x^2+y^2+z^2$ for a seed with $q+w^2\equiv r\pmod m$. Prepare $K$ pairs $(a_i,b_i)$ with

$$
qa_i^2+b_i^2=T,\qquad T\equiv1\pmod m,\qquad qa_i<b_i<(q+2)a_i .
$$

Start with $(m,qm+1)$. To increase the number of pairs, choose $M\equiv1\pmod m$ sufficiently large. The two choices

$$
(Ma_i\pm mb_i,\ Mb_i\mp mqa_i)
$$

multiply every value by $M^2+qm^2\equiv1\pmod m$. Both slopes stay inside the open interval. The new first coordinates lie within $mT$ of $Ma_i$, so distinct old first coordinates give disjoint ranges. Use one sign for all pairs and the other sign once more for the first pair. [Sun.extend](Sun/Rotate.lean) gives explicit inequalities. Distinct $a_i$ imply distinct $b_i$.

### A short interval

Take $U\equiv1$ and $V\equiv w$ modulo $m$. For $2TV<U$, put

$$
u_i=b_iU-a_iV,\quad v_i=qa_iU+b_iV .
$$

Then $U\le v_i<u_i$, and the $u_i$ are distinct. Each tuple $(xu_i,yu_i,zu_i,v_i)$ gives the same value

$$
N=qu_i^2+v_i^2=T(qU^2+V^2) .
$$

The quartic stays square by homogeneity. The remaining task is to choose $U,V$.

[Sun.approximate](Sun/Intervals.lean) takes the largest admissible $U$ with $TqU^2\le X$. The remainder $D=X-TqU^2$ is smaller than $Tq(2mU+m^2)$. Take the largest nonnegative multiple $v$ of $m$ with $Tv^2\le D$, then set $V=v+m+w$. Thus $V^2=O(U)$ and

$$
0<N-X\le 2T(m+w)V=O(X^{1/4}).
$$

For all sufficiently large $X$, both $U>L$ and $U>2TV$ follow. The Lean proof supplies the constants using only natural-number inequalities.

## Verification

Use Lean and Mathlib 4.36.0. From the repository root run

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker-paranoid --fresh Sun
bash search/run.sh small
~~~

[Audit.lean](Audit.lean) prints the dependencies of the named theorems. The C++20 and Python tests are independent of the Lean proof. [Search instructions](search/README.md) include the full run and witness format.
