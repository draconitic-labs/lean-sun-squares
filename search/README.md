# A finite check through ten billion

For $0\le n\le10^{10}$ there is a representation by nonnegative integers with

$$
n=x^2+y^2+z^2+w^2,\qquad s^2=x^4+1680y^3z .
$$

This is a computational result. [OEIS A280831](https://oeis.org/A280831) records the conjecture and a check through $10^8$ by Qing-Hu Hou.

## Reproduce

From the project root, with Bash, GCC supporting C++20 and 128-bit integers, Python 3 and GNU coreutils, run

~~~sh
bash search/run.sh small
bash search/run.sh full
~~~

The full run takes several minutes on one CPU core. Allow 600 MB of memory and 250 MB of disk space. Outputs go in `search/work/`. Both commands compare complete lists and histograms to a direct enumeration for upper limits 39, 250, 2,513, 50,000, 165,413 and 300,000. The full run also compares the large witness file by SHA-256 and the histogram byte for byte.

## Reduction

Use $y=0$ wherever three squares suffice. By [Legendre’s three-square theorem](https://www.math.ksu.edu/~cochrane/m706/m706s19/m706s19notes.pdf#page=122) the remaining integers are $4^a(8b+7)$. Doubling all coordinates multiplies the sum by four and the quartic by sixteen. Thus we need only $n\equiv7\pmod8$. Modulo eight, three coordinates must be odd and the fourth must be $2\bmod4$. In particular, all are positive.

## Certificate

Each line of `list10000000000` gives five decimal integers `q x y z s`. [check.cpp](check.cpp) reads the rows in order, checks all bounds and both identities

$$
q=x^2+y^2+z^2,\qquad s^2=x^4+1680y^3z ,
$$

then keeps each distinct $q$ once. It suffices to supply a subset of the possible triples.

* When $q\equiv3\pmod8$, try $w=2,6,10,\ldots$.
* When $q\equiv6\pmod8$, try $w=1,3,5,\ldots$.

In either case $\lfloor q/8\rfloor+\lfloor w^2/8\rfloor=(q+w^2-7)/8$. For each successive block of $2^{18}$ indices, binary searches delimit the subarray of bases contributing at each $w$. The checker increments a 32-bit counter at each translated index, checks the number of increments against the histogram and exits with an error if any index has count zero. The largest possible $w$ is 100,000.

| Quantity | Count |
| --- | ---: |
| Ordered triples in the certificate | 4,957,018 |
| Distinct bases $q$ | 4,830,895 |
| Integers $n\equiv7\pmod8$ | 1,250,000,000 |
| Distinct pairs $(n,w)$ certified | 141,442,028,137 |
| Uncovered integers | 0 |

The columns in [histogram.txt](histogram.txt) give the number of certified $w$ values, how many integers have that count and the last such integer. A zero in the last column indicates an empty class. There are 39 integers with one certified choice, 73 with two and 256 with three. Every $n\equiv7\pmod8$ above 44,812,383 through the bound has at least four distinct choices of $w$.

## Generating the list

[sun.cpp](sun.cpp) fixes $y$ and sets $h=s-x^2$. For each $x$, the necessary equation is

$$
h(2x^2+h)=1680y^3z .
$$

To generate candidates cheaply, take a divisor $m$ of $1680y^3$. Group $x$ by divisibility conditions $d\mid x$ and choose $g$ with $g^2\mid m$ and $g\mid d^2$. Put $M=m/g^2$. For each square root $R$ of unity modulo $M$, scan the congruence

$$
h/g\equiv(R-1)(d^2/g)j^2\pmod M,\qquad x=dj .
$$

Its second difference in $j$ is constant. Test positive candidates up to the bound from $h^2\le1680y^3\lfloor\sqrt n\rfloor$, recover $z$ by exact division, and filter by the sum and its residue. The independent positive check uses none of these congruences.
