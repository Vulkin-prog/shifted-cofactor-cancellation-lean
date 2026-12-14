# Avoiding the normal approximation at equality

Here $0<r<1$, $J(r)=1$, $t=1+r$, and $L=\log\log y$. This is a proof proposal for the critical step in §4 of [the article](https://doi.org/10.5281/zenodo.24578832). The [Lean module](../ShiftedCofactor/Critical.lean) checks the one-sided moment inequality, fourth-moment accumulation under the displayed recurrences and geometric support estimate. The passage to the infinite prime process in this note has no Lean proof in the project.

## A bounded score on a block

Under the independent prime model write
$$
 W_p=(\log t)\mathbf 1_{p\mid uv}-(\log r)\mathbf 1_{p\mid u}.
$$
These scores are bounded, independent and nonnegative. Since $-\log r>0$, replacing $v_p(u)$ by its positive indicator reduces the original score. In particular $B_y\ge\sum_{p\le y}W_p-L$. The two indicator probabilities are $t/p-r/p^2$ and $r/p$. Therefore
$$
 \mathbb E W_p=1/p+O_r(p^{-2}),\qquad
 \operatorname{Var}W_p=\sigma^2/p+O_r(p^{-2})
$$
with $\sigma^2=r(\log t-\log r)^2+(\log t)^2>0$. Boundedness gives a centred fourth moment $O_r(1/p)$.

Use the source cutoffs $L_s=2^{3^s}$, $y_s=\exp(\exp L_s)$. On $(y_{s-1},y_s]$ the sum has mean $L_s-L_{s-1}+O_r(1)$ and variance $V\sim\sigma^2L_s$. The centred fourth moment is at most $3V^2+O_r(L_s)$ by independence and expansion. This is at most $4V^2$ eventually.

For a centred variance-one variable $X$ with fourth moment at most four,
$$
 -16X^4+177X^2+196X-60=(4X-1)(15-4X)(X+2)^2
 \le1696\,\mathbf 1_{X>1/4}.
$$
The left side has expectation at least $53$. This gives probability at least $1/32$ of a gain above $\sqrt V/4$ in the original block. Since $L_{s-1}=L_s^{1/3}$ and earlier scores are nonnegative, such a gain alone ensures $B_{y_s}\ge4\log L_s$ eventually. The second Borel–Cantelli lemma gives infinitely many successes. To recover both conditions of Lemma 4.1 as printed, use the original Chebyshev bound for $\Omega(u)$ followed by the first Borel–Cantelli lemma.

## A smaller support price

For the transfer itself, the count restriction can be dropped. On a winning support at $w$ every active order satisfies
$$
 r^j\le t^{\omega(w)}\, e^{-L_s} L_s^{-4}.
$$
If the set of orders is nonempty, start its geometric sum at the minimum. Hence the bound on a single term costs at most $1/(1-r)$ for the **whole sum**. Combining with the article's logarithmic support bound, Euler estimate and $\rho_r\rho_1$ gives $O_r(L_s^{-4})$ instead of $O_r(L_s^{-3})$ for the measure of this support. More generally a threshold $\beta\log L_s$ works for every fixed $\beta>0$ as the square-root losses are summable along the same lacunary cutoffs.

Retain the first favorable block rule. The selected event is measurable in the prime data already visible at that cutoff, which is required by the fixed-cutoff transfer. Merely knowing that some later block will succeed would not justify that transfer. The local law and analytic transfer are still needed.
