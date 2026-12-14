# What extra information can buy

These deductions use the same product law as §§3–4 of [Pouly's paper](https://doi.org/10.5281/zenodo.24578832). They apply to a general finite complex matrix. The arithmetic assertion that its unassisted norm tends to zero in the cancellation range remains open in this project.

## Dictionary

Rows are products $n$, columns are divisors $d$. On admissible pairs with $m=n/d$ take $w_{nd}=1/(n H W)$, and take zero off that support. Write $Y_{nd}=w_{nd}g(m)f(m+b)$ on the support and zero elsewhere, and $\pi_n=\sum_d w_{nd}$. A bound $R$ for the norm in (1), for fixed $f,g$, is exactly the universal bound `cutBound`. The list application takes $f=\lambda$, $g=1$. We keep the class of bounded row and column multipliers complex. A countable message can be indexed by natural numbers, with unused messages assigned probability zero.

[Moment computations](../ShiftedCofactor/Moments.lean) and [choice of phases](../ShiftedCofactor/PhaseChoice.lean) give
$$
 \sum_n\left(\sum_d|Y_{nd}|^2\right)^{1/2}\le \sqrt2 R .
$$
For independent uniform fourth roots and a linear combination $S$ of coefficients $v_i$, the second and fourth moments are $A$ and $2A^2-\sum_i|v_i|^4$ with $A=\sum_i|v_i|^2$. Applying $x(x+2z)(x-z)^2\ge0$ at $x=|S|$, $z=\sqrt{2A}$ gives $\mathbb E|S|\ge\sqrt{A/2}$. Average the **sum** over rows before choosing a single vector of phases, since a column may occur on many rows.

## A sharper list bound

The row estimate gives $\mathbb E[M(N)^{-1/2}]\le\sqrt2R$ and $\delta_s\le\sqrt{2s}R$. In particular $\mathbb P(M(N)\le s)\le\sqrt{2s}R$. This allows $s$ to increase when $sR^2\to0$.

Index the positive-probability observations $(N,Z)$ by $k$. Use their probabilities $q_k$, their posterior distributions $r_k$ on the original fibres $B_k$ and the selected sublists $A_k$. This is the input to [`listExperiment`](../ShiftedCofactor/Lists.lean). Its information cost is the expected divergence from the uniform prior on the fibre. For success probability $P$, conditional mutual information $I$ and any $\alpha\ge1$,
$$
 P\log\alpha \le I+\log(1+(\alpha-1)\delta_s).
$$
This follows by weighting the list by $\alpha$, all other positions by one, and applying the logarithmic tangent bound to the normalizer. Taking $\alpha=1/\delta_s$ improves the additive $\log 2$ in Corollary 4.2 to $\log(2-\delta_s)$. The underlying variational inequality belongs to the usual relative-entropy method. The gain is relative to the stated bound.

For guaranteed success, [the lower bound](../ShiftedCofactor/Lists.lean) is the expectation of $\log(M/\min(s,M))$. [A cyclic channel](../ShiftedCofactor/Balanced.lean) realizes it with $M$ equiprobable report indices on each fibre. Place the fibre around a cycle and choose uniformly among the $\min(s,M)$ consecutive lists containing the truth. Every report has uniform posterior on its list. The paper uses the full collection of subsets. The cyclic construction reduces the channel alphabet and keeps the cost.

## Countable messages from the divisor

Let $K_{dj}$ be the probability of message $j$ given $d$. For $|a_d|\le1$ put
$$
 c_{nj}=\left|\sum_d a_d Y_{nd}K_{dj}\right|,\quad
 p_{nj}=\sum_d w_{nd} K_{dj},\quad B=\sum_{n,j}c_{nj}.
$$
Then $0\le c_{nj}\le p_{nj}\le\pi_n$. A test on row and message has value at most $B$. The message matrix inherits the norm bound $R$ since an average of phases on each column has modulus at most one. The [row estimate for messages](../ShiftedCofactor/Message.lean) implies
$$
 \sum_{n,j} c_{nj}\sqrt{p_{nj}/\pi_n}
 \ \le\ \sum_n \Big(\sum_j c_{nj}^2\Big)^{1/2}\le\sqrt2 R,
$$
with zero-mass rows contributing zero. All estimates first hold on arbitrary finite message truncations. Selecting at most $L$ entries on each row also gives Proposition 4.3 with the mass of the omitted entries as the remainder. This works for any such selection.

For $t>0$ use $\log u\le u-1$ with $u=t\sqrt{p_{nj}/\pi_n}$ on positive cells. Multiply by $2c_{nj}$, then bound $c_{nj}\log(\pi_n/p_{nj})$ by $p_{nj}\log(\pi_n/p_{nj})$. Summing yields the [entropy estimate](../ShiftedCofactor/Entropy.lean)
$$
 2(1+\log t)B\le H(Z\mid N)+2t\sqrt2 R .
$$
For $B,R>0$ choose $t=B/(\sqrt2 R)$. Consequently
$$
 H(Z\mid N)\ \ge\ 2B\log\!\frac{B}{\sqrt2 R}.
$$
In particular $H(Z\mid N)=o(\log(1/R))$ suffices for cancellation as $R\to0$. At $R=0$ the finite row bound already forces $B=0$. No ordering of an infinite list or entropy continuity assertion is required.

For the general matrix class, [the leading factor two is optimal](../ShiftedCofactor/SharpMessage.lean). Take the $m$ by $m$ Fourier matrix divided by $m^2$, uniform joint weights, and report the column. Plancherel gives an admissible $R=1/\sqrt m$, while $B=1$ and $H=\log m$. No larger leading coefficient can hold with a fixed constant inside the logarithm for every $m$. The Fourier example makes no sharpness assertion for divisor incidences.
