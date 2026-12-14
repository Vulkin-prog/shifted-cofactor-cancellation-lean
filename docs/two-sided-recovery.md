# Recovery on independent dyads and all widening windows

[Read the eight-page proof](recovery-proof.pdf) · [LaTeX source](recovery-proof.tex) · [Lean statement](../ShiftedCofactor/Recovery.lean) · [Coverage and limits](findings.md)

For any fixed integer $b\ge1$ and $0<r<1$ with $J(r)=(1+r)\log(1+r)-r\log r<1$, there exist $\epsilon,\delta>0$ and $R>1$ such that
$$
 \mathbb P\{A_k(dm)=1,\ m+b\text{ squarefree}\}\ \ge\ \delta
$$
whenever $D\ge R$, $1\le k\le(r+\epsilon)\log\log D$ and either $m$ lies in $(A,2A]$ with $A\ge R$ or $1\le U<V$ with $\log(V/U)\ge R$. The law is independent harmonic sampling in the specified sets, with $D<d\le2D$ and $\Omega(d)=k$. The layer is nonempty. $A_k$ counts *all* layer divisors of the product, including any whose quotient lies outside the sampling interval.

Thus the upper subcritical range of Theorem 1.2 in [the Zenodo edition](https://doi.org/10.5281/zenodo.24578832) has the same positive recovery guarantee on every widening window. This settles the specific $r=1/2$ question at the end of §7. The proof also covers oscillating ratios bounded away from the critical value on the low side. At ratio zero a separate argument gives the stronger limit in the article.

## Why two counts help

For a rival write $d=xu$, $m=yv$ with $x/2<y<2x$ and $\Omega(x)=\Omega(y)$. Keeping the path $u,x,y,v$ intact when removing three primes saves both dyadic logarithms. If $\log u,\log v$ are small compared with $\log x$, switch the count from the exchanged divisors $x,y$ to the residual pair $u,v$. Its forced imbalance $\Omega(v)-\Omega(u)=\Omega(m)-k$ supplies a gain at precisely the scales where the first count would lose too much. The two exponents agree at zero slack. The layer normalization and profile tails come from elementary coefficient estimates and the prime number theorem already in Mathlib.

The formal statement and proof are pinned at [313fec2](https://github.com/Vulkin-prog/shifted-cofactor-cancellation-lean/tree/313fec2dec1d49c636187b6e8ac2271d6eeb2bcc). The note is an explanation for review, prepared by OpenAI Codex (GPT-6). It leaves the Zenodo manuscript unchanged. It contains no claim about the critical endpoint, the analytic direction of Theorem 1.1, or priority beyond the question asked in the cited edition.

## Rebuild the note

From `docs`, run `pdflatex -halt-on-error recovery-proof.tex` twice. The last line of each page links to the proof files at the pinned commit. The statements for the two sign labels and the sparse limit are in [Signs](../ShiftedCofactor/Signs.lean).
