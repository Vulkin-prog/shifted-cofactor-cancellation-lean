# A proved two-point input for the shifted cofactor

This optional component proves the cancellation used in §2.1 of [the paper](https://doi.org/10.5281/zenodo.24578832) and applies it to the finite family in Proposition 3.1. It builds on OpenAI's [ordinary two-point theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/final.pdf), family 007, including its formal proof. The application uses the qualitative affine theorem. It needs no uniform rate in the slopes.

## What the quantifiers give

Let $f$ be Liouville or Möbius, let $g$ be any fixed multiplicative function of modulus at most one and fix positive integer slopes $a,c$ and nonnegative integer intercepts $b,d$ with $ad\ne cb$. For each fixed residue class $r$ modulo $q>0$ we prove

$$
\frac1{\log(V/U)}
\sum_{\substack{U<n\le V\\n\equiv r\bmod q}}\frac{f(an+b)g(cn+d)}n
\longrightarrow 0.
$$

Here $1\le U\le V$ eventually and $\log(V/U)\to\infty$. The lower endpoint may remain one. The denominator is the whole logarithmic length. The residue class may be zero or non-reduced.

* [Dilation](Dilation.lean.in) derives the uniform distance condition for Liouville from a proved bound in the imported library. Möbius agrees on primes. Its boundedness and multiplicativity are checked separately. This gives the ordinary estimate for both signs.
* [Residue](Residue.lean.in) and [LogTransfer](LogTransfer.lean.in) restrict a prefix sum to a progression and prove the required Abel summation estimate. In particular, an ordinary bound $\varepsilon N+C$ costs at most $\varepsilon$ times the harmonic mass plus $2(\varepsilon+C)$.
* [DilationLaw](DilationLaw.lean.in) proves `log_affine` and `shifted_sign`. For the latter take $d=b>0$, $a\ne c$ and the same real sign on both forms. The determinant after progression substitution is $qb(a-c)$.
* [SignGram](SignGram.lean.in) proves `pair_zero` and `uniform_sign_bank` by combining this limit with [the finite Gram bound](../../ShiftedCofactor/Gram.lean).

More precisely, fix a finite set $J$ of positive slopes, a positive shift $b$, a modulus and a set of accepted residues. Write $S$ for the surviving integers in the current window, $w_n=1/(n\log(V/U))$ and $M=\sum_{n\in S}w_n$. For each $\varepsilon>0$, eventually

$$
\left|\sum_{n\in S} w_n y_n \sum_{a\in A}x_a f(an+b)\right|^2
 \le M |A| (M+|A|\varepsilon).
$$

The threshold works simultaneously for every $A\subseteq J$ and all complex coefficients $x,y$ of modulus at most one. The selected subset, the coefficients and the common test may change at every window. Allowing $J$ or the modulus to grow would require a separate estimate. The fixed-order layer law and the limiting support integral in Proposition 3.1 remain outside this argument.

## Rebuild and verify

Use Git, Python 3.10 or later, the pinned project dependencies and Lean 4.37.0-rc2. From the repository root run

```sh
lake build ShiftedCofactor
lake env python3 scripts/two_point/build.py --jobs 2
lake env python3 scripts/two_point/bridge.py --fresh
```

The first Python command fetches a sparse checkout of [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) under `.lake/two-point`. To work offline after preparing the Lean dependencies, supply `--checkout path/to/openai-math` with the same revision and files. Use `--prepare-only` to inspect the source transformations without compiling. The complete rebuild and kernel replay are substantial. The compiled upstream modules alone used about 450 MiB locally. The rebuild supports a single worker.

[The manifest](port.json) records the input and transformed SHA-256 for every file, calculated on the UTF-8 text with LF line endings. [The builder](build.py) adds module headers, public imports, options and declaration visibility. It applies the recorded line edits to the resulting text, verifies the output digests and recompiles in import order. The builder reads 1,539 OAI files and 21 new-file hunks in the two upstream patches. No external setup script is executed. The five application sources are Lean files with a final `.in` suffix so that a build of the main comparison never accidentally imports the optional library.

[The second command](bridge.py) compiles the application at trust level zero, audits the axiom dependencies of ten named results and, with `--fresh`, replays the import closure of `SignGram` using `leanchecker`. Inspect `.lake/two-point/bridge.json` and compare it with the [saved report](../../docs/two-point.json). These checks are separate from the six-checker comparison on the 75 main statements. Neither check constitutes Palomar registration.

## Attribution

OpenAI's [source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/FinalMain.lean) is distributed under [Apache-2.0](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/LICENSE). The pinned release supplies the selected auxiliary files with the [PrimeNumberTheoremAnd patch](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/patches/PrimeNumberTheoremAnd-lean4341.patch) and [StrongPNT patch](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/patches/StrongPNT-lean4341.patch). The corresponding original projects are [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/c39a751132c88b6e8080b74c74023fd95b3d8be0) and [StrongPNT](https://github.com/math-inc/strongpnt/tree/2f5835c322314f55f1026ec2f139d704b7c45c69). The builder uses only files from the pinned OpenAI release. This repository distributes the adaptation recipe and the new applications. The original authors' credits in the sources are retained.
