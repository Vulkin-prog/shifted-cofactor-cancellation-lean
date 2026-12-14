# Proof coverage and research log

The [source index](concordance.md) gives page numbers, labels and exact TeX spans for the ten statements in [Zenodo 24578832](https://doi.org/10.5281/zenodo.24578832). The [comparison interface](../Challenge.lean) exposes 75 statements. All proofs used by [Solution](../Solution.lean) are in [the research library](../ShiftedCofactor.lean). The formalization is partial.

## Statement map

| Item | Lean result and boundary |
|---|---|
| Theorem 1.1 | **Open in this project.** The critical root is characterized exactly by `J_strict` and `root_unique`. The uniform analytic estimate, including the full dyad and the critical case, has no complete proof here. |
| Theorem 1.2 | **Proved and extended.** `dyadic_recovery`, `all_windows`, `positive_recovery` and `half_layer` remove both width restrictions and the second threshold. `sparse_recovery` proves vanishing collision probability. `positive_signs` and `sparse_signs` prove both prediction conclusions with the precise optimal limits. |
| Lemma 2.1 | **Open.** The uniform elementary layer estimates `layer_lower` and `left_mass` suffice for Theorem 1.2. They are bounds. The precise fixed-order ratio, full total variation law and range up to two in this lemma require more. |
| Proposition 3.1 | **Partial.** `allocation_moment` proves the entire first-moment identity in logarithmic coordinates, for arbitrary nonnegative cell weights and countable sets. Take $W(w,j)=\rho_r\rho_1 r^j/w$. `allocation_transfer` handles the finite Gram estimate with explicit error. Uniform passage through the arithmetic limit and the square-root support integral remains. |
| Lemma 4.1 | **Partial.** `block_probability`, `kurtosis` and `support_price` are sufficient finite estimates for a different argument. The infinite process and its estimates are explained in [the critical note](critical.md). |
| Corollary 4.2 | **Information inequalities and conditional implication.** `inverse_moment`, `multiplicity`, `list_variational`, `list_information`, `guaranteed_information` and `optimal_lists`. Matrices and posterior families are explicit inputs. The arithmetic limit $R\to0$ rests on Theorem 1.1. |
| Proposition 4.3 | **General finite matrix form with countable messages.** `disclosure`, `top_messages`, `message_entropy`, `message_cost`, `message_decay`, `sharp_message`. The specialized arithmetic limit again requires Theorem 1.1. The [dictionary](side-information.md) describes the substitutions. |
| Lemma 5.1 | **Proved and extended.** `profile_limits` allows any fixed finite prime exclusion, all layer limits in $[0,1)$ and weak comparison in the exceptional event. Upper tails are proved separately on individual dyads in `d_profile` and `m_profile`. |
| Lemma 6.1 | **Proved and extended.** `weighted_count` works uniformly on $0\le z\le3/2$, any subset of $(x/2,2x]$, $x\ge3$, with explicit constant. |
| Lemma 7.1 | **Proved.** `survival_bounds`, `joint_limit`, `natural_shift`, `window_transfer` and `squarefree_windows` prove the conditional formula for every finite set of forbidden primes. `conditional_lower` gives $1/3$ uniformly. `basel_conditional` gives the value with no exclusions. |

## Changes worth carrying into a revision

1. Replace the subcritical rows of the introductory table by an unconditional all-window result throughout $J(r)<1$, retaining the stronger sparse limit. The printed limitations describe the original proof. They are not counterexamples. The [full proof note](recovery-proof.pdf) explains a second way to count allocations. The [summary](two-sided-recovery.md) links the exact commit. The old optimization remains a useful comparison. In Lean, `half_subcritical` and `half_one_sided` separate the two tests at $1/2$ without using decimal approximations.
2. The proof of recovery needs neither a precise Sathe–Selberg asymptotic nor a normal-order theorem. Elementary log-weighted removals, a lower bound from a single large prime, and the weak prime number theorem in Mathlib suffice. The loss at a fixed roughness cutoff tends to zero **relative** to its density. The cutoff is chosen before both dyad bases grow. The positive constant is existential and the elementary numerical bounds are very conservative.
3. At equality a bounded lower score and a polynomial minorant remove the need for Lyapunov's theorem. Geometric summation over orders makes the extra count cap dispensable for transfer. [Details and proof boundary](critical.md).
4. The list and message conclusions admit explicit improvements. The list cost is attained by a cyclic channel. A variational entropy bound for countable messages allows growth below logarithmic scale. The leading factor two is sharp among general matrices. [Details](side-information.md).
5. The source ZIP in the [pinned manifest](source.json) contains two original programs under `checks/`. Both reproduced the two reference files byte for byte in the original Python and library versions. See [the reproduction log](replay.json) and [replay program](../scripts/replay.py). An earlier log entry incorrectly described the ZIP from its TeX-only extraction. The [additional script](../scripts/audit.py) and [results](audit.json) check a separate grid of examples.

## Tests and adversarial checks

* The programme enumerates 247,648 sampled pairs in 84 dyad combinations, including 122,105 ordered rival relations. It recomputes the complete product fibre, the gcd decomposition and the order gap. It stores exact rational joint probabilities for selected layers. Counts over this finite grid have no asymptotic interpretation.
* At $360$ the three layer divisors are $24,36,40$ and only the first two are compatible with $9<m\le15$. Thus the paper's example has two compatible pairs. In `rival` the competitor test deliberately omits the cofactor window. A proof for the smaller search set alone would not prove the stated certificate.
* Additional tests check 128 exact periodic densities, 1,485 allocation cells, 5,148 cyclic channels and 126 phase-moment identities. Numerical roots use decimal bisection as a diagnostic. The Lean threshold test has independent analytic proofs.
* The lower bound uses the difference between the eligible rough mass and the rival mass, so no independence between uniqueness and squarefreeness is assumed. Small $k$, repeated prime factors, ties between residuals, nonintegral endpoints and a fixed lower endpoint are all covered.

## Next mathematical dependencies

For the ordered layer one needs the local asymptotic at fixed scaled endpoints and finitely many prime exclusions. The local law transfers the finite Gram bound and controls discarded tails. A pointwise divisor-sum upper bound of the right exponential size still loses the normalization and cannot stand in for that law. For the signed input one needs estimates for distinct affine forms in each fixed residue class with harmonic averaging over arbitrary widening intervals. Ordinary intervals can feed this step via partial summation, with additional square exclusions for Möbius. Neither dependency is installed as an axiom.

[Related work](related-work.md) records the sources consulted and what they do and do not supply. This is a progress report for the author. The original manuscript has not been replaced, a final counter-review remains due, and the project is not marked ready for submission.
