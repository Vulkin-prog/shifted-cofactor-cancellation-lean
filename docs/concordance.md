# Source concordance

Brice Pouly, [Shifted-cofactor cancellation and a multiplicity threshold for product representations](https://doi.org/10.5281/zenodo.24578832). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 10 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `Shifted_Cofactor_Cancellation.pdf`


### `Shifted_Cofactor_Cancellation_sources/sections/01-introduction.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 1.1 | 2 | 31–34 | `Cancellation threshold` |
| Theorem 1.2 | 2 | 43–64 | `Recovery below the threshold` |

### `Shifted_Cofactor_Cancellation_sources/sections/02-inputs.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 2.1 | 5 | 38–50 | `Local law` |

### `Shifted_Cofactor_Cancellation_sources/sections/03-transfer.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 3.1 | 6 | 13–21 | `Finite-cutoff transfer` |

### `Shifted_Cofactor_Cancellation_sources/sections/04-cancellation.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 4.1 | 8 | 45–50 | `Favorable cutoffs` |
| Corollary 4.2 | 9 | 91–97 | `Lists of candidate cofactors` |
| Proposition 4.3 | 10 | 111–119 | `A message from the divisor` |

### `Shifted_Cofactor_Cancellation_sources/sections/05-exchanges.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 5.1 | 11 | 17–26 | `Prime counts at all exchange scales` |

### `Shifted_Cofactor_Cancellation_sources/sections/06-recovery.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 6.1 | 14 | 4–9 | `An exponentially weighted count` |

### `Shifted_Cofactor_Cancellation_sources/sections/07-signs.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 7.1 | 16 | 4–12 | `lem:squarefree` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
