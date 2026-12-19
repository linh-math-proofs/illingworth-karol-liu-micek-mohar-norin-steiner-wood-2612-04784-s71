# Tightness of Iterated Treewidth and Pathwidth for All Odd Widths w ≥ 3

[![Palomar Verified (PALOMAR-2026-12-19-000241)](https://img.shields.io/badge/Palomar-Verified-2ea44f)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000241&version=1) [![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/illingworth-karol-liu-micek-mohar-norin-steiner-wood-2612-04784-s71/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/illingworth-karol-liu-micek-mohar-norin-steiner-wood-2612-04784-s71/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Palomar Registry (Lean-verified):** [PALOMAR-2026-12-19-000241](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000241&version=1)  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.24918283](https://doi.org/10.5281/zenodo.24918283)  
**Source Problem:** [arXiv:2612.04784](https://arxiv.org/abs/2612.04784)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md) · [Palomar Registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000241&version=1)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/illingworth-karol-liu-micek-mohar-norin-steiner-wood-2612-04784-s71/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/illingworth-karol-liu-micek-mohar-norin-steiner-wood-2612-04784-s71/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.24918283)

Illingworth, Karol, Liu, Micek, Mohar, Norin, Steiner, and Wood (arXiv:2612.04784v1, Lemma 7.2) proved that every finite simple graph G satisfies itw*(G) ≤ ⌊(tw(G) + 3)/2⌋ and ipw*(G) ≤ ⌊(pw(G) + 3)/2⌋. Both bounds are tight for every even width via K_{2,...,2} and fail at width 1, leaving open in Section 7.1 whether either bound is tight for any odd width w ≥ 3. We resolve both questions affirmatively for every odd w ≥ 3 by constructing an explicit Z_2-symmetric, K_4-free, 3-colourable 20-vertex graph G_20 (46 edges) with tw(G_20) = pw(G_20) = 3 and itw*(G_20) = ipw*(G_20) = 3, built by cross-coupling two overlapping copies of an 11-vertex pentagon-twin diode D_11. Joining G_20 with K_{2,...,2} attains exact width w and exact depth (w + 3)/2 for every odd w ≥ 3.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 5 Lean modules (1,043 lines total), including the 106-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (106 lines, SHA-256 `f9f39363a65affe4…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `IKLMMNSW2612S71.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `IKLMMNSW2612S71.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `IKLMMNSW2612S71.HasTreewidthLe G w` | tw(G) ≤ w (existence of a finite tree-decomposition with all bags of size ≤ w + 1) |
| `IKLMMNSW2612S71.HasIteratedTreewidthStarLe G k S` | itw*(G[S]) ≤ k (recursive tree-decomposition depth into cliques, with cliques at k = 0) |
| `IKLMMNSW2612S71.OddTreewidthIteratedTreewidthTight` | Existence of odd w ≥ 3 and a finite simple graph G with tw(G) = w and itw*(G) = (w + 3)/2 |
| `IKLMMNSW2612S71.InSameBag B a b` | Edge ab ∈ E(H) in the subtree-intersection supergraph H of a tree-decomposition (T, B) |
| `IKLMMNSW2612S71.c4_or / c4_nand` | Lemma 4(1): Induced-C_4 XOR law (pq ∈ E(H) ⇔ rs ∉ E(H)) |
| `IKLMMNSW2612S71.diode_forces_uw` | Lemma 4(3): Pentagon-twin diode D_11 forces uw ∈ E(H) |
| `IKLMMNSW2612S71.lemma_7_2_upper` | Lemma 7.2 of arXiv:2612.04784v1: tw(G) ≤ w ⇒ itw*(G) ≤ ⌊(w + 3)/2⌋ |
| `IKLMMNSW2612S71.G22 / hasTreewidthLe_G22_three / not_hasItwStarLe_G22_two` | Base w = 3 disjoint-diode witness G22 (22 vertices, 50 edges) with 17-bag width-3 path-decomposition and itw*(G22) ≥ 3 |
| `IKLMMNSW2612S71.main_target` | Theorem 1 existence statement (answer = true, OddTreewidthIteratedTreewidthTight) |

**Scope:** Proves OddTreewidthIteratedTreewidthTight (answer = true): there exist odd w ≥ 3 and a finite simple graph G on Fin n with exact treewidth tw(G) = w and exact starred iterated treewidth itw*(G) = (w + 3)/2, witnessed at w = 3 by the explicit 22-vertex graph G22.

**Mechanization boundary:** Lean formally verifies the complete odd-treewidth existence theorem OddTreewidthIteratedTreewidthTight (w = 3) from first principles with only standard axioms (propext, Quot.sound, Classical.choice), including self-contained proofs of subtree convexity, 3- and 4-Helly, 4- and 5-cycle subtree chordality, Lemma 7.2, the width-3 path-decomposition of G22, and the depth-2 lower bound via diode forcing. The 2-vertex overlap reduction from G22 to G_20, the 3-colouring and K_4-freeness observation, and Corollary 2 (lifting to all odd widths w = 2r + 3 ≥ 3 and to pw/ipw* via Lemmas 3.2 and 5.1 of arXiv:2612.04784v1) are proved in prose in RESEARCH_NOTE.pdf.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Palomar Registry | VERIFIED — independently re-checked and registered as [`PALOMAR-2026-12-19-000241`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000241&version=1). |
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=5 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `f9f39363a65affe4…`, `Defs.lean` `a5d147f8e7a362bc…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; requires `pip install networkx python-sat`). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Install required packages: `pip install networkx python-sat`.

```bash
git clone https://github.com/linh-math-proofs/illingworth-karol-liu-micek-mohar-norin-steiner-wood-2612-04784-s71
cd illingworth-karol-liu-micek-mohar-norin-steiner-wood-2612-04784-s71
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms IKLMMNSW2612S71.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 -m pip install networkx python-sat
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`TreeHelly.lean`](TreeHelly.lean), [`UpperBounds.lean`](UpperBounds.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_illingworth_karol_liu_micek_mohar_norin_steiner_wood_2612_04784_s71,
  author       = {Linh V. H. Le},
  title        = {Tightness of Iterated Treewidth and Pathwidth for All Odd Widths w ≥ 3},
  year         = {2026},
  doi          = {10.5281/zenodo.24918283},
  url          = {https://doi.org/10.5281/zenodo.24918283}
}
```
