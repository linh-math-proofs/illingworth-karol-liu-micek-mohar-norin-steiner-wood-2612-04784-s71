# Review guide: Tightness of Iterated Treewidth and Pathwidth for All Odd Widths w ≥ 3

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-19-000241](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000241&version=1)
- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.24918283](https://doi.org/10.5281/zenodo.24918283)
- **Source problem:** [arXiv:2612.04784](https://arxiv.org/abs/2612.04784)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 106 | `f9f39363a65affe43d76d12ca8906b292d4b40c9d4499a4e8148b9349250017c` |
| [`Defs.lean`](Defs.lean) | 59 | `a5d147f8e7a362bccf95248cfe6c78f6a585e23233ce91eedc55e1c112dfdf5a` |
| [`comparator.json`](comparator.json) | 15 | `24b38aadeef7b60734033d17e47048fb965bbfe67234512cfd317dd3f3b3d7f1` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `IKLMMNSW2612S71.main_target`
- **Exported answer/definition(s):** `IKLMMNSW2612S71.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

@[expose] public section

namespace IKLMMNSW2612S71

/-- Treewidth bound `tw(G) ≤ w` (`arXiv:2612.04784v1`, Section 1, PDF p. 3):
`G` admits a tree-decomposition `(T, B)` indexed by a finite non-empty tree `T` on `Fin m`
(`T.IsTree`) whose bags `B x : Finset V` cover every edge of `G`, induce a non-empty connected
subtree `{x | v ∈ B x}` of `T` for every vertex `v : V`, and each have size `|B x| ≤ w + 1`
(width `max_x |B x| - 1 ≤ w`). -/
def HasTreewidthLe {V : Type*} (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (B : Fin m → Finset V),
    T.IsTree ∧
    (∀ ⦃u v⦄, G.Adj u v → ∃ x, u ∈ B x ∧ v ∈ B x) ∧
    (∀ v : V, (T.induce {x : Fin m | v ∈ B x}).Connected) ∧
    (∀ x : Fin m, (B x).card ≤ w + 1)

/-- Starred iterated treewidth bound `itw*(G[S]) ≤ k` (`arXiv:2612.04784v1`, Section 1.1,
PDF pp. 3–4, macro `\itw` in `main.tex`):
- `k = 0`: `G[S]` is a complete graph (`G.IsClique S`, including `S = ∅` and singletons);
- `k + 1`: either `G[S]` is complete, or `G[S]` admits a tree-decomposition `(T, B)` over a
  finite tree `T` on `Fin m` (`T.IsTree`, so `T` is non-empty, connected, and acyclic) whose bags
  `B x ⊆ S` cover every edge of `G[S]`, induce a non-empty connected subtree `{x | v ∈ B x}` of `T`
  for every `v ∈ S`, and each satisfy `HasIteratedTreewidthStarLe G k (B x)`. -/
def HasIteratedTreewidthStarLe {V : Type*} (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  Nat.rec
    (motive := fun (_n : ℕ) => Set V → Prop)
    (fun U => G.IsClique U)
    (fun (_d : ℕ) rec U =>
      G.IsClique U ∨
        ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (B : Fin m → Set V),
          T.IsTree ∧
          (∀ x, B x ⊆ U) ∧
          (∀ ⦃u w⦄, u ∈ U → w ∈ U → G.Adj u w → ∃ x, u ∈ B x ∧ w ∈ B x) ∧
          (∀ v ∈ U, (T.induce {x : Fin m | v ∈ B x}).Connected) ∧
          (∀ x, rec (B x)))
    k S

/-- Open problem in Section 7.1 (after Lemma 7.2, `\label{BoundsTrewidthPathwidth}`, PDF p. 38)
of Illingworth, Karol, Liu, Micek, Mohar, Norin, Steiner, and Wood (*"Iterated Treewidth"*,
`arXiv:2612.04784v1`): whether there exists a finite simple graph `G` with odd treewidth `w ≥ 3`
and `itw*(G) = (w + 3) / 2` (attaining the upper bound of Lemma 7.2). -/
def OddTreewidthIteratedTreewidthTight : Prop :=
  ∃ (w n : ℕ) (G : SimpleGraph (Fin n)),
    Odd w ∧
    3 ≤ w ∧
    HasTreewidthLe G w ∧
    (∀ w' : ℕ, w' < w → ¬ HasTreewidthLe G w') ∧
    HasIteratedTreewidthStarLe G ((w + 3) / 2) Set.univ ∧
    (∀ k' : ℕ, k' < (w + 3) / 2 → ¬ HasIteratedTreewidthStarLe G k' Set.univ)

/-- Anchor 1 (Section 1, Section 1.1 & Lemma 2.3, PDF pp. 3–4, 10): subset-indexed
`HasIteratedTreewidthStarLe` agrees with `G.induce S` on `Set.univ`, is monotone in `k`, and is
hereditary on induced subgraphs (`S' ⊆ S`), and `HasTreewidthLe` is monotone in `w`. -/
theorem sanity_induce_mono_hereditary {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ) :
    (HasIteratedTreewidthStarLe G k S ↔ HasIteratedTreewidthStarLe (G.induce S) k Set.univ) ∧
    (∀ k' : ℕ, k ≤ k' → HasIteratedTreewidthStarLe G k S → HasIteratedTreewidthStarLe G k' S) ∧
    (∀ S' : Set V, S' ⊆ S → HasIteratedTreewidthStarLe G k S → HasIteratedTreewidthStarLe G k S') ∧
    (∀ w w' : ℕ, w ≤ w' → HasTreewidthLe G w → HasTreewidthLe G w') := by
  sorry

/-- Anchor 2 (Lemma 7.2 `\label{BoundsTrewidthPathwidth}`, PDF p. 38): every finite simple graph
`G` of treewidth at most `w` satisfies `itw*(G) ≤ ⌊(w + 3) / 2⌋`. -/
theorem sanity_lemma_7_2_upper (w n : ℕ) (G : SimpleGraph (Fin n))
    (htw : HasTreewidthLe G w) :
    HasIteratedTreewidthStarLe G ((w + 3) / 2) Set.univ := by
  sorry

/-- Anchor 3 (Figure 1, Lemma 3.2 & Section 7.1 even-width tightness at `w = 4`, PDF pp. 4–5, 16,
38): the octahedron `K_{2,2,2}` on `Fin 6` has exact treewidth `4` and exact starred iterated
treewidth `3 = ⌊(4 + 3) / 2⌋`. -/
theorem sanity_even_width_four_tight_octahedron :
    ∃ G : SimpleGraph (Fin 6),
      (∀ i j : Fin 6, G.Adj i j ↔ i.val / 2 ≠ j.val / 2) ∧
      HasTreewidthLe G 4 ∧
      (∀ w' : ℕ, w' < 4 → ¬ HasTreewidthLe G w') ∧
      HasIteratedTreewidthStarLe G 3 Set.univ ∧
      (∀ k' : ℕ, k' < 3 → ¬ HasIteratedTreewidthStarLe G k' Set.univ) := by
  sorry

/-- Anchor 4 (Lemma 3.2 & Section 7.1 odd-width lower-bound construction at `w = 3`, PDF pp. 16,
38): the complete tripartite graph `K_{2,2,1}` on `Fin 5` has odd treewidth `w = 3` and exact
starred iterated treewidth `2 = (3 + 1) / 2` (one below the Lemma 7.2 upper bound `(3 + 3) / 2 = 3`). -/
theorem sanity_odd_width_three_k221 :
    ∃ G : SimpleGraph (Fin 5),
      (∀ i j : Fin 5, G.Adj i j ↔ i.val / 2 ≠ j.val / 2) ∧
      HasTreewidthLe G 3 ∧
      (∀ w' : ℕ, w' < 3 → ¬ HasTreewidthLe G w') ∧
      HasIteratedTreewidthStarLe G 2 Set.univ ∧
      (∀ k' : ℕ, k' < 2 → ¬ HasIteratedTreewidthStarLe G k' Set.univ) := by
  sorry

def answer : Bool := sorry

theorem main_target :
    if answer then OddTreewidthIteratedTreewidthTight else ¬ OddTreewidthIteratedTreewidthTight := by
  sorry

end IKLMMNSW2612S71
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Proves OddTreewidthIteratedTreewidthTight (answer = true): there exist odd w ≥ 3 and a finite simple graph G on Fin n with exact treewidth tw(G) = w and exact starred iterated treewidth itw*(G) = (w + 3)/2, witnessed at w = 3 by the explicit 22-vertex graph G22.
- **Mechanization boundary:** Lean formally verifies the complete odd-treewidth existence theorem OddTreewidthIteratedTreewidthTight (w = 3) from first principles with only standard axioms (propext, Quot.sound, Classical.choice), including self-contained proofs of subtree convexity, 3- and 4-Helly, 4- and 5-cycle subtree chordality, Lemma 7.2, the width-3 path-decomposition of G22, and the depth-2 lower bound via diode forcing. The 2-vertex overlap reduction from G22 to G_20, the 3-colouring and K_4-freeness observation, and Corollary 2 (lifting to all odd widths w = 2r + 3 ≥ 3 and to pw/ipw* via Lemmas 3.2 and 5.1 of arXiv:2612.04784v1) are proved in prose in RESEARCH_NOTE.pdf.
- **Statement divergences from source paper:** The formal target OddTreewidthIteratedTreewidthTight directly resolves the exact existential odd-treewidth / itw* question of Section 7.1 at w = 3 using the 22-vertex, 50-edge disjoint-diode witness G22 (two disjoint copies of the 11-vertex pentagon-twin diode D_11 joined by the 4-cycle bridge (u_1, u_2, w_1, w_2)), verified via a 17-bag width-3 path-decomposition and the same diode-forcing argument. The companion Research Note presents the streamlined 20-vertex, 46-edge overlapping-diode witness G_20 (identifying each diode's wing twin a_{2,i} with the opposite base vertex u_{3-i}) and adds Corollary 2 lifting w = 3 to all odd widths w = 2r + 3 ≥ 3 and pathwidth ipw* via Lemmas 3.2 and 5.1 of arXiv:2612.04784v1.

## 3. Proof architecture and module map

TreeHelly.lean proves subtree path convexity, median-walk 3- and 4-Helly, 4- and 5-cycle subtree chordality, the induced-C_4 XOR lemmas (c4_or, c4_nand), and the diode forcing lemma (diode_forces_uw) directly for depth-2 tree-decompositions over Defs.lean. UpperBounds.lean establishes monotonicity of HasTreewidthLe and HasIteratedTreewidthStarLe, a self-contained proof of Lemma 7.2 (lemma_7_2_upper), and path-interval connectedness (pathGraph_induce_Icc_connected). Solution.lean defines the 22-vertex witness G22 and its 17-bag path-decomposition B22, certifies tw(G22) ≤ 3 via interval containment (hasTreewidthLe_G22_three), applies diode_forces_uw to both copies and c4_nand to the bridge 4-cycle (not_hasItwStarLe_G22_two), and combines these with lemma_7_2_upper to prove main_target with answer = true.

Total Lean source: **5 modules** (**1,043 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 106 | `HasTreewidthLe` (L18), `HasIteratedTreewidthStarLe` (L32), `OddTreewidthIteratedTreewidthTight` (L50), `sanity_induce_mono_hereditary` (L62), `sanity_lemma_7_2_upper` (L71), `sanity_even_width_four_tight_octahedron` (L79), +3 more |
| [`Defs.lean`](Defs.lean) | 59 | `HasTreewidthLe` (L18), `HasIteratedTreewidthStarLe` (L32), `OddTreewidthIteratedTreewidthTight` (L50) |
| [`Solution.lean`](Solution.lean) | 230 | Section 1: Explicit 22-Vertex Witness `G22` (50 Edges) — `diodeUpper` (L13), `g22Upper` (L20), `g22AdjBool` (L25), `diodeUpper_lt` (L28), `g22Upper_lt` (L32), `G22` (L40), +19 more |
| [`TreeHelly.lean`](TreeHelly.lean) | 279 | Subtree Convexity, Helly Property, and Cycle Chordality in Finite Trees — `isPath_support_subset_of_induce_connected` (L13), `induce_inter_connected` (L28), `induce_union_connected` (L52), `exists_median_on_paths` (L76), `helly_three` (L124), `helly_four` (L143), +8 more |
| [`UpperBounds.lean`](UpperBounds.lean) | 369 | Monotonicity, Lemma 7.2 Upper Bound, and Path-Interval Connectedness — `hasItwStarLe_mono_succ` (L12), `hasItwStarLe_mono` (L24), `hasTreewidthLe_mono` (L30), `starTree` (L35), `starTree_reach_zero` (L40), `starTree_connected` (L46), +10 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=5 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **Palomar Registry:** Independently verified and registered as [`PALOMAR-2026-12-19-000241`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000241&version=1).
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (requires `pip install networkx python-sat`) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms IKLMMNSW2612S71.main_target'
```
