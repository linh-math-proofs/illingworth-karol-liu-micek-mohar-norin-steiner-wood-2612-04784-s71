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

end IKLMMNSW2612S71
