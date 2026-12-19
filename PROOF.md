# Tightness of Iterated Treewidth and Pathwidth for All Odd Widths w ≥ 3

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/illingworth-karol-liu-micek-mohar-norin-steiner-wood-2612-04784-s71>
- **Source problem:** arXiv:2612.04784
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.24918283>
- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-19-000241](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000241&version=1)
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

In *Iterated Treewidth* (`arXiv:2612.04784v1`, Lemma~7.2), Illingworth, Karol, Liu, Micek, Mohar, Norin, Steiner, and Wood proved that every finite simple graph $G$ satisfies $\itw(G) \le \lfloor \frac{1}{2}(\tw(G) + 3) \rfloor$ and $\ipw(G) \le \lfloor \frac{1}{2}(\pw(G) + 3) \rfloor$. Both bounds are tight for every even width via $K_{2,\dots,2}$ and fail at width $1$, leaving open in Section~7.1 whether either bound is tight for any odd width $w \ge 3$. We resolve both questions affirmatively for every odd $w \ge 3$: we construct an explicit $\mathbb{Z}_2$-symmetric $20$-vertex graph $G_{20}$ with $\tw(G_{20}) = \pw(G_{20}) = 3$ and $\itw(G_{20}) = \ipw(G_{20}) = 3$, and join it with $K_{2,\dots,2}$ to attain $\frac{1}{2}(w + 3)$ at every odd width $w \ge 3$. The lower bound converts depth-$2$ decompositions into chordal supergraphs obeying an exclusive-or parity on induced $4$-cycles, enabling an $11$-vertex pentagon-twin diode $D_{11}$ to force both diagonals of a central $4$-cycle in $G_{20}$; the odd-treewidth tightness theorem at $w = 3$ is also independently verified in Lean via a $22$-vertex disjoint-diode variant.

## Introduction and Main Results

In *Iterated Treewidth*~\cite{IKLMMNSW2026}, Illingworth, Karol, Liu, Micek, Mohar, Norin, Steiner, and Wood introduced the starred iterated treewidth $\itw(G)$ and starred iterated pathwidth $\ipw(G)$ to measure the recursive depth of tree- and path-decompositions required to reduce a graph to cliques, and proved in Lemma~7.2 that every graph $G$ satisfies
\begin{equation}
  \itw(G) \le \left\lfloor \frac{\tw(G) + 3}{2} \right\rfloor
  \qquad\text{and}\qquad
  \ipw(G) \le \left\lfloor \frac{\pw(G) + 3}{2} \right\rfloor.
\end{equation}
For every even width $w = 2k - 2 \ge 0$, both bounds in~(eq:lemma72) are attained by the complete $k$-partite graph $K_{2,\dots,2}$, which has $\tw = \pw = 2k - 2$ and $\itw = \ipw = k$~\cite[Lemma~3.2]{IKLMMNSW2026}. At $w = 1$ neither bound is tight, since graphs of treewidth at most $1$ are forests (hence chordal, $\itw \le 1$) and graphs of pathwidth at most $1$ are disjoint unions of caterpillars (hence interval graphs, $\ipw \le 1$). For odd widths $w \ge 3$, however, the natural complete multipartite example $K_{2,\dots,2,1}$ with $\frac{1}{2}(w + 1)$ parts of size $2$ and one part of size $1$ reaches only $\itw = \ipw = \frac{1}{2}(w + 1)$, one below~(eq:lemma72). In Section~7.1 (after Lemma~7.2, p.~38; see also Table~1, p.~6), the authors left open whether there exists a graph $G$ of odd treewidth $w \ge 3$ with $\itw(G) = \frac{1}{2}(w + 3)$, and similarly for pathwidth and $\ipw$.

We follow~\cite[Sections~1 and~1.1]{IKLMMNSW2026} for finite simple undirected graphs, tree- and path-decompositions, treewidth $\tw(G)$, and pathwidth $\pw(G)$. Recursively, $\itw(G) = \ipw(G) = 0$ if $G$ is complete (including the empty graph), and otherwise
\[
  \itw(G) = 1 + \min_{(T, (B_x))} \max_{x \in V(T)} \itw(G[B_x]),
  \qquad
  \ipw(G) = 1 + \min_{(P, (B_x))} \max_{x \in V(P)} \ipw(G[B_x]),
\]
over all tree- and path-decompositions of $G$, respectively. Note that $\itw(G) \le \ipw(G)$ for every graph $G$, and by the clique-tree characterization of chordal graphs~\cite{Buneman1974,Gavril1974} (cf.~\cite[Section~1.1]{IKLMMNSW2026}), $\itw(G) \le 1$ if and only if $G$ is chordal.

We resolve both odd-width questions of~\cite[Section~7.1]{IKLMMNSW2026} affirmatively for every odd $w \ge 3$.

**Theorem.** 
There exists an explicit $\mathbb{Z}_2$-symmetric, $K_4$-free, $3$-colourable graph $G_{20}$ on $20$ vertices and $46$ edges such that
\[
  \tw(G_{20}) = \pw(G_{20}) = 3
  \qquad\text{and}\qquad
  \itw(G_{20}) = \ipw(G_{20}) = 3.
\]

**Corollary.** 
For every odd integer $w = 2r + 3 \ge 3$ ($r \ge 0$), let $G^{(w)} = G_{20} + K_{2,\dots,2}$ be the join of $G_{20}$ with the complete $r$-partite graph having $r$ parts of size $2$ (with $G^{(3)} = G_{20}$). Then $G^{(w)}$ has $w + 17$ vertices and satisfies
\[
  \tw(G^{(w)}) = \pw(G^{(w)}) = w
  \qquad\text{and}\qquad
  \itw(G^{(w)}) = \ipw(G^{(w)}) = \frac{w + 3}{2}.
\]
Consequently, both upper bounds in~(eq:lemma72) are tight for every integer width $w \ge 0$ except $w = 1$.

*Proof overview.*
To rule out $\itw(G) \le 2$ at width $3$, we exploit a clean structural characterization of depth-$2$ decompositions. By Gavril's subtree-intersection theorem~\cite{Gavril1974} (independently Buneman~\cite{Buneman1974}) and the Helly property for subtrees of a tree~\cite{GyarfasLehel1970}, a graph $G$ satisfies $\itw(G) \le 2$ only if it admits a chordal supergraph $H \supseteq G$ on $V(G)$ whose cliques induce chordal subgraphs of $G$ (Lemma~(lem:forcing)). Inside any such supergraph $H$, every induced $4$-cycle of $G$ obeys an exact exclusive-or constraint on its two diagonals: chordality of $H$ forces at least one diagonal into $E(H)$, while chordality of $G$-induced cliques forbids both. Attaching a pair of non-adjacent degree-$3$ twins to three vertices of a $5$-cycle therefore ties two non-edges into logical equivalence in $E(H)$. Placing three such twin pairs around an induced $5$-cycle yields an $11$-vertex *pentagon-twin diode* $D_{11}$ that forces a designated non-edge $uw$ into $E(H)$ because omitting $uw$ strips four of the five pentagon diagonals from $E(H)$ and leaves an induced $4$- or $5$-cycle in $H$. Finally, cross-coupling two overlapping copies of $D_{11}$ so that each copy's vertex $u_i$ doubles as a wing twin of the other produces $G_{20}$: it admits a smooth $17$-bag width-$3$ path-decomposition (Lemma~(lem:pw3)), yet forces both diagonals of a central induced $4$-cycle into $E(H)$, proving Theorem~(thm:main). Corollary~(cor:all-odd) then follows immediately by joining $G_{20}$ with $K_{2,\dots,2}$ and invoking join additivity of $\itw$~\cite[Lemma~5.1]{IKLMMNSW2026}.

## The Pentagon-Twin Diode and the $20$-Vertex Witness

We begin with the $11$-vertex forcing gadget. Define the *pentagon-twin diode* $D_{11}$ on the vertex set $V(D_{11}) = V(C) \sqcup I$, where $C = (w, x_1, u, v, x_2)$ is a $5$-cycle ($5$ edges: $w x_1, x_1 u, uv, v x_2, x_2 w$) and $I = \{c_1, c_2, a_1, b_1, a_2, b_2\}$ is an independent set of six degree-$3$ vertices arranged in three twin pairs ($18$ edges):
\[
  N(c_1) = N(c_2) = \{u, v, w\},\quad
  N(a_1) = N(b_1) = \{v, w, x_1\},\quad
  N(a_2) = N(b_2) = \{u, w, x_2\}.
\]
Thus $D_{11}$ has $11$ vertices and $23$ edges. Since $I$ is independent and every edge outside $E(C)$ joins $I$ to $V(C)$, the $5$-cycle $C$ is induced in $D_{11}$ (none of its five diagonals $uw, vw, v x_1, u x_2, x_1 x_2$ is an edge), and the six $4$-cycles
\begin{align*}
  &(u, c_1, w, c_2),\qquad (v, c_1, w, c_2),\qquad (v, a_1, w, b_1),\\
  &(v, a_1, x_1, b_1),\qquad (u, a_2, w, b_2),\qquad (u, a_2, x_2, b_2)
\end{align*}
are all induced in $D_{11}$.

\begin{figure}[t]
\centering
\begin{tikzpicture}[
  scale=0.80,
  every node/.style={font=\footnotesize},
  vtx/.style={circle,draw,fill=white,inner sep=1.1pt,minimum size=15pt},
  twin/.style={circle,draw,fill=gray!14,inner sep=0.9pt,minimum size=15pt},
  forced/.style={dashed,thick,red!75!black},
  cross/.style={thick,blue!70!black}
]
  
  \begin{scope}[shift={(0,0)}]
    \node[vtx] (w)  at (0, 1.50) {$w$};
    \node[vtx] (x1) at (-1.45, 0.42) {$x_1$};
    \node[vtx] (x2) at (1.45, 0.42) {$x_2$};
    \node[vtx] (u)  at (-0.92, -1.18) {$u$};
    \node[vtx] (v)  at (0.92, -1.18) {$v$};

    \node[twin] (c1) at (-0.36, -0.15) {$c_1$};
    \node[twin] (c2) at (0.36, -0.15) {$c_2$};
    \node[twin] (a1) at (-2.30, 1.45) {$a_1$};
    \node[twin] (b1) at (-2.48, -0.55) {$b_1$};
    \node[twin] (a2) at (2.30, 1.45) {$a_2$};
    \node[twin] (b2) at (2.48, -0.55) {$b_2$};

    \begin{scope}[on background layer]
      \draw[thick] (w)--(x1)--(u)--(v)--(x2)--(w);
      \foreach \t in {c1,c2} {
        \draw[gray!75] (\t)--(u) (\t)--(v) (\t)--(w);
      }
      \foreach \t in {a1,b1} {
        \draw[gray!75] (\t)--(w) (\t)--(x1);
      }
      \draw[gray!75] (a1) to[bend left=18] (v);
      \draw[gray!75] (b1) to[bend right=26] (v);
      \foreach \t in {a2,b2} {
        \draw[gray!75] (\t)--(w) (\t)--(x2);
      }
      \draw[gray!75] (a2) to[bend right=18] (u);
      \draw[gray!75] (b2) to[bend left=26] (u);
      \draw[forced] (u) to[bend left=14] (w);
    \end{scope}

    \node[font=\small] at (0, -2.00) {(a) Pentagon-twin diode $D_{11}$};
  \end{scope}

  
  \begin{scope}[shift={(8.2,0)}]
    \node[vtx] (u1)  at (-1.05, -0.90) {$u_1$};
    \node[vtx] (w1)  at (-1.05, 0.90) {$w_1$};
    \node[vtx] (x21) at (-2.40, 0.10) {$x_{2,1}$};
    \node[twin] (b21) at (-2.40, 1.40) {$b_{2,1}$};

    \node[vtx] (u2)  at (1.05, 0.90) {$u_2$};
    \node[vtx] (w2)  at (1.05, -0.90) {$w_2$};
    \node[vtx] (x22) at (2.40, -0.10) {$x_{2,2}$};
    \node[twin] (b22) at (2.40, -1.40) {$b_{2,2}$};

    
    \node[draw,rounded corners=3pt,dashed,fill=gray!6,inner sep=3.5pt,align=center,font=\scriptsize]
      (Lbox) at (-3.45, -1.15) {$v_1, x_{1,1}$\\$a_{1,1}, b_{1,1}$\\$c_{1,1}, c_{2,1}$};
    \node[draw,rounded corners=3pt,dashed,fill=gray!6,inner sep=3.5pt,align=center,font=\scriptsize]
      (Rbox) at (3.45, 1.15) {$v_2, x_{1,2}$\\$a_{1,2}, b_{1,2}$\\$c_{1,2}, c_{2,2}$};

    \begin{scope}[on background layer]
      \draw[thick] (w1)--(x21) (w2)--(x22);
      \draw[gray!75] (b21)--(w1) (b21)--(x21) (b21) to[bend right=14] (u1);
      \draw[gray!75] (b22)--(w2) (b22)--(x22) (b22) to[bend right=14] (u2);
      \draw[gray!60] (Lbox)--(u1) (Lbox)--(w1) (Lbox)--(x21);
      \draw[gray!60] (Rbox)--(u2) (Rbox)--(w2) (Rbox)--(x22);

      
      \draw[cross] (u1)--(u2) (u1)--(w2) (w1)--(u2) (w1)--(w2);
      \draw[cross] (u2) to[bend right=20] (x21);
      \draw[cross] (u1) to[bend right=20] (x22);

      
      \draw[forced] (u1)--(w1);
      \draw[forced] (u2)--(w2);
    \end{scope}

    \node[font=\small] at (0, -2.00) {(b) Cross-coupling in $G_{20}$};
  \end{scope}
\end{tikzpicture}
\caption{(a) The $11$-vertex diode $D_{11}$ ($23$ edges): its three twin pairs force the dashed diagonal $uw$ into every chordal-bag completion $H$. (b) The $\mathbb{Z}_2$-symmetric witness $G_{20}$ ($46$ edges): the six blue cross-edges let $u_2$ play the role of $a_{2,1}$ in copy~$1$ and $u_1$ play $a_{2,2}$ in copy~$2$, forcing both dashed diagonals $u_1 w_1$ and $u_2 w_2$ of the central induced $4$-cycle $(u_1, u_2, w_1, w_2)$.}

\end{figure}

To build $G_{20}$, we overlap two copies of $D_{11}$ so that each copy's base vertex $u_i$ plays the role of the wing twin $a_{2,3-i}$ in the other copy (Figure~(fig:d11-g20)). Formally, partition $V(G_{20})$ into two $10$-vertex halves swapped by the fixed-point-free involution $\tau$:
\[
  \{u_i, v_i, w_i, x_{1,i}, a_{1,i}, b_{1,i}, x_{2,i}, b_{2,i}, c_{1,i}, c_{2,i}\}
  \qquad (i \in \{1, 2\}),
\]
where $\tau$ exchanges indices $1$ and $2$ on every letter. Put $46$ edges in $G_{20}$:

  
- *Internal edges ($20$ per half, $40$ total):* for each $i \in \{1, 2\}$, place the $5$-cycle $(w_i, x_{1,i}, u_i, v_i, x_{2,i})$ ($5$ edges), join $c_{1,i}, c_{2,i}$ to $\{u_i, v_i, w_i\}$ ($6$ edges), join $a_{1,i}, b_{1,i}$ to $\{v_i, w_i, x_{1,i}\}$ ($6$ edges), and join $b_{2,i}$ to $\{u_i, w_i, x_{2,i}\}$ ($3$ edges).
  
- *Cross-edges ($6$ total):* add the six edges
  \[
    u_1 u_2,\quad u_1 w_2,\quad w_1 u_2,\quad w_1 w_2,\quad u_2 x_{2,1},\quad u_1 x_{2,2}.
  \]

By symmetry, $\tau$ is an automorphism of $G_{20}$. Writing $V_1 = \{u_1, v_1, w_1, x_{1,1}, a_{1,1}, b_{1,1}, x_{2,1}, b_{2,1}, c_{1,1}, c_{2,1}, u_2\}$ and $V_2 = \tau(V_1)$, the only cross-edges with both endpoints in $V_1$ are $u_2 u_1, u_2 w_1, u_2 x_{2,1}$ (as $w_2, x_{2,2} \notin V_1$). Hence $G_{20}[V_1] \cong D_{11}$ with $u_2$ playing the role of $a_2$, and symmetrically $G_{20}[V_2] \cong D_{11}$ with $u_1$ playing $a_2$. Furthermore, since $u_1 w_1, u_2 w_2 \notin E(G_{20})$, the four vertices $\{u_1, u_2, w_1, w_2\}$ induce the $4$-cycle $(u_1, u_2, w_1, w_2)$ in $G_{20}$. Partitioning $V(G_{20})$ into the three independent sets $\{u_1, w_1, v_2, x_{1,2}, b_{2,2}\}$, its $\tau$-image $\{u_2, w_2, v_1, x_{1,1}, b_{2,1}\}$, and $\{a_{1,i}, b_{1,i}, x_{2,i}, c_{1,i}, c_{2,i} : i \in \{1,2\}\}$ gives a proper $3$-colouring of $G_{20}$, which in particular shows that $G_{20}$ is $K_4$-free.

We next verify that $G_{20}$ has pathwidth (and hence treewidth) at most $3$.

**Lemma.** 
The graph $G_{20}$ admits a $\tau$-palindromic $17$-bag path-decomposition $(B_0, B_1, \dots, B_{16})$ in which $|B_t| = 4$ for every $0 \le t \le 16$ and $|B_t \cap B_{t+1}| = 3$ for every $0 \le t \le 15$. In particular, $\tw(G_{20}) \le \pw(G_{20}) \le 3$ and $\itw(G_{20}) \le \ipw(G_{20}) \le 3$.

**Proof.** 
Define the first nine bags $B_0, \dots, B_8$ by starting from $B_0 = \{a_{1,1}, v_1, w_1, x_{1,1}\}$ and replacing one vertex at each step:
\begin{align*}
  B_0 &= \{a_{1,1}, v_1, w_1, x_{1,1}\}, & B_1 &= \{b_{1,1}, v_1, w_1, x_{1,1}\}, & B_2 &= \{u_1, v_1, w_1, x_{1,1}\},\\
  B_3 &= \{u_1, v_1, w_1, c_{1,1}\}, & B_4 &= \{u_1, v_1, w_1, c_{2,1}\}, & B_5 &= \{u_1, v_1, w_1, x_{2,1}\},\\
  B_6 &= \{u_1, w_1, x_{2,1}, b_{2,1}\}, & B_7 &= \{u_1, w_1, x_{2,1}, u_2\}, & B_8 &= \{u_1, w_1, u_2, w_2\},
\end{align*}
and set $B_{16-t} = \tau(B_t)$ for $0 \le t \le 7$. Note that $\tau(B_8) = B_8$, $B_9 = \{u_2, w_2, x_{2,2}, u_1\}$, and $B_{10} = \{u_2, w_2, x_{2,2}, b_{2,2}\}$; every bag has size $4$ and $|B_t \cap B_{t+1}| = 3$ for $0 \le t \le 15$.

Direct inspection shows that each vertex $z$ of half~$1$ appears in a single nonempty contiguous integer interval $[L(z), R(z)] \subseteq \{0, \dots, 16\}$:
\begin{align*}
  a_{1,1} &: [0, 0], & b_{1,1} &: [1, 1], & x_{1,1} &: [0, 2], & c_{1,1} &: [3, 3], & c_{2,1} &: [4, 4],\\
  v_1 &: [0, 5], & b_{2,1} &: [6, 6], & x_{2,1} &: [5, 7], & w_1 &: [0, 8], & u_1 &: [2, 9].
\end{align*}
By $\tau$-symmetry, every vertex $\tau(z)$ of half~$2$ appears in the reflected contiguous interval $[16 - R(z), 16 - L(z)]$, so every vertex induces a nonempty connected subpath of the $17$-vertex path. For edge coverage, the three incident edges at each of $a_{1,1}, b_{1,1}, c_{1,1}, c_{2,1}, b_{2,1}$ lie in $B_0, B_1, B_3, B_4, B_6$, respectively; the edges $u_1 v_1, x_{1,1} u_1, x_{1,1} w_1$ lie in $B_2$; and $v_1 x_{2,1}, x_{2,1} w_1$ lie in $B_5$. By $\tau$-symmetry, all $20$ internal edges of half~$2$ are covered by $B_{10}, \dots, B_{16}$. Finally, for the six cross-edges, $u_1 u_2, w_1 u_2, x_{2,1} u_2 \subseteq B_7$, $u_1 w_2, w_1 w_2 \subseteq B_8$, and $u_1 x_{2,2} \subseteq B_9$. Thus $(B_0, \dots, B_{16})$ is a width-$3$ path-decomposition of $G_{20}$, giving $\tw(G_{20}) \le \pw(G_{20}) \le 3$. Applying~(eq:lemma72) then yields $\itw(G_{20}) \le \ipw(G_{20}) \le \lfloor (3 + 3)/2 \rfloor = 3$.

## Chordal-Bag Completions and Proofs of the Main Results

We now translate $\itw(G) \le 2$ into a chordal completion condition via Gavril's subtree-intersection theorem and the Helly property for subtrees, and deduce the diode forcing property of $D_{11}$.

**Lemma.** 
Let $G$ be a graph with $\itw(G) \le 2$. Then there exists a chordal supergraph $H$ of $G$ on $V(G)$ ($E(G) \subseteq E(H)$) such that every clique $K$ of $H$ induces a chordal subgraph $G[K]$. Moreover, every such supergraph $H$ satisfies:

  
- *(Induced-$C_4$ XOR law)* For every induced $4$-cycle $(p, r, q, s)$ of $G$ with non-edges $pq, rs \notin E(G)$,
  \[
    pq \in E(H) \iff rs \notin E(H).
  \]
  
- *(Twin-pair equivalence)* Whenever two non-adjacent vertices $p, q \in V(G)$ are both adjacent in $G$ to $\{r, s, t\}$ with $rs, rt \notin E(G)$,
  \[
    rs \in E(H) \iff rt \in E(H).
  \]
  
- *(Diode forcing)* If $G$ contains an induced copy of $D_{11}$ with base vertices $u, v, w$ as in Section~2, then $uw \in E(H)$.

**Proof.** 
If $G$ is complete, $H = G$ already satisfies the claim. Otherwise, $\itw(G) \le 2$ gives a tree-decomposition $(T, (B_t)_{t \in V(T)})$ of $G$ in which $\itw(G[B_t]) \le 1$, so $G[B_t]$ is chordal for every $t \in V(T)$. Define $H$ on $V(G)$ by joining distinct vertices $x, y$ if and only if their nonempty connected subtrees $T_x = \{t \in V(T) : x \in B_t\}$ and $T_y = \{t \in V(T) : y \in B_t\}$ intersect. Edge coverage yields $E(G) \subseteq E(H)$. As the intersection graph of subtrees of a tree, $H$ is chordal by Gavril's theorem~\cite{Gavril1974} (independently Buneman~\cite{Buneman1974}). By the Helly property for subtrees of a tree~\cite{GyarfasLehel1970}, every clique $K$ of $H$ satisfies $\bigcap_{v \in K} T_v \neq \emptyset$, so $K \subseteq B_t$ for some $t \in V(T)$; therefore $G[K]$ is an induced subgraph of the chordal graph $G[B_t]$ and is itself chordal.

Now let $H \supseteq G$ be any chordal supergraph on $V(G)$ whose cliques induce chordal subgraphs of $G$. For~(1), the four cycle edges $pr, rq, qs, sp$ belong to $E(H)$, so chordality of $H$ forces at least one diagonal $pq$ or $rs$ into $E(H)$; conversely, if both lay in $E(H)$, then $\{p, r, q, s\}$ would be a $4$-clique of $H$ inducing the non-chordal subgraph $C_4$ in $G$, contradicting the clique condition. For~(2), the hypotheses make both $(r, p, s, q)$ and $(r, p, t, q)$ induced $4$-cycles of $G$ sharing the diagonal $pq$, so applying~(1) twice gives $rs \in E(H) \iff pq \notin E(H) \iff rt \in E(H)$.

For~(3), inside an induced copy of $D_{11}$, its six induced $4$-cycles allow us to apply part~(2) to the three non-adjacent twin pairs $\{c_1, c_2\}$ on $\{w, u, v\}$, $\{a_1, b_1\}$ on $\{v, w, x_1\}$, and $\{a_2, b_2\}$ on $\{u, w, x_2\}$, yielding
\[
  uw \in E(H) \iff vw \in E(H) \iff v x_1 \in E(H) \iff u x_2 \in E(H).
\]
Suppose for contradiction that $uw \notin E(H)$. Then all four diagonals $uw, vw, v x_1, u x_2$ of the $5$-cycle $C = (w, x_1, u, v, x_2)$ are absent from $E(H)$, leaving at most one diagonal, $x_1 x_2$, in $E(H)$. If $x_1 x_2 \notin E(H)$, then $C$ is an induced $5$-cycle in $H$; if $x_1 x_2 \in E(H)$, then $(x_1, u, v, x_2)$ is an induced $4$-cycle in $H$. Both cases contradict the chordality of $H$, and hence $uw \in E(H)$.

Theorem~(thm:main) and Corollary~(cor:all-odd) now follow directly.

**Proof (Proof of Theorem~(thm:main)).** 
Suppose for contradiction that $\itw(G_{20}) \le 2$, and let $H \supseteq G_{20}$ be a chordal supergraph given by Lemma~(lem:forcing). Applying Lemma~(lem:forcing)(3) to the induced copies $G_{20}[V_1] \cong D_{11}$ and $G_{20}[V_2] \cong D_{11}$ forces both $u_1 w_1 \in E(H)$ and $u_2 w_2 \in E(H)$. However, $(u_1, u_2, w_1, w_2)$ is an induced $4$-cycle of $G_{20}$ with non-edge diagonals $u_1 w_1$ and $u_2 w_2$, contradicting Lemma~(lem:forcing)(1). Thus $\itw(G_{20}) \ge 3$, which combined with Lemma~(lem:pw3) yields $\itw(G_{20}) = \ipw(G_{20}) = 3$. Finally, Lemma~(lem:pw3) gives $\tw(G_{20}) \le \pw(G_{20}) \le 3$, whereas $\tw(G_{20}) \le 2$ would imply $\itw(G_{20}) \le \lfloor (2 + 3)/2 \rfloor = 2$ by~(eq:lemma72), a contradiction. Hence $\tw(G_{20}) = \pw(G_{20}) = 3$.

**Proof (Proof of Corollary~(cor:all-odd)).** 
Let $w = 2r + 3 \ge 3$ ($r \ge 0$) and let $K = K_{2,\dots,2}$ have $r$ parts of size $2$ ($2r$ vertices). Adjoining $V(K)$ to every bag $B_0, \dots, B_{16}$ from Lemma~(lem:pw3) covers every edge incident with $V(K)$ while assigning each vertex of $K$ the full interval $[0, 16]$, producing a $17$-bag path-decomposition of $G^{(w)} = G_{20} + K$ whose bags all have size $4 + 2r = w + 1$. Thus $\tw(G^{(w)}) \le \pw(G^{(w)}) \le w$, and~(eq:lemma72) gives $\itw(G^{(w)}) \le \ipw(G^{(w)}) \le \frac{1}{2}(w + 3)$. In the reverse direction, join additivity of $\itw$~\cite[Lemma~5.1]{IKLMMNSW2026}, the evaluation $\itw(K) = r$~\cite[Lemma~3.2]{IKLMMNSW2026} (with $\itw(\emptyset) = 0$ at $r = 0$), and Theorem~(thm:main) yield
\[
  \ipw(G^{(w)}) \ge \itw(G^{(w)}) = \itw(G_{20}) + \itw(K) = 3 + r = \frac{w + 3}{2},
\]
so $\itw(G^{(w)}) = \ipw(G^{(w)}) = \frac{1}{2}(w + 3)$. If $\tw(G^{(w)}) \le w - 1$, then~(eq:lemma72) would force $\itw(G^{(w)}) \le \lfloor (w + 2)/2 \rfloor = \frac{1}{2}(w + 1)$, contradicting $\itw(G^{(w)}) = \frac{1}{2}(w + 3)$. Therefore $\tw(G^{(w)}) = \pw(G^{(w)}) = w$.

## Verification and Acknowledgments

The language model Gemini 4 Neon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.24918284>. The formalization is independently verified and registered in the Palomar Registry (`PALOMAR-2026-12-19-000241`, <https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000241&version=1>).

## References

- **[Buneman1974]** P.~Buneman,
*A characterisation of rigid circuit graphs*,
Discrete Math.\ **9** (1974), 205--212,
[doi:10.1016/0012-365X(74)90002-8](https://doi.org/10.1016/0012-365X(74)90002-8).

- **[Gavril1974]** F.~Gavril,
*The intersection graphs of subtrees in trees are exactly the chordal graphs*,
J.\ Combin.\ Theory Ser.\ B **16** (1974), 47--56,
[doi:10.1016/0095-8956(74)90094-X](https://doi.org/10.1016/0095-8956(74)90094-X).

- **[GyarfasLehel1970]** A.~Gy\'arf\'as and J.~Lehel,
*A Helly-type problem in trees*,
in *Combinatorial Theory and Its Applications* (Balatonf\"ured, 1969),
Colloq.\ Math.\ Soc.\ J\'anos Bolyai, vol.~4, North-Holland, Amsterdam, 1970, pp.~571--584.

- **[IKLMMNSW2026]** F.~Illingworth, N.~Karol, C.-H.~Liu, P.~Micek, B.~Mohar, S.~Norin, R.~Steiner, and D.~R.~Wood,
*Iterated treewidth*,
preprint, `arXiv:2612.04784v1`, December 2026.
