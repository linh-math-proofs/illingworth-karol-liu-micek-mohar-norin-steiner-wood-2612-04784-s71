module

public import Defs
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

@[expose] public section

namespace IKLMMNSW2612S71

/-! ### Subtree Convexity, Helly Property, and Cycle Chordality in Finite Trees -/

lemma isPath_support_subset_of_induce_connected {X : Type*} {T : SimpleGraph X} (hT : T.IsTree)
    {S : Set X} (hS : (T.induce S).Connected) {a b : X} (ha : a ∈ S) (hb : b ∈ S)
    {p : T.Walk a b} (hp : p.IsPath) :
    ∀ z ∈ p.support, z ∈ S := by
  obtain ⟨q, hq⟩ := hS.exists_isPath ⟨a, ha⟩ ⟨b, hb⟩
  let emb := SimpleGraph.Embedding.induce (G := T) S
  have hq' : (q.map emb.toHom).IsPath := hq.map emb.injective
  have hpq : p = q.map emb.toHom := (hT.existsUnique_path a b).unique hp hq'
  intro z hz
  have hz' : z ∈ (q.support).map emb.toHom := by
    rw [← SimpleGraph.Walk.support_map]
    exact hpq ▸ hz
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz'
  exact x.2

lemma induce_inter_connected {X : Type*} {T : SimpleGraph X} (hT : T.IsTree)
    {A B : Set X} (hA : (T.induce A).Connected) (hB : (T.induce B).Connected)
    (hAB : ∃ x, x ∈ A ∧ x ∈ B) :
    (T.induce (A ∩ B)).Connected := by
  obtain ⟨x₀, hxA, hxB⟩ := hAB
  refine (SimpleGraph.connected_iff _).mpr ⟨fun u v => ?_, ⟨⟨x₀, hxA, hxB⟩⟩⟩
  have huA : u.1 ∈ A := u.2.1
  have hvA : v.1 ∈ A := v.2.1
  obtain ⟨q, hq⟩ := hA.exists_isPath ⟨u.1, huA⟩ ⟨v.1, hvA⟩
  let emb := SimpleGraph.Embedding.induce (G := T) A
  let p := q.map emb.toHom
  have hp : p.IsPath := hq.map emb.injective
  have hsuppA : ∀ z ∈ p.support, z ∈ A := by
    intro z hz
    have hz' : z ∈ (q.support).map emb.toHom := by
      rw [← SimpleGraph.Walk.support_map]
      exact hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz'
    exact w.2
  have hsuppB : ∀ z ∈ p.support, z ∈ B :=
    isPath_support_subset_of_induce_connected hT hB u.2.2 v.2.2 hp
  have hsuppAB : ∀ z ∈ p.support, z ∈ A ∩ B := fun z hz => ⟨hsuppA z hz, hsuppB z hz⟩
  exact ⟨(p.induce (A ∩ B) hsuppAB).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩

lemma induce_union_connected {X : Type*} {T : SimpleGraph X}
    {A B : Set X} (hA : (T.induce A).Connected) (hB : (T.induce B).Connected)
    (hAB : ∃ x, x ∈ A ∧ x ∈ B) :
    (T.induce (A ∪ B)).Connected := by
  obtain ⟨x₀, hxA, hxB⟩ := hAB
  let homA : T.induce A →g T.induce (A ∪ B) :=
    { toFun := fun z => ⟨z.1, Or.inl z.2⟩
      map_rel' := fun h => h }
  let homB : T.induce B →g T.induce (A ∪ B) :=
    { toFun := fun z => ⟨z.1, Or.inr z.2⟩
      map_rel' := fun h => h }
  have reach_x₀ : ∀ u : ↑(A ∪ B), (T.induce (A ∪ B)).Reachable ⟨x₀, Or.inl hxA⟩ u := by
    intro u
    rcases u.2 with huA | huB
    · have h := (hA ⟨x₀, hxA⟩ ⟨u.1, huA⟩).map homA
      have heq : homA ⟨u.1, huA⟩ = u := Subtype.ext rfl
      exact heq ▸ h
    · have h := (hB ⟨x₀, hxB⟩ ⟨u.1, huB⟩).map homB
      have heq1 : homB ⟨x₀, hxB⟩ = ⟨x₀, Or.inl hxA⟩ := Subtype.ext rfl
      have heq2 : homB ⟨u.1, huB⟩ = u := Subtype.ext rfl
      exact heq1 ▸ heq2 ▸ h
  exact (SimpleGraph.connected_iff _).mpr
    ⟨fun u v => (reach_x₀ u).symm.trans (reach_x₀ v), ⟨⟨x₀, Or.inl hxA⟩⟩⟩

lemma exists_median_on_paths {X : Type*} {T : SimpleGraph X} {y : X} :
    ∀ {z x : X} (r : T.Walk z x) {pxy : T.Walk x y},
      pxy.IsPath → r.IsPath →
      ∃ (m : X) (q : T.Walk y z),
        m ∈ r.support ∧
        m ∈ pxy.support ∧
        q.IsPath ∧
        m ∈ q.support ∧
        (∀ w ∈ q.support, w ∈ pxy.support ∨ w ∈ r.support) := by
  intro z x r
  induction r with
  | @nil u =>
    intro pxy hpxy _
    refine ⟨u, pxy.reverse, (SimpleGraph.Walk.nil : T.Walk u u).start_mem_support,
      pxy.start_mem_support, hpxy.reverse, pxy.reverse.end_mem_support, ?_⟩
    intro w hw
    exact Or.inl (by simpa [SimpleGraph.Walk.support_reverse] using hw)
  | @cons z z' x hadj rest ih =>
    intro pxy hpxy hr
    classical
    by_cases hz : z ∈ pxy.support
    · let q : T.Walk y z := (pxy.dropUntil z hz).reverse
      refine ⟨z, q, (SimpleGraph.Walk.cons hadj rest).start_mem_support, hz,
        (hpxy.dropUntil hz).reverse, q.end_mem_support, ?_⟩
      intro w hw
      have hw' : w ∈ (pxy.dropUntil z hz).support := by
        simpa [q, SimpleGraph.Walk.support_reverse] using hw
      exact Or.inl (pxy.support_dropUntil_subset_support hz hw')
    · obtain ⟨hrest, hz_rest⟩ := (SimpleGraph.Walk.cons_isPath_iff hadj rest).mp hr
      obtain ⟨m, q', hm_rest, hm_xy, hq', hm_q', hsub_q'⟩ := ih hpxy hrest
      have hz_q' : z ∉ q'.support := by
        intro hzq
        rcases hsub_q' z hzq with h1 | h2
        · exact hz h1
        · exact hz_rest h2
      let q : T.Walk y z := q'.concat hadj.symm
      refine ⟨m, q, List.mem_cons_of_mem z hm_rest, hm_xy,
        hq'.concat hz_q' hadj.symm,
        SimpleGraph.Walk.support_subset_support_concat q' hadj.symm hm_q', ?_⟩
      intro w hw
      simp only [q, SimpleGraph.Walk.support_concat,
        List.mem_append, List.mem_singleton] at hw
      rcases hw with hw_q' | rfl
      · rcases hsub_q' w hw_q' with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem z h2)
      · exact Or.inr (SimpleGraph.Walk.cons hadj rest).start_mem_support

lemma helly_three {X : Type*} {T : SimpleGraph X} (hT : T.IsTree)
    {A B C : Set X}
    (hA : (T.induce A).Connected) (hB : (T.induce B).Connected) (hC : (T.induce C).Connected)
    (hAB : ∃ x, x ∈ A ∧ x ∈ B) (hBC : ∃ y, y ∈ B ∧ y ∈ C) (hCA : ∃ z, z ∈ C ∧ z ∈ A) :
    ∃ m, m ∈ A ∧ m ∈ B ∧ m ∈ C := by
  obtain ⟨x, hxA, hxB⟩ := hAB
  obtain ⟨y, hyB, hyC⟩ := hBC
  obtain ⟨z, hzC, hzA⟩ := hCA
  obtain ⟨pxy, hpxy, _⟩ := hT.existsUnique_path x y
  obtain ⟨rzx, hrzx, _⟩ := hT.existsUnique_path z x
  obtain ⟨pyz, hpyz, _⟩ := hT.existsUnique_path y z
  obtain ⟨m, q, hm_zx, hm_xy, hq, hm_q, _⟩ := exists_median_on_paths rzx hpxy hrzx
  have hq_eq : q = pyz := (hT.existsUnique_path y z).unique hq hpyz
  have hmA : m ∈ A := isPath_support_subset_of_induce_connected hT hA hzA hxA hrzx m hm_zx
  have hmB : m ∈ B := isPath_support_subset_of_induce_connected hT hB hxB hyB hpxy m hm_xy
  have hmC : m ∈ C :=
    isPath_support_subset_of_induce_connected hT hC hyC hzC hpyz m (hq_eq ▸ hm_q)
  exact ⟨m, hmA, hmB, hmC⟩

lemma helly_four {X : Type*} {T : SimpleGraph X} (hT : T.IsTree)
    {A B C D : Set X}
    (hA : (T.induce A).Connected) (hB : (T.induce B).Connected)
    (hC : (T.induce C).Connected) (hD : (T.induce D).Connected)
    (hAB : ∃ x, x ∈ A ∧ x ∈ B) (hAC : ∃ x, x ∈ A ∧ x ∈ C) (hAD : ∃ x, x ∈ A ∧ x ∈ D)
    (hBC : ∃ x, x ∈ B ∧ x ∈ C) (hBD : ∃ x, x ∈ B ∧ x ∈ D) (hCD : ∃ x, x ∈ C ∧ x ∈ D) :
    ∃ m, m ∈ A ∧ m ∈ B ∧ m ∈ C ∧ m ∈ D := by
  have hAB_conn : (T.induce (A ∩ B)).Connected := induce_inter_connected hT hA hB hAB
  obtain ⟨u, huA, huB, huC⟩ :=
    helly_three hT hA hB hC hAB hBC (let ⟨x, hxA, hxC⟩ := hAC; ⟨x, hxC, hxA⟩)
  obtain ⟨v, hvA, hvB, hvD⟩ :=
    helly_three hT hA hB hD hAB hBD (let ⟨x, hxA, hxD⟩ := hAD; ⟨x, hxD, hxA⟩)
  obtain ⟨m, ⟨hmA, hmB⟩, hmC, hmD⟩ :=
    helly_three hT hAB_conn hC hD ⟨u, ⟨huA, huB⟩, huC⟩ hCD ⟨v, hvD, ⟨hvA, hvB⟩⟩
  exact ⟨m, hmA, hmB, hmC, hmD⟩

lemma subtree_cycle_four {X : Type*} {T : SimpleGraph X} (hT : T.IsTree)
    {S₀ S₁ S₂ S₃ : Set X}
    (h0 : (T.induce S₀).Connected) (h1 : (T.induce S₁).Connected)
    (h2 : (T.induce S₂).Connected) (h3 : (T.induce S₃).Connected)
    (h01 : ∃ x, x ∈ S₀ ∧ x ∈ S₁) (h12 : ∃ x, x ∈ S₁ ∧ x ∈ S₂)
    (h23 : ∃ x, x ∈ S₂ ∧ x ∈ S₃) (h30 : ∃ x, x ∈ S₃ ∧ x ∈ S₀) :
    (∃ x, x ∈ S₀ ∧ x ∈ S₂) ∨ (∃ x, x ∈ S₁ ∧ x ∈ S₃) := by
  have h01_conn : (T.induce (S₀ ∪ S₁)).Connected := induce_union_connected h0 h1 h01
  obtain ⟨a, ha1, ha2⟩ := h12
  obtain ⟨b, hb3, hb0⟩ := h30
  obtain ⟨m, hm01, hm2, hm3⟩ :=
    helly_three hT h01_conn h2 h3 ⟨a, Or.inr ha1, ha2⟩ h23 ⟨b, hb3, Or.inl hb0⟩
  rcases hm01 with hm0 | hm1
  · exact Or.inl ⟨m, hm0, hm2⟩
  · exact Or.inr ⟨m, hm1, hm3⟩

lemma subtree_cycle_five {X : Type*} {T : SimpleGraph X} (hT : T.IsTree)
    {S₀ S₁ S₂ S₃ S₄ : Set X}
    (h0 : (T.induce S₀).Connected) (h1 : (T.induce S₁).Connected)
    (h2 : (T.induce S₂).Connected) (h3 : (T.induce S₃).Connected)
    (h4 : (T.induce S₄).Connected)
    (h01 : ∃ x, x ∈ S₀ ∧ x ∈ S₁) (h12 : ∃ x, x ∈ S₁ ∧ x ∈ S₂)
    (h23 : ∃ x, x ∈ S₂ ∧ x ∈ S₃) (h34 : ∃ x, x ∈ S₃ ∧ x ∈ S₄)
    (h40 : ∃ x, x ∈ S₄ ∧ x ∈ S₀) :
    (∃ x, x ∈ S₀ ∧ x ∈ S₂) ∨ (∃ x, x ∈ S₁ ∧ x ∈ S₃) ∨ (∃ x, x ∈ S₁ ∧ x ∈ S₄) := by
  have h34_conn : (T.induce (S₃ ∪ S₄)).Connected := induce_union_connected h3 h4 h34
  obtain ⟨a, ha2, ha3⟩ := h23
  obtain ⟨b, hb4, hb0⟩ := h40
  have hfour := subtree_cycle_four hT h0 h1 h2 h34_conn h01 h12
    ⟨a, ha2, Or.inl ha3⟩ ⟨b, Or.inr hb4, hb0⟩
  rcases hfour with h02 | ⟨m, hm1, hm3 | hm4⟩
  · exact Or.inl h02
  · exact Or.inr (Or.inl ⟨m, hm1, hm3⟩)
  · exact Or.inr (Or.inr ⟨m, hm1, hm4⟩)

/-! ### Induced-`C₄` XOR Law and Diode Forcing Lemma for Depth-2 Decompositions -/

def InSameBag {V : Type*} {m : ℕ} (B : Fin m → Set V) (a b : V) : Prop :=
  ∃ t : Fin m, a ∈ B t ∧ b ∈ B t

lemma inSameBag_symm {V : Type*} {m : ℕ} {B : Fin m → Set V} {a b : V}
    (h : InSameBag B a b) : InSameBag B b a :=
  let ⟨t, ha, hb⟩ := h
  ⟨t, hb, ha⟩

abbrev IsInducedC4 {V : Type*} (G : SimpleGraph V) (p r q s : V) : Prop :=
  G.Adj p r ∧ G.Adj r q ∧ G.Adj q s ∧ G.Adj s p ∧
  p ≠ q ∧ ¬ G.Adj p q ∧ r ≠ s ∧ ¬ G.Adj r s

lemma c4_or {V : Type*} {G : SimpleGraph V} {m : ℕ} {T : SimpleGraph (Fin m)}
    {B : Fin m → Set V} (hT : T.IsTree)
    (hedge : ∀ ⦃a b : V⦄, G.Adj a b → InSameBag B a b)
    (hconn : ∀ v : V, (T.induce {t : Fin m | v ∈ B t}).Connected)
    {p r q s : V} (hc4 : IsInducedC4 G p r q s) :
    InSameBag B p q ∨ InSameBag B r s := by
  rcases hc4 with ⟨hpr, hrq, hqs, hsp, _, _, _, _⟩
  exact subtree_cycle_four hT (hconn p) (hconn r) (hconn q) (hconn s)
    (hedge hpr) (hedge hrq) (hedge hqs) (hedge hsp)

lemma c4_nand {V : Type*} {G : SimpleGraph V} {m : ℕ} {T : SimpleGraph (Fin m)}
    {B : Fin m → Set V} (hT : T.IsTree)
    (hedge : ∀ ⦃a b : V⦄, G.Adj a b → InSameBag B a b)
    (hconn : ∀ v : V, (T.induce {t : Fin m | v ∈ B t}).Connected)
    (hbags : ∀ t : Fin m, HasIteratedTreewidthStarLe G 1 (B t))
    {p r q s : V} (hc4 : IsInducedC4 G p r q s) :
    ¬ (InSameBag B p q ∧ InSameBag B r s) := by
  rcases hc4 with ⟨hpr, hrq, hqs, hsp, hpq_ne, hpq_na, hrs_ne, hrs_na⟩
  rintro ⟨hpq, hrs⟩
  obtain ⟨t, hpB, hrB, hqB, hsB⟩ :=
    helly_four hT (hconn p) (hconn r) (hconn q) (hconn s)
      (hedge hpr) hpq (inSameBag_symm (hedge hsp))
      (hedge hrq) hrs (hedge hqs)
  rcases hbags t with hcl | ⟨m', T', B', hT', _, hedge', hconn', hcl'⟩
  · exact hpq_na (hcl hpB hqB hpq_ne)
  · have hfour := subtree_cycle_four hT'
      (hconn' p hpB) (hconn' r hrB) (hconn' q hqB) (hconn' s hsB)
      (hedge' hpB hrB hpr) (hedge' hrB hqB hrq)
      (hedge' hqB hsB hqs) (hedge' hsB hpB hsp)
    rcases hfour with ⟨y, hpy, hqy⟩ | ⟨y, hry, hsy⟩
    · exact hpq_na (hcl' y hpy hqy hpq_ne)
    · exact hrs_na (hcl' y hry hsy hrs_ne)

lemma diode_forces_uw {V : Type*} {G : SimpleGraph V} {m : ℕ} {T : SimpleGraph (Fin m)}
    {B : Fin m → Set V} (hT : T.IsTree)
    (hedge : ∀ ⦃a b : V⦄, G.Adj a b → InSameBag B a b)
    (hconn : ∀ v : V, (T.induce {t : Fin m | v ∈ B t}).Connected)
    (hbags : ∀ t : Fin m, HasIteratedTreewidthStarLe G 1 (B t))
    {u v w x1 a1 b1 x2 a2 b2 c1 c2 : V}
    (hc1 : IsInducedC4 G u c1 w c2)
    (hc2 : IsInducedC4 G v c1 w c2)
    (hc3 : IsInducedC4 G v a1 w b1)
    (hc4 : IsInducedC4 G v a1 x1 b1)
    (hc5 : IsInducedC4 G u a2 w b2)
    (hc6 : IsInducedC4 G u a2 x2 b2)
    (he1 : G.Adj u x1) (he2 : G.Adj x1 w) (he3 : G.Adj w x2)
    (he4 : G.Adj x2 v) (he5 : G.Adj v u) :
    InSameBag B u w := by
  by_contra huw
  have hc12 : InSameBag B c1 c2 := (c4_or hT hedge hconn hc1).resolve_left huw
  have hvw : ¬ InSameBag B v w := fun h => c4_nand hT hedge hconn hbags hc2 ⟨h, hc12⟩
  have hab1 : InSameBag B a1 b1 := (c4_or hT hedge hconn hc3).resolve_left hvw
  have hvx1 : ¬ InSameBag B v x1 := fun h => c4_nand hT hedge hconn hbags hc4 ⟨h, hab1⟩
  have hx1v : ¬ InSameBag B x1 v := fun h => hvx1 (inSameBag_symm h)
  have hab2 : InSameBag B a2 b2 := (c4_or hT hedge hconn hc5).resolve_left huw
  have hux2 : ¬ InSameBag B u x2 := fun h => c4_nand hT hedge hconn hbags hc6 ⟨h, hab2⟩
  have hc5_diag := subtree_cycle_five hT
    (hconn u) (hconn x1) (hconn w) (hconn x2) (hconn v)
    (hedge he1) (hedge he2) (hedge he3) (hedge he4) (hedge he5)
  have hx1x2 : InSameBag B x1 x2 := by
    rcases hc5_diag with h | h | h
    · exact False.elim (huw h)
    · exact h
    · exact False.elim (hx1v h)
  have hc4_final := subtree_cycle_four hT
    (hconn x1) (hconn u) (hconn v) (hconn x2)
    (hedge he1.symm) (hedge he5.symm) (hedge he4.symm) (inSameBag_symm hx1x2)
  rcases hc4_final with h | h
  · exact hx1v h
  · exact hux2 h

end IKLMMNSW2612S71
