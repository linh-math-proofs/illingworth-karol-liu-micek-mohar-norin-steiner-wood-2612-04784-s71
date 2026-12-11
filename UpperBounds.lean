module

public import Defs
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

@[expose] public section

namespace IKLMMNSW2612S71

/-! ### Monotonicity, Lemma 7.2 Upper Bound, and Path-Interval Connectedness -/

lemma hasItwStarLe_mono_succ {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    ∀ S : Set V, HasIteratedTreewidthStarLe G k S → HasIteratedTreewidthStarLe G (k + 1) S := by
  induction k with
  | zero =>
    intro S h
    exact Or.inl h
  | succ k ih =>
    intro S h
    rcases h with hcl | ⟨m, T, B, hT, hsub, hedge, hconn, hbags⟩
    · exact Or.inl hcl
    · exact Or.inr ⟨m, T, B, hT, hsub, hedge, hconn, fun x => ih (B x) (hbags x)⟩

lemma hasItwStarLe_mono {V : Type*} (G : SimpleGraph V) {k k' : ℕ} (hle : k ≤ k') (S : Set V)
    (h : HasIteratedTreewidthStarLe G k S) : HasIteratedTreewidthStarLe G k' S := by
  induction hle with
  | refl => exact h
  | @step m _ ih => exact hasItwStarLe_mono_succ G m S ih

lemma hasTreewidthLe_mono {V : Type*} (G : SimpleGraph V) {w w' : ℕ} (hle : w ≤ w')
    (htw : HasTreewidthLe G w) : HasTreewidthLe G w' := by
  obtain ⟨m, T, B, hT, hedge, hconn, hcard⟩ := htw
  exact ⟨m, T, B, hT, hedge, hconn, fun x => (hcard x).trans (Nat.add_le_add_right hle 1)⟩

def starTree (r : ℕ) : SimpleGraph (Fin (r + 1)) where
  Adj a b := (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

lemma starTree_reach_zero (r : ℕ) (w : Fin (r + 1)) : (starTree r).Reachable 0 w := by
  by_cases hw : w = 0
  · subst hw
    exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hw⟩)

lemma starTree_connected (r : ℕ) : (starTree r).Connected :=
  (SimpleGraph.connected_iff _).mpr
    ⟨fun a b => (starTree_reach_zero r a).symm.trans (starTree_reach_zero r b), ⟨0⟩⟩

lemma starTree_isTree (r : ℕ) : (starTree r).IsTree := by
  refine ⟨starTree_connected r, SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  intro a b hab
  rw [SimpleGraph.isBridge_iff]
  rcases hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · subst ha
    rintro hreach
    obtain ⟨p⟩ := hreach.symm
    cases p with
    | nil => exact hb rfl
    | @cons _ w _ hstep _ =>
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hstep
      have hw : w = 0 := by
        rcases hstep.1 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact False.elim (hb h1)
        · exact h1
      subst hw
      exact hstep.2 Sym2.eq_swap
  · subst hb
    rintro hreach
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => exact ha rfl
    | @cons _ w _ hstep _ =>
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hstep
      have hw : w = 0 := by
        rcases hstep.1 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact False.elim (ha h1)
        · exact h1
      subst hw
      exact hstep.2 rfl

lemma connected_induce_singleton {X : Type*} (T : SimpleGraph X) {S : Set X} {z : X}
    (hS : S = {z}) : (T.induce S).Connected := by
  subst hS
  refine (SimpleGraph.connected_iff _).mpr ⟨fun a b => ?_, ⟨⟨z, Set.mem_singleton z⟩⟩⟩
  have hab : a = b := Subtype.ext (a.2.trans b.2.symm)
  subst hab
  exact SimpleGraph.Reachable.refl a

lemma connected_induce_univ {X : Type*} {T : SimpleGraph X} (hT : T.Connected) :
    (T.induce (Set.univ : Set X)).Connected := by
  let f : T →g T.induce (Set.univ : Set X) :=
    { toFun := fun x => ⟨x, trivial⟩
      map_rel' := fun h => h }
  exact hT.map f (fun ⟨x, _⟩ => ⟨x, rfl⟩)

lemma connected_induce_starTree_of_zero_mem {r : ℕ} {A : Set (Fin (r + 1))}
    (h0 : (0 : Fin (r + 1)) ∈ A) : ((starTree r).induce A).Connected := by
  refine (SimpleGraph.connected_iff _).mpr ⟨fun x y => ?_, ⟨⟨0, h0⟩⟩⟩
  have hx : ((starTree r).induce A).Reachable ⟨0, h0⟩ x := by
    by_cases hxz : x.1 = 0
    · have heqx : (⟨0, h0⟩ : ↑A) = x := Subtype.ext hxz.symm
      rw [heqx]
    · exact SimpleGraph.Adj.reachable (show (starTree r).Adj 0 x.1 from Or.inl ⟨rfl, hxz⟩)
  have hy : ((starTree r).induce A).Reachable ⟨0, h0⟩ y := by
    by_cases hyz : y.1 = 0
    · have heqy : (⟨0, h0⟩ : ↑A) = y := Subtype.ext hyz.symm
      rw [heqy]
    · exact SimpleGraph.Adj.reachable (show (starTree r).Adj 0 y.1 from Or.inl ⟨rfl, hyz⟩)
  exact hx.symm.trans hy

lemma isClique_insert_dominant {V : Type*} (G : SimpleGraph V) (v : V) {S : Set V}
    (hdom : ∀ u ∈ S, u ≠ v → G.Adj v u) (hcl : G.IsClique S) : G.IsClique (insert v S) := by
  intro a ha b hb hne
  rcases Set.mem_insert_iff.mp ha with rfl | haS <;>
    rcases Set.mem_insert_iff.mp hb with rfl | hbS
  · exact False.elim (hne rfl)
  · exact hdom b hbS hne.symm
  · exact (hdom a haS hne).symm
  · exact hcl haS hbS hne

lemma hasItwStarLe_insert_dominant {V : Type*} (G : SimpleGraph V) (v : V) (k : ℕ) :
    ∀ {S : Set V}, (∀ u ∈ S, u ≠ v → G.Adj v u) →
      HasIteratedTreewidthStarLe G k S → HasIteratedTreewidthStarLe G k (insert v S) := by
  induction k with
  | zero =>
    intro S hdom hcl
    exact isClique_insert_dominant G v hdom hcl
  | succ k ih =>
    intro S hdom h
    rcases h with hcl | ⟨m, T, B, hT, hsub, hedge, hconn, hbags⟩
    · exact Or.inl (isClique_insert_dominant G v hdom hcl)
    · refine Or.inr ⟨m, T, fun x => insert v (B x), hT,
        fun x => Set.insert_subset_insert (hsub x), ?_, ?_, ?_⟩
      · intro u w hu hw hadj
        have hne : u ≠ w := G.ne_of_adj hadj
        rcases Set.mem_insert_iff.mp hu with rfl | huS <;>
          rcases Set.mem_insert_iff.mp hw with rfl | hwS
        · exact False.elim (hne rfl)
        · obtain ⟨⟨x, hwx⟩⟩ := (hconn w hwS).nonempty
          exact ⟨x, Set.mem_insert u _, Set.mem_insert_of_mem u hwx⟩
        · obtain ⟨⟨x, hux⟩⟩ := (hconn u huS).nonempty
          exact ⟨x, Set.mem_insert_of_mem w hux, Set.mem_insert w _⟩
        · obtain ⟨x, hux, hwx⟩ := hedge huS hwS hadj
          exact ⟨x, Set.mem_insert_of_mem v hux, Set.mem_insert_of_mem v hwx⟩
      · intro w hw
        by_cases hwv : w = v
        · subst hwv
          have hset : {x : Fin m | w ∈ insert w (B x)} = Set.univ := by
            ext x; simp
          rw [hset]
          exact connected_induce_univ hT.connected
        · have hwS : w ∈ S := (Set.mem_insert_iff.mp hw).resolve_left hwv
          have hset : {x : Fin m | w ∈ insert v (B x)} = {x : Fin m | w ∈ B x} := by
            ext x; simp [hwv]
          rw [hset]
          exact hconn w hwS
      · intro x
        exact ih (fun u hu hne => hdom u (hsub x hu) hne) (hbags x)

lemma hasItwStarLe_finset_half {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ (s : ℕ) (U : Finset (Fin n)),
      U.card ≤ s → HasIteratedTreewidthStarLe G (s / 2) (U : Set (Fin n))
  | 0, U, hcard => by
    intro a ha b _ _
    have hmem : a ∈ U := ha
    have hemp : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    rw [hemp] at hmem
    exact False.elim (Finset.notMem_empty a hmem)
  | 1, U, hcard => by
    intro a ha b hb hne
    have hsub : ({a, b} : Finset (Fin n)) ⊆ U := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzb
      · exact ha
      · exact Finset.mem_singleton.mp hzb ▸ hb
    have h2 : 2 ≤ U.card := by
      have hp : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hne
      exact hp ▸ Finset.card_le_card hsub
    omega
  | s + 2, U, hcard => by
    classical
    have hdiv : (s + 2) / 2 = s / 2 + 1 := by omega
    rw [hdiv]
    by_cases hcl : G.IsClique (U : Set (Fin n))
    · exact Or.inl hcl
    · have hex : ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ ¬ G.Adj a b := by
        unfold SimpleGraph.IsClique Set.Pairwise at hcl
        push Not at hcl
        obtain ⟨a, ha, b, hb, hne, hna⟩ := hcl
        exact ⟨a, ha, b, hb, hne, hna⟩
      obtain ⟨a, haU, b, hbU, hab_ne, hnot_adj⟩ := hex
      let R : Finset (Fin n) := (U.erase a).erase b
      have hb_er : b ∈ U.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hbU⟩
      have hR_card : R.card ≤ s := by
        have hc1 : (U.erase a).card = U.card - 1 := Finset.card_erase_of_mem haU
        have hc2 : R.card = (U.erase a).card - 1 := Finset.card_erase_of_mem hb_er
        omega
      have hmem_R : ∀ z : Fin n, z ∈ R ↔ z ∈ U ∧ z ≠ a ∧ z ≠ b := by
        intro z
        simp only [R, Finset.mem_erase]
        tauto
      let Na : Finset (Fin n) := R.filter (fun r => G.Adj a r)
      let Nb : Finset (Fin n) := R.filter (fun r => G.Adj b r)
      have hR_itw : HasIteratedTreewidthStarLe G (s / 2) (R : Set (Fin n)) :=
        hasItwStarLe_finset_half G s R hR_card
      have hNa_itw : HasIteratedTreewidthStarLe G (s / 2) (insert a (Na : Set (Fin n))) := by
        refine hasItwStarLe_insert_dominant G a (s / 2) ?_
          (hasItwStarLe_finset_half G s Na ((Finset.card_filter_le _ _).trans hR_card))
        intro u hu _
        exact (Finset.mem_filter.mp hu).2
      have hNb_itw : HasIteratedTreewidthStarLe G (s / 2) (insert b (Nb : Set (Fin n))) := by
        refine hasItwStarLe_insert_dominant G b (s / 2) ?_
          (hasItwStarLe_finset_half G s Nb ((Finset.card_filter_le _ _).trans hR_card))
        intro u hu _
        exact (Finset.mem_filter.mp hu).2
      let B : Fin 3 → Set (Fin n) := fun z =>
        if z = 0 then (R : Set (Fin n))
        else if z = 1 then insert a (Na : Set (Fin n))
        else insert b (Nb : Set (Fin n))
      refine Or.inr ⟨3, starTree 2, B, starTree_isTree 2, ?_, ?_, ?_, ?_⟩
      · intro z v hv
        dsimp [B] at hv
        split_ifs at hv with hz0 hz1
        · exact (hmem_R v).mp hv |>.1
        · rcases Set.mem_insert_iff.mp hv with rfl | hvNa
          · exact haU
          · exact (hmem_R v).mp (Finset.mem_filter.mp hvNa).1 |>.1
        · rcases Set.mem_insert_iff.mp hv with rfl | hvNb
          · exact hbU
          · exact (hmem_R v).mp (Finset.mem_filter.mp hvNb).1 |>.1
      · intro u w hu hw hadj
        have huw_ne : u ≠ w := G.ne_of_adj hadj
        by_cases hua : u = a
        · subst hua
          have hwb : w ≠ b := fun h => by subst h; exact hnot_adj hadj
          have hwNa : w ∈ (Na : Set (Fin n)) :=
            Finset.mem_filter.mpr ⟨(hmem_R w).mpr ⟨hw, huw_ne.symm, hwb⟩, hadj⟩
          exact ⟨1, by simp [B], by simp [B, hwNa]⟩
        · by_cases hwa : w = a
          · subst hwa
            have hub : u ≠ b := fun h => by subst h; exact hnot_adj hadj.symm
            have huNa : u ∈ (Na : Set (Fin n)) :=
              Finset.mem_filter.mpr ⟨(hmem_R u).mpr ⟨hu, hua, hub⟩, hadj.symm⟩
            exact ⟨1, by simp [B, huNa], by simp [B]⟩
          · by_cases hub : u = b
            · subst hub
              have hwNb : w ∈ (Nb : Set (Fin n)) :=
                Finset.mem_filter.mpr ⟨(hmem_R w).mpr ⟨hw, hwa, huw_ne.symm⟩, hadj⟩
              exact ⟨2, by simp [B], by simp [B, hwNb]⟩
            · by_cases hwb : w = b
              · subst hwb
                have huNb : u ∈ (Nb : Set (Fin n)) :=
                  Finset.mem_filter.mpr ⟨(hmem_R u).mpr ⟨hu, hua, hub⟩, hadj.symm⟩
                exact ⟨2, by simp [B, huNb], by simp [B]⟩
              · have huR : u ∈ (R : Set (Fin n)) := (hmem_R u).mpr ⟨hu, hua, hub⟩
                have hwR : w ∈ (R : Set (Fin n)) := (hmem_R w).mpr ⟨hw, hwa, hwb⟩
                exact ⟨0, by simp [B, huR], by simp [B, hwR]⟩
      · intro v hv
        by_cases hva : v = a
        · subst hva
          have hsing : {x : Fin 3 | v ∈ B x} = {1} := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
            constructor
            · intro hvx
              dsimp [B] at hvx
              split_ifs at hvx with hx0 hx1
              · exact False.elim (((hmem_R v).mp hvx).2.1 rfl)
              · exact hx1
              · rcases Set.mem_insert_iff.mp hvx with hvb | hvNb
                · exact False.elim (hab_ne hvb)
                · exact False.elim (((hmem_R v).mp (Finset.mem_filter.mp hvNb).1).2.1 rfl)
            · rintro rfl
              simp [B]
          exact connected_induce_singleton (starTree 2) hsing
        · by_cases hvb : v = b
          · subst hvb
            have hsing : {x : Fin 3 | v ∈ B x} = {2} := by
              ext x
              simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
              constructor
              · intro hvx
                dsimp [B] at hvx
                split_ifs at hvx with hx0 hx1
                · exact False.elim (((hmem_R v).mp hvx).2.2 rfl)
                · rcases Set.mem_insert_iff.mp hvx with hva' | hvNa
                  · exact False.elim (hab_ne hva'.symm)
                  · exact False.elim (((hmem_R v).mp (Finset.mem_filter.mp hvNa).1).2.2 rfl)
                · apply Fin.ext
                  have hne0 : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
                  have hne1 : x.val ≠ 1 := fun h => hx1 (Fin.ext h)
                  omega
              · rintro rfl
                simp [B]
            exact connected_induce_singleton (starTree 2) hsing
          · have hvR : v ∈ (R : Set (Fin n)) := (hmem_R v).mpr ⟨hv, hva, hvb⟩
            exact connected_induce_starTree_of_zero_mem (by simp [B, hvR])
      · intro z
        dsimp [B]
        split_ifs with hz0 hz1
        · exact hR_itw
        · exact hNa_itw
        · exact hNb_itw

theorem lemma_7_2_upper (w n : ℕ) (G : SimpleGraph (Fin n))
    (htw : HasTreewidthLe G w) :
    HasIteratedTreewidthStarLe G ((w + 3) / 2) Set.univ := by
  obtain ⟨m, T, B, hT, hedge, hconn, hcard⟩ := htw
  have hdiv : (w + 3) / 2 = (w + 1) / 2 + 1 := by omega
  rw [hdiv]
  refine Or.inr ⟨m, T, fun x => (B x : Set (Fin n)), hT, fun _ => Set.subset_univ _, ?_, ?_, ?_⟩
  · intro u v _ _ hadj
    exact hedge hadj
  · intro v _
    exact hconn v
  · intro x
    exact hasItwStarLe_finset_half G (w + 1) (B x) (hcard x)

/-! ### Path-Interval Connectedness and Bag Size Helper -/

lemma pathGraph_induce_Icc_connected {m lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < m) :
    ((SimpleGraph.pathGraph m).induce {x : Fin m | lo ≤ x.val ∧ x.val ≤ hi}).Connected := by
  let S : Set (Fin m) := {x : Fin m | lo ≤ x.val ∧ x.val ≤ hi}
  let x₀ : ↑S := ⟨⟨lo, by omega⟩, le_rfl, hlo⟩
  have reach_step : ∀ (d : ℕ) (hd : lo + d ≤ hi),
      ((SimpleGraph.pathGraph m).induce S).Reachable x₀
        ⟨⟨lo + d, by omega⟩, Nat.le_add_right lo d, hd⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd
      have heq : (⟨⟨lo + 0, by omega⟩, Nat.le_add_right lo 0, hd⟩ : ↑S) = x₀ :=
        Subtype.ext (Fin.ext (by show lo + 0 = lo; omega))
      rw [heq]
    | succ d ih =>
      intro hd
      have hd' : lo + d ≤ hi := by omega
      let u : ↑S := ⟨⟨lo + d, by omega⟩, Nat.le_add_right lo d, hd'⟩
      let v : ↑S := ⟨⟨lo + (d + 1), by omega⟩, Nat.le_add_right lo (d + 1), hd⟩
      have hadj : ((SimpleGraph.pathGraph m).induce S).Adj u v := by
        show (SimpleGraph.pathGraph m).Adj u.1 v.1
        rw [SimpleGraph.pathGraph_adj]
        exact Or.inl (by show (lo + d) + 1 = lo + (d + 1); omega)
      exact (ih hd').trans hadj.reachable
  have reach_all : ∀ y : ↑S, ((SimpleGraph.pathGraph m).induce S).Reachable x₀ y := by
    intro y
    have hy_lo : lo ≤ y.1.val := y.2.1
    have hy_hi : y.1.val ≤ hi := y.2.2
    have hd : lo + (y.1.val - lo) ≤ hi := by omega
    have h := reach_step (y.1.val - lo) hd
    have heq :
        (⟨⟨lo + (y.1.val - lo), by omega⟩, Nat.le_add_right lo (y.1.val - lo), hd⟩ : ↑S) = y :=
      Subtype.ext (Fin.ext (by show lo + (y.1.val - lo) = y.1.val; omega))
    exact heq ▸ h
  exact (SimpleGraph.connected_iff _).mpr
    ⟨fun a b => (reach_all a).symm.trans (reach_all b), ⟨x₀⟩⟩

lemma card_quad_le {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤ 4 := by
  have h1 : ({c, d} : Finset α).card ≤ 2 := by
    have := Finset.card_insert_le c ({d} : Finset α)
    rw [Finset.card_singleton] at this
    exact this
  have h2 : ({b, c, d} : Finset α).card ≤ 3 :=
    (Finset.card_insert_le b {c, d}).trans (Nat.add_le_add_right h1 1)
  exact (Finset.card_insert_le a {b, c, d}).trans (Nat.add_le_add_right h2 1)

end IKLMMNSW2612S71
