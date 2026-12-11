module

public import Defs
public import TreeHelly
public import UpperBounds

@[expose] public section

namespace IKLMMNSW2612S71

/-! ### Section 1: Explicit 22-Vertex Witness `G22` (50 Edges) -/

def diodeUpper (a b : ℕ) : Bool :=
  (a == 0 && (b == 1 || b == 3 || b == 7 || b == 8 || b == 9 || b == 10)) ||
  (a == 1 && (b == 4 || b == 5 || b == 6 || b == 9 || b == 10)) ||
  (a == 2 && (b == 3 || b == 4 || b == 5 || b == 6 || b == 7 || b == 8 || b == 9 || b == 10)) ||
  (a == 3 && (b == 4 || b == 5)) ||
  (a == 6 && (b == 7 || b == 8))

def g22Upper (a b : ℕ) : Bool :=
  (b < 11 && diodeUpper a b) ||
  (11 ≤ a && diodeUpper (a - 11) (b - 11)) ||
  ((a == 0 || a == 2) && (b == 11 || b == 13))

def g22AdjBool (i j : Fin 22) : Bool :=
  g22Upper i.val j.val || g22Upper j.val i.val

lemma diodeUpper_lt {a b : ℕ} (h : diodeUpper a b = true) : a < b := by
  simp only [diodeUpper, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  omega

lemma g22Upper_lt {a b : ℕ} (h : g22Upper a b = true) : a < b := by
  simp only [g22Upper, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (⟨_, hd⟩ | ⟨ha, hd⟩) | ⟨ha, hb⟩
  · exact diodeUpper_lt hd
  · have hlt := diodeUpper_lt hd
    omega
  · omega

def G22 : SimpleGraph (Fin 22) where
  Adj i j := g22AdjBool i j = true
  symm := ⟨fun i j h => by
    dsimp only [g22AdjBool] at h ⊢
    rw [Bool.or_comm]
    exact h⟩
  loopless := ⟨fun i h => by
    dsimp only [g22AdjBool] at h
    rw [Bool.or_self] at h
    exact Nat.lt_irrefl i.val (g22Upper_lt h)⟩

instance : DecidableRel G22.Adj :=
  fun i j => inferInstanceAs (Decidable (g22AdjBool i j = true))

/-! ### Section 2: Explicit 17-Bag Width-3 Path-Decomposition (`tw(G22) ≤ 3`) -/

def quadBag (a b c d : Fin 22) : Finset (Fin 22) := {a, b, c, d}

def quadMemBool (v a b c d : Fin 22) : Bool :=
  (v == a) || (v == b) || (v == c) || (v == d)

lemma mem_quadBag_iff (v a b c d : Fin 22) :
    v ∈ quadBag a b c d ↔ quadMemBool v a b c d = true := by
  simp only [quadBag, quadMemBool, Finset.mem_insert, Finset.mem_singleton,
    Bool.or_eq_true, beq_iff_eq, or_assoc]

def bagQuad (x : Fin 17) : Fin 22 × Fin 22 × Fin 22 × Fin 22 :=
  if x.val == 0 then (4, 1, 2, 3)
  else if x.val == 1 then (5, 1, 2, 3)
  else if x.val == 2 then (0, 1, 2, 3)
  else if x.val == 3 then (0, 1, 2, 9)
  else if x.val == 4 then (0, 1, 2, 10)
  else if x.val == 5 then (0, 1, 2, 6)
  else if x.val == 6 then (7, 0, 2, 6)
  else if x.val == 7 then (8, 0, 2, 6)
  else if x.val == 8 then (0, 2, 11, 13)
  else if x.val == 9 then (19, 11, 13, 17)
  else if x.val == 10 then (18, 11, 13, 17)
  else if x.val == 11 then (11, 12, 13, 17)
  else if x.val == 12 then (11, 12, 13, 21)
  else if x.val == 13 then (11, 12, 13, 20)
  else if x.val == 14 then (11, 12, 13, 14)
  else if x.val == 15 then (16, 12, 13, 14)
  else (15, 12, 13, 14)

def B22 (x : Fin 17) : Finset (Fin 22) :=
  let q := bagQuad x
  quadBag q.1 q.2.1 q.2.2.1 q.2.2.2

def b22MemBool (x : Fin 17) (v : Fin 22) : Bool :=
  let q := bagQuad x
  quadMemBool v q.1 q.2.1 q.2.2.1 q.2.2.2

lemma mem_B22_bool (x : Fin 17) (v : Fin 22) :
    v ∈ B22 x ↔ b22MemBool x v = true :=
  mem_quadBag_iff v (bagQuad x).1 (bagQuad x).2.1 (bagQuad x).2.2.1 (bagQuad x).2.2.2

def lo22 (v : Fin 22) : ℕ :=
  if v.val == 0 then 2
  else if v.val == 1 then 0
  else if v.val == 2 then 0
  else if v.val == 3 then 0
  else if v.val == 4 then 0
  else if v.val == 5 then 1
  else if v.val == 6 then 5
  else if v.val == 7 then 6
  else if v.val == 8 then 7
  else if v.val == 9 then 3
  else if v.val == 10 then 4
  else if v.val == 11 then 8
  else if v.val == 12 then 11
  else if v.val == 13 then 8
  else if v.val == 14 then 14
  else if v.val == 15 then 16
  else if v.val == 16 then 15
  else if v.val == 17 then 9
  else if v.val == 18 then 10
  else if v.val == 19 then 9
  else if v.val == 20 then 13
  else 12

def hi22 (v : Fin 22) : ℕ :=
  if v.val == 0 then 8
  else if v.val == 1 then 5
  else if v.val == 2 then 8
  else if v.val == 3 then 2
  else if v.val == 4 then 0
  else if v.val == 5 then 1
  else if v.val == 6 then 7
  else if v.val == 7 then 6
  else if v.val == 8 then 7
  else if v.val == 9 then 3
  else if v.val == 10 then 4
  else if v.val == 11 then 14
  else if v.val == 12 then 16
  else if v.val == 13 then 16
  else if v.val == 14 then 16
  else if v.val == 15 then 16
  else if v.val == 16 then 15
  else if v.val == 17 then 11
  else if v.val == 18 then 10
  else if v.val == 19 then 9
  else if v.val == 20 then 13
  else 12

lemma lo22_le_hi22 : ∀ v : Fin 22, lo22 v ≤ hi22 v ∧ hi22 v < 17 := by
  decide

lemma b22MemBool_iff_Icc :
    ∀ (x : Fin 17) (v : Fin 22), b22MemBool x v = true ↔ lo22 v ≤ x.val ∧ x.val ≤ hi22 v := by
  decide

lemma mem_B22_iff (x : Fin 17) (v : Fin 22) :
    v ∈ B22 x ↔ lo22 v ≤ x.val ∧ x.val ≤ hi22 v :=
  (mem_B22_bool x v).trans (b22MemBool_iff_Icc x v)

lemma g22_edge_interval_meet :
    ∀ u v : Fin 22, g22AdjBool u v = true → lo22 u ≤ hi22 v ∧ lo22 v ≤ hi22 u := by
  decide

lemma card_B22_le (x : Fin 17) : (B22 x).card ≤ 4 :=
  card_quad_le (bagQuad x).1 (bagQuad x).2.1 (bagQuad x).2.2.1 (bagQuad x).2.2.2

theorem hasTreewidthLe_G22_three : HasTreewidthLe G22 3 := by
  refine ⟨17, SimpleGraph.pathGraph 17, B22, SimpleGraph.isTree_pathGraph_add_one 16, ?_, ?_, card_B22_le⟩
  · intro u v hadj
    obtain ⟨hu_lo, hu_hi⟩ := lo22_le_hi22 u
    obtain ⟨hv_lo, hv_hi⟩ := lo22_le_hi22 v
    obtain ⟨huv, hvu⟩ := g22_edge_interval_meet u v hadj
    let x : Fin 17 := ⟨max (lo22 u) (lo22 v), by omega⟩
    refine ⟨x, ?_, ?_⟩
    · rw [mem_B22_iff]
      show lo22 u ≤ max (lo22 u) (lo22 v) ∧ max (lo22 u) (lo22 v) ≤ hi22 u
      omega
    · rw [mem_B22_iff]
      show lo22 v ≤ max (lo22 u) (lo22 v) ∧ max (lo22 u) (lo22 v) ≤ hi22 v
      omega
  · intro v
    obtain ⟨hv_lo, hv_hi⟩ := lo22_le_hi22 v
    have hset : {x : Fin 17 | v ∈ B22 x} = {x : Fin 17 | lo22 v ≤ x.val ∧ x.val ≤ hi22 v} := by
      ext x
      exact mem_B22_iff x v
    rw [hset]
    exact pathGraph_induce_Icc_connected hv_lo hv_hi

/-! ### Section 3: Lower Bound `¬ HasIteratedTreewidthStarLe G22 2 Set.univ` -/

theorem not_hasItwStarLe_G22_two : ¬ HasIteratedTreewidthStarLe G22 2 Set.univ := by
  intro h
  rcases h with hcl | ⟨m, T, B, hT, _, hedge_raw, hconn_raw, hbags⟩
  · have h02_adj : G22.Adj 0 2 := hcl (Set.mem_univ 0) (Set.mem_univ 2) (by decide)
    exact (by decide : ¬ G22.Adj 0 2) h02_adj
  · have hedge : ∀ ⦃a b : Fin 22⦄, G22.Adj a b → InSameBag B a b :=
      fun a b hab => hedge_raw (Set.mem_univ a) (Set.mem_univ b) hab
    have hconn : ∀ v : Fin 22, (T.induce {t : Fin m | v ∈ B t}).Connected :=
      fun v => hconn_raw v (Set.mem_univ v)
    have h_copy1 : InSameBag B 0 2 :=
      diode_forces_uw hT hedge hconn hbags
        (u := 0) (v := 1) (w := 2) (x1 := 3) (a1 := 4) (b1 := 5)
        (x2 := 6) (a2 := 7) (b2 := 8) (c1 := 9) (c2 := 10)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    have h_copy2 : InSameBag B 11 13 :=
      diode_forces_uw hT hedge hconn hbags
        (u := 11) (v := 12) (w := 13) (x1 := 14) (a1 := 15) (b1 := 16)
        (x2 := 17) (a2 := 18) (b2 := 19) (c1 := 20) (c2 := 21)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    have h_bridge : IsInducedC4 G22 0 11 2 13 := by decide
    exact c4_nand hT hedge hconn hbags h_bridge ⟨h_copy1, h_copy2⟩

/-! ### Section 4: Closing Target `OddTreewidthIteratedTreewidthTight` (`answer = true`) -/

def answer : Bool := true

theorem oddTreewidthIteratedTreewidthTight_holds : OddTreewidthIteratedTreewidthTight := by
  refine ⟨3, 22, G22, ⟨1, rfl⟩, le_refl 3, hasTreewidthLe_G22_three, ?_, ?_, ?_⟩
  · intro w' hw' htw'
    have hitw' := lemma_7_2_upper w' 22 G22 htw'
    have hle : (w' + 3) / 2 ≤ 2 := by omega
    exact not_hasItwStarLe_G22_two (hasItwStarLe_mono G22 hle Set.univ hitw')
  · exact lemma_7_2_upper 3 22 G22 hasTreewidthLe_G22_three
  · intro k' hk' hitw'
    have hle : k' ≤ 2 := by omega
    exact not_hasItwStarLe_G22_two (hasItwStarLe_mono G22 hle Set.univ hitw')

theorem main_target :
    if answer then OddTreewidthIteratedTreewidthTight else ¬ OddTreewidthIteratedTreewidthTight :=
  oddTreewidthIteratedTreewidthTight_holds

end IKLMMNSW2612S71
