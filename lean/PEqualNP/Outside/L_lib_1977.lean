import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1977

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

abbrev Bank (n : ℕ) := Bool → Fin n → Finset (Fin n)

def fits {n : ℕ} (M : Bank n) : Prop :=
  ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)

def unitVec (n : ℕ) (l : Fin (2 * n)) : List Bool :=
  List.ofFn (fun h : Fin (2 * n) => decide (h = l))

def makes {n : ℕ} (M : Bank n) (C : Circuit) : Prop :=
  ReadsBack (2 * n) C ∧
  (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
  ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
    (C.wires (unitVec n l)).getD w false =
      decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))

def wireLevel (n : ℕ) (C : Circuit) (h : ℕ) (level : ℕ → ℕ) : Prop :=
  (∀ w < 2 * n, level w = 0) ∧
  ∀ j < C.size, level (2 * n + j) ≤ h ∧
    ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j)

def shallow (n : ℕ) (C : Circuit) (h : ℕ) : Prop :=
  ∃ level : ℕ → ℕ, wireLevel n C h level

def isOr2 (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2

def targetLit {n : ℕ} (i j : Fin n) : Fin (2 * n) :=
  ⟨2 * j.val + (if j = i then 1 else 0), by
    split_ifs <;> omega⟩

lemma targetLit_injective {n : ℕ} (i : Fin n) : Function.Injective (targetLit i) := by
  intro j₁ j₂ h
  have hv : 2 * j₁.val + (if j₁ = i then 1 else 0) = 2 * j₂.val + (if j₂ = i then 1 else 0) :=
    congrArg Fin.val h
  apply Fin.ext
  split_ifs at hv <;> omega

def targetSet {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : Finset (Fin (2 * n)) :=
  S.image (targetLit i)

lemma mem_targetSet_iff {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (l : Fin (2 * n)) :
    l ∈ targetSet S i ↔ ∃ j ∈ S, l.val = 2 * j.val + (if j = i then 1 else 0) := by
  simp only [targetSet, Finset.mem_image, targetLit]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, hl⟩
    exact ⟨j, hj, Fin.ext hl.symm⟩

lemma card_targetSet {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (targetSet S i).card = S.card :=
  Finset.card_image_of_injective S (targetLit_injective i)

lemma card_targetSet_sdiff {n : ℕ} (S T : Finset (Fin n)) (i : Fin n) :
    (targetSet S i \ targetSet T i).card = (S \ T).card := by
  have heq : targetSet S i \ targetSet T i = targetSet (S \ T) i := by
    ext l
    simp only [targetSet, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨j, hjS, rfl⟩, hnot⟩
      exact ⟨j, ⟨hjS, fun hjT => hnot ⟨j, hjT, rfl⟩⟩, rfl⟩
    · rintro ⟨j, ⟨hjS, hjT⟩, rfl⟩
      refine ⟨⟨j, hjS, rfl⟩, ?_⟩
      rintro ⟨j', hj'T, heq'⟩
      exact hjT (targetLit_injective i heq' ▸ hj'T)
  rw [heq, card_targetSet]

/-! ### Section 1: Circuit wire evaluation and supports -/

private def wireStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private lemma foldl_wireStep_length (gs : List Gate) (w : List Bool) :
    (gs.foldl wireStep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, wireStep, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma foldl_wireStep_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl wireStep w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hi' : i < (wireStep w g).length := by
      simp only [wireStep, List.length_append, List.length_singleton]
      omega
    rw [ih (wireStep w g) hi']
    simp only [wireStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size :=
  foldl_wireStep_length C.gates x

lemma wires_getD_input (C : Circuit) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false :=
  foldl_wireStep_getD_lt C.gates x i hi

lemma wires_append_getD_lt (C : Circuit) (gs : List Gate) (o : ℕ) (x : List Bool)
    (w : ℕ) (hw : w < x.length + C.size) :
    ((⟨C.gates ++ gs, o⟩ : Circuit).wires x).getD w false = (C.wires x).getD w false := by
  change ((C.gates ++ gs).foldl wireStep x).getD w false = (C.gates.foldl wireStep x).getD w false
  rw [List.foldl_append]
  apply foldl_wireStep_getD_lt
  rw [foldl_wireStep_length]
  exact hw

lemma gateAt_eq_getElem (C : Circuit) (j : ℕ) (hj : j < C.size) :
    gateAt C j = C.gates[j] := by
  simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

lemma wires_getD_gate (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < C.size)
    (hRB : ReadsBack x.length C) :
    (C.wires x).getD (x.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => (C.wires x).getD i false) := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  set w1 := (C.gates.take j).foldl wireStep x
  have hw1_len : w1.length = x.length + j := by
    rw [foldl_wireStep_length, List.length_take_of_le (Nat.le_of_lt hj)]
  have hC_eq : C.wires x = (C.gates.drop (j + 1)).foldl wireStep (wireStep w1 C.gates[j]) := by
    change C.gates.foldl wireStep x = _
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hw2_lt : x.length + j < (wireStep w1 C.gates[j]).length := by
    simp only [wireStep, List.length_append, List.length_singleton, hw1_len]
    omega
  rw [hC_eq, foldl_wireStep_getD_lt _ _ _ hw2_lt]
  have hget : (wireStep w1 C.gates[j]).getD (x.length + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun i => w1.getD i false) := by
    simp only [wireStep, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), hw1_len, Nat.sub_self]
    simp
  rw [hget, gateAt_eq_getElem C j hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi_lt : i < x.length + j := by
    have := hRB j hj i
    rw [gateAt_eq_getElem C j hj] at this
    exact this hi
  have hC_eq2 : (C.wires x).getD i false = w1.getD i false := by
    rw [hC_eq]
    have hi_w2 : i < (wireStep w1 C.gates[j]).length := by
      simp only [wireStep, List.length_append, List.length_singleton, hw1_len]
      omega
    rw [foldl_wireStep_getD_lt _ _ _ hi_w2]
    simp only [wireStep, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega)]
  rw [← hC_eq]
  exact hC_eq2.symm

def supp (n : ℕ) (C : Circuit) (w : ℕ) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun l => (C.wires (unitVec n l)).getD w false = true)

lemma mem_supp_iff (n : ℕ) (C : Circuit) (w : ℕ) (l : Fin (2 * n)) :
    l ∈ supp n C w ↔ (C.wires (unitVec n l)).getD w false = true := by
  simp [supp]

lemma supp_eq_iff_wires {n : ℕ} (C : Circuit) (w : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    supp n C w = targetSet S i ↔
      ∀ l : Fin (2 * n),
        (C.wires (unitVec n l)).getD w false =
          decide (∃ j ∈ S, l.val = 2 * j.val + (if j = i then 1 else 0)) := by
  constructor
  · intro h l
    have hm : l ∈ supp n C w ↔ l ∈ targetSet S i := by rw [h]
    rw [mem_supp_iff, mem_targetSet_iff] at hm
    cases hb : (C.wires (unitVec n l)).getD w false
    · symm
      rw [decide_eq_false_iff_not]
      intro hex
      exact Bool.false_ne_true (hb ▸ hm.mpr hex)
    · symm
      rw [decide_eq_true_eq]
      exact hm.mp hb
  · intro h
    ext l
    rw [mem_supp_iff, mem_targetSet_iff, h l, decide_eq_true_eq]

lemma unitVec_length (n : ℕ) (l : Fin (2 * n)) : (unitVec n l).length = 2 * n := by
  simp [unitVec]

lemma unitVec_getD (n : ℕ) (l : Fin (2 * n)) (w : ℕ) (hw : w < 2 * n) :
    (unitVec n l).getD w false = decide (w = l.val) := by
  simp only [unitVec, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, dite_true, Option.getD_some]
  simp [Fin.ext_iff]

lemma supp_input (n : ℕ) (C : Circuit) (w : ℕ) (hw : w < 2 * n) :
    supp n C w = {⟨w, hw⟩} := by
  ext l
  rw [mem_supp_iff, Finset.mem_singleton]
  have hw' : w < (unitVec n l).length := by rw [unitVec_length]; exact hw
  rw [wires_getD_input C (unitVec n l) w hw', unitVec_getD n l w hw, decide_eq_true_eq]
  constructor
  · intro h; exact Fin.ext h.symm
  · intro h; exact (congrArg Fin.val h).symm

lemma supp_append_lt (n : ℕ) (C : Circuit) (gs : List Gate) (o : ℕ)
    (w : ℕ) (hw : w < 2 * n + C.size) :
    supp n (⟨C.gates ++ gs, o⟩ : Circuit) w = supp n C w := by
  ext l
  simp only [mem_supp_iff]
  have hw' : w < (unitVec n l).length + C.size := by rw [unitVec_length]; exact hw
  rw [wires_append_getD_lt C gs o (unitVec n l) w hw']

lemma supp_gate_or2 (n : ℕ) (C : Circuit) (hRB : ReadsBack (2 * n) C) (hOr : isOr2 C)
    (j : ℕ) (hj : j < C.size) :
    ∃ u v, (gateAt C j).inputs = [u, v] ∧ u < 2 * n + j ∧ v < 2 * n + j ∧
      supp n C (2 * n + j) = supp n C u ∪ supp n C v := by
  have hmem : gateAt C j ∈ C.gates := by
    rw [gateAt_eq_getElem C j hj]
    exact List.getElem_mem hj
  obtain ⟨hop, hlen⟩ := hOr (gateAt C j) hmem
  rcases List.length_eq_two.mp hlen with ⟨u, v, huv⟩
  have hu : u < 2 * n + j := hRB j hj u (by rw [huv]; simp)
  have hv : v < 2 * n + j := hRB j hj v (by rw [huv]; simp)
  refine ⟨u, v, huv, hu, hv, ?_⟩
  ext l
  simp only [mem_supp_iff, Finset.mem_union]
  have hRB' : ReadsBack (unitVec n l).length C := by rw [unitVec_length]; exact hRB
  have hg := wires_getD_gate C (unitVec n l) j hj hRB'
  rw [unitVec_length] at hg
  rw [hg, hop, huv]
  simp [GateOp.eval]

lemma append_or_gate (n : ℕ) (C : Circuit) (h : ℕ) (level : ℕ → ℕ)
    (hRB : ReadsBack (2 * n) C) (hOr : isOr2 C) (hLev : wireLevel n C h level)
    (u v k : ℕ) (hu : u < 2 * n + C.size) (hv : v < 2 * n + C.size)
    (huk : level u < k) (hvk : level v < k) (hkh : k ≤ h) :
    let C' : Circuit := ⟨C.gates ++ [⟨GateOp.or, [u, v]⟩], 0⟩
    let level' : ℕ → ℕ := fun w => if w = 2 * n + C.size then k else level w
    C'.size = C.size + 1 ∧
    ReadsBack (2 * n) C' ∧
    isOr2 C' ∧
    wireLevel n C' h level' ∧
    (∀ w < 2 * n + C.size, supp n C' w = supp n C w ∧ level' w = level w) ∧
    level' (2 * n + C.size) = k ∧
    supp n C' (2 * n + C.size) = supp n C u ∪ supp n C v := by
  dsimp only
  set C' : Circuit := ⟨C.gates ++ [⟨GateOp.or, [u, v]⟩], 0⟩
  set level' : ℕ → ℕ := fun w => if w = 2 * n + C.size then k else level w
  have hsize : C'.size = C.size + 1 := by simp [C', Circuit.size]
  have hgate_lt : ∀ j < C.size, gateAt C' j = gateAt C j := by
    intro j hj
    simp only [C', gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  have hgate_last : gateAt C' C.size = ⟨GateOp.or, [u, v]⟩ := by
    simp only [C', gateAt, Circuit.size, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (le_refl _), Nat.sub_self]
    simp
  have hRB' : ReadsBack (2 * n) C' := by
    intro j hj i hi
    have hj' : j < C.size + 1 := by simpa [C', Circuit.size] using hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
    · rw [hgate_lt j hlt] at hi
      exact hRB j hlt i hi
    · rw [hgate_last] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> assumption
  have hOr' : isOr2 C' := by
    intro g hg
    simp only [C', List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hOr g hg
    · simp
  have hLev' : wireLevel n C' h level' := by
    constructor
    · intro w hw
      have hne : w ≠ 2 * n + C.size := by omega
      simp only [level', hne, ↓reduceIte]
      exact hLev.1 w hw
    · intro j hj
      have hj' : j < C.size + 1 := by rw [hsize] at hj; exact hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
      · have hne : 2 * n + j ≠ 2 * n + C.size := by omega
        simp only [level', hne, ↓reduceIte]
        refine ⟨(hLev.2 j hlt).1, ?_⟩
        intro w hw
        rw [hgate_lt j hlt] at hw
        have hw_lt : w < 2 * n + j := hRB j hlt w hw
        have hw_ne : w ≠ 2 * n + C.size := by omega
        simp only [hw_ne, ↓reduceIte]
        exact (hLev.2 j hlt).2 w hw
      · simp only [level', ↓reduceIte]
        refine ⟨hkh, ?_⟩
        intro w hw
        rw [hgate_last] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · have hne : w ≠ 2 * n + C.size := by omega
          simp only [hne, ↓reduceIte]; exact huk
        · have hne : w ≠ 2 * n + C.size := by omega
          simp only [hne, ↓reduceIte]; exact hvk
  have hpres : ∀ w < 2 * n + C.size, supp n C' w = supp n C w ∧ level' w = level w := by
    intro w hw
    refine ⟨supp_append_lt n C [⟨GateOp.or, [u, v]⟩] 0 w hw, ?_⟩
    have hne : w ≠ 2 * n + C.size := by omega
    simp only [level', hne, ↓reduceIte]
  have hsupp_last : supp n C' (2 * n + C.size) = supp n C u ∪ supp n C v := by
    have hj : C.size < C'.size := by omega
    obtain ⟨u', v', huv', _, _, hsupp⟩ := supp_gate_or2 n C' hRB' hOr' C.size hj
    rw [hgate_last] at huv'
    simp only [List.cons.injEq, and_true] at huv'
    rcases huv' with ⟨rfl, rfl⟩
    rw [hsupp, (hpres u hu).1, (hpres v hv).1]
  refine ⟨hsize, hRB', hOr', hLev', hpres, ?_, hsupp_last⟩
  simp

/-! ### Section 2: General depth-h binary OR tree builder -/

lemma build_or_tree {n h : ℕ} (k : ℕ) (hk : k ≤ h) :
    ∀ (C : Circuit) (level : ℕ → ℕ),
      ReadsBack (2 * n) C → isOr2 C → wireLevel n C h level →
      ∀ (S : Finset (Fin (2 * n))), 1 ≤ S.card → S.card ≤ 2 ^ k →
      ∃ C' level' w,
        C.size ≤ C'.size ∧
        ReadsBack (2 * n) C' ∧
        isOr2 C' ∧
        wireLevel n C' h level' ∧
        (∀ u < 2 * n + C.size, supp n C' u = supp n C u ∧ level' u = level u) ∧
        w < 2 * n + C'.size ∧
        level' w ≤ k ∧
        supp n C' w = S := by
  induction k with
  | zero =>
    intro C level hRB hOr hLev S hS1 hS2
    have hcard : S.card = 1 := by simp at hS2; omega
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    refine ⟨C, level, x.val, le_refl _, hRB, hOr, hLev, fun _ _ => ⟨rfl, rfl⟩,
      by omega, ?_, ?_⟩
    · rw [hLev.1 x.val x.isLt]
    · exact supp_input n C x.val x.isLt
  | succ k ih =>
    intro C level hRB hOr hLev S hS1 hS2
    by_cases hle : S.card ≤ 2 ^ k
    · obtain ⟨C', level', w, hsz, hRB', hOr', hLev', hpres, hw, hlw, hsw⟩ :=
        ih (Nat.le_of_succ_le hk) C level hRB hOr hLev S hS1 hle
      exact ⟨C', level', w, hsz, hRB', hOr', hLev', hpres, hw, Nat.le_succ_of_le hlw, hsw⟩
    · have hlt : 2 ^ k < S.card := Nat.lt_of_not_ge hle
      obtain ⟨S1, hS1_sub, hS1_card⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hlt)
      set S2 := S \ S1
      have hS1_pos : 1 ≤ S1.card := by rw [hS1_card]; exact Nat.one_le_two_pow
      have hS2_card : S2.card = S.card - 2 ^ k := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS1_sub, hS1_card]
      have hS2_pos : 1 ≤ S2.card := by omega
      have hS2_le : S2.card ≤ 2 ^ k := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      obtain ⟨C1, level1, w1, hsz1, hRB1, hOr1, hLev1, hpres1, hw1, hlw1, hsw1⟩ :=
        ih (Nat.le_of_succ_le hk) C level hRB hOr hLev S1 hS1_pos (le_of_eq hS1_card)
      obtain ⟨C2, level2, w2, hsz2, hRB2, hOr2, hLev2, hpres2, hw2, hlw2, hsw2⟩ :=
        ih (Nat.le_of_succ_le hk) C1 level1 hRB1 hOr1 hLev1 S2 hS2_pos hS2_le
      have hw1_C2 : w1 < 2 * n + C2.size := by omega
      have hlw1_C2 : level2 w1 < k + 1 := by
        rw [(hpres2 w1 hw1).2]; omega
      have hlw2_C2 : level2 w2 < k + 1 := by omega
      obtain ⟨hsz3, hRB3, hOr3, hLev3, hpres3, hlw3, hsw3⟩ :=
        append_or_gate n C2 h level2 hRB2 hOr2 hLev2 w1 w2 (k + 1) hw1_C2 hw2 hlw1_C2 hlw2_C2 hk
      refine ⟨⟨C2.gates ++ [⟨GateOp.or, [w1, w2]⟩], 0⟩,
        fun w => if w = 2 * n + C2.size then k + 1 else level2 w,
        2 * n + C2.size, by omega, hRB3, hOr3, hLev3, ?_, by omega, le_of_eq hlw3, ?_⟩
      · intro u hu
        have hu1 : u < 2 * n + C1.size := by omega
        have hu2 : u < 2 * n + C2.size := by omega
        refine ⟨?_, ?_⟩
        · rw [(hpres3 u hu2).1, (hpres2 u hu1).1, (hpres1 u hu).1]
        · rw [(hpres3 u hu2).2, (hpres2 u hu1).2, (hpres1 u hu).2]
      · rw [hsw3, (hpres2 w1 hw1).1, hsw1, hsw2, Finset.union_sdiff_of_subset hS1_sub]

lemma exists_circuit_of_card_le {n d h : ℕ} (hdh : d + 1 ≤ 2 ^ h) (M : Bank n)
    (hM : ∀ b i, i ∈ M b i ∧ (M b i).card ≤ d + 1) :
    ∃ C, makes M C ∧ shallow n C h := by
  have hbuild : ∀ (P : Finset (Bool × Fin n)),
      ∃ C level, ReadsBack (2 * n) C ∧ isOr2 C ∧ wireLevel n C h level ∧
        ∀ p ∈ P, ∃ w < 2 * n + C.size, supp n C w = targetSet (M p.1 p.2) p.2 := by
    intro P
    induction P using Finset.induction with
    | empty =>
      refine ⟨⟨[], 0⟩, fun _ => 0, ?_, ?_, ?_, ?_⟩
      · intro j hj; simp at hj
      · intro g hg; simp at hg
      · exact ⟨fun _ _ => rfl, fun j hj => by simp [Circuit.size] at hj⟩
      · intro p hp; simp at hp
    | @insert p P hp ih =>
      obtain ⟨C, level, hRB, hOr, hLev, hP⟩ := ih
      have hcard_pos : 1 ≤ (targetSet (M p.1 p.2) p.2).card := by
        rw [card_targetSet]
        exact Finset.card_pos.mpr ⟨p.2, (hM p.1 p.2).1⟩
      have hcard_le : (targetSet (M p.1 p.2) p.2).card ≤ 2 ^ h := by
        rw [card_targetSet]
        exact le_trans (hM p.1 p.2).2 hdh
      obtain ⟨C', level', w, hsz, hRB', hOr', hLev', hpres, hw, _, hsw⟩ :=
        build_or_tree h (le_refl h) C level hRB hOr hLev (targetSet (M p.1 p.2) p.2) hcard_pos hcard_le
      refine ⟨C', level', hRB', hOr', hLev', ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqP
      · exact ⟨w, hw, hsw⟩
      · obtain ⟨wq, hwq, hsq⟩ := hP q hqP
        exact ⟨wq, by omega, by rw [(hpres wq hwq).1, hsq]⟩
  obtain ⟨C, level, hRB, hOr, hLev, hall⟩ := hbuild Finset.univ
  refine ⟨C, ⟨hRB, hOr, ?_⟩, ⟨level, hLev⟩⟩
  intro b i
  obtain ⟨w, hw, hsw⟩ := hall (b, i) (Finset.mem_univ _)
  exact ⟨w, hw, (supp_eq_iff_wires C w (M b i) i).mp hsw⟩

/-! ### Section 3: Full-width leaf replacement (Conjunct 2) -/

lemma card_supp_le_two_pow_level {n h : ℕ} (C : Circuit) (level : ℕ → ℕ)
    (hRB : ReadsBack (2 * n) C) (hOr : isOr2 C) (hLev : wireLevel n C h level) :
    ∀ w < 2 * n + C.size, (supp n C w).card ≤ 2 ^ (level w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hw_in : w < 2 * n
    · rw [supp_input n C w hw_in, hLev.1 w hw_in]
      simp
    · set j := w - 2 * n
      have hw_eq : w = 2 * n + j := by omega
      have hj : j < C.size := by omega
      rw [hw_eq]
      obtain ⟨u, v, huv, hu, hv, hsupp⟩ := supp_gate_or2 n C hRB hOr j hj
      have hlu : level u < level (2 * n + j) :=
        (hLev.2 j hj).2 u (by rw [huv]; simp)
      have hlv : level v < level (2 * n + j) :=
        (hLev.2 j hj).2 v (by rw [huv]; simp)
      have hcu : (supp n C u).card ≤ 2 ^ (level u) := ih u (by omega) (by omega)
      have hcv : (supp n C v).card ≤ 2 ^ (level v) := ih v (by omega) (by omega)
      have hle_u : 2 ^ (level u) ≤ 2 ^ (level (2 * n + j) - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hle_v : 2 ^ (level v) ≤ 2 ^ (level (2 * n + j) - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow : 2 ^ (level (2 * n + j) - 1) + 2 ^ (level (2 * n + j) - 1) =
          2 ^ (level (2 * n + j)) := by
        have hpos : 1 ≤ level (2 * n + j) := by omega
        calc 2 ^ (level (2 * n + j) - 1) + 2 ^ (level (2 * n + j) - 1)
            = 2 * 2 ^ (level (2 * n + j) - 1) := by ring
          _ = 2 ^ ((level (2 * n + j) - 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ = 2 ^ (level (2 * n + j)) := by rw [Nat.sub_add_cancel hpos]
      rw [hsupp]
      calc (supp n C u ∪ supp n C v).card
          ≤ (supp n C u).card + (supp n C v).card := Finset.card_union_le _ _
        _ ≤ 2 ^ (level u) + 2 ^ (level v) := Nat.add_le_add hcu hcv
        _ ≤ 2 ^ (level (2 * n + j) - 1) + 2 ^ (level (2 * n + j) - 1) := Nat.add_le_add hle_u hle_v
        _ = 2 ^ (level (2 * n + j)) := hpow

lemma replace_one_leaf {n h : ℕ} (k : ℕ) (hk : k ≤ h) :
    ∀ (C : Circuit) (level : ℕ → ℕ),
      ReadsBack (2 * n) C → isOr2 C → wireLevel n C h level →
      ∀ w < 2 * n + C.size, level w = k → (supp n C w).card = 2 ^ k →
      ∀ l_old l_new : Fin (2 * n), l_old ∈ supp n C w → l_new ∉ supp n C w →
      ∃ C' level' w',
        C.size ≤ C'.size ∧
        C'.size ≤ C.size + k ∧
        ReadsBack (2 * n) C' ∧
        isOr2 C' ∧
        wireLevel n C' h level' ∧
        (∀ u < 2 * n + C.size, supp n C' u = supp n C u ∧ level' u = level u) ∧
        w' < 2 * n + C'.size ∧
        level' w' = k ∧
        supp n C' w' = insert l_new ((supp n C w).erase l_old) := by
  induction k with
  | zero =>
    intro C level hRB hOr hLev w hw hlw hcard l_old l_new hold hnew
    have hw_in : w < 2 * n := by
      by_contra hge
      have hge' : 2 * n ≤ w := Nat.le_of_not_lt hge
      set j := w - 2 * n
      have hj : j < C.size := by omega
      have hw_eq : w = 2 * n + j := by omega
      obtain ⟨u, v, huv, _, _, _⟩ := supp_gate_or2 n C hRB hOr j hj
      have hlu : level u < level (2 * n + j) := (hLev.2 j hj).2 u (by rw [huv]; simp)
      rw [← hw_eq] at hlu
      omega
    have hsw : supp n C w = {⟨w, hw_in⟩} := supp_input n C w hw_in
    rw [hsw] at hold
    have heq : l_old = ⟨w, hw_in⟩ := Finset.mem_singleton.mp hold
    refine ⟨C, level, l_new.val, le_refl _, by omega, hRB, hOr, hLev, fun _ _ => ⟨rfl, rfl⟩,
      by omega, hLev.1 l_new.val l_new.isLt, ?_⟩
    rw [supp_input n C l_new.val l_new.isLt, hsw, heq]
    simp
  | succ k ih =>
    intro C level hRB hOr hLev w hw hlw hcard l_old l_new hold hnew
    have hw_ge : 2 * n ≤ w := by
      by_contra hlt
      have hlt' : w < 2 * n := Nat.lt_of_not_ge hlt
      have := hLev.1 w hlt'
      omega
    set j := w - 2 * n
    have hj : j < C.size := by omega
    have hw_eq : w = 2 * n + j := by omega
    obtain ⟨u, v, huv, hu, hv, hsupp⟩ := supp_gate_or2 n C hRB hOr j hj
    rw [← hw_eq] at hsupp
    have hlu_lt : level u < k + 1 := by
      have h1 := (hLev.2 j hj).2 u (by rw [huv]; simp)
      rw [← hw_eq] at h1
      omega
    have hlv_lt : level v < k + 1 := by
      have h1 := (hLev.2 j hj).2 v (by rw [huv]; simp)
      rw [← hw_eq] at h1
      omega
    have hcu : (supp n C u).card ≤ 2 ^ (level u) :=
      card_supp_le_two_pow_level C level hRB hOr hLev u (by omega)
    have hcv : (supp n C v).card ≤ 2 ^ (level v) :=
      card_supp_le_two_pow_level C level hRB hOr hLev v (by omega)
    have hpow_u : 2 ^ (level u) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow_v : 2 ^ (level v) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow_sum : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have hunion_le : (supp n C u ∪ supp n C v).card ≤ (supp n C u).card + (supp n C v).card :=
      Finset.card_union_le _ _
    have hcard_u : (supp n C u).card = 2 ^ k := by rw [hsupp] at hcard; omega
    have hcard_v : (supp n C v).card = 2 ^ k := by rw [hsupp] at hcard; omega
    have hlu_eq : level u = k := by
      by_contra hne
      have hlt : level u < k := by omega
      have : 2 ^ (level u) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hlt
      omega
    have hlv_eq : level v = k := by
      by_contra hne
      have hlt : level v < k := by omega
      have : 2 ^ (level v) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hlt
      omega
    have hdisj : Disjoint (supp n C u) (supp n C v) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      have h := Finset.card_union_add_card_inter (supp n C u) (supp n C v)
      rw [← hsupp, hcard, hcard_u, hcard_v, hpow_sum] at h
      exact Finset.card_eq_zero.mp (by omega)
    have hnew_u : l_new ∉ supp n C u := fun h => hnew (by rw [hsupp]; exact Finset.mem_union_left _ h)
    have hnew_v : l_new ∉ supp n C v := fun h => hnew (by rw [hsupp]; exact Finset.mem_union_right _ h)
    rw [hsupp] at hold
    rcases Finset.mem_union.mp hold with hold_u | hold_v
    · have hold_not_v : l_old ∉ supp n C v := Finset.disjoint_left.mp hdisj hold_u
      obtain ⟨C1, level1, u', hge1, hsz1, hRB1, hOr1, hLev1, hpres1, hu', hlu', hsu'⟩ :=
        ih (Nat.le_of_succ_le hk) C level hRB hOr hLev u (by omega) hlu_eq hcard_u l_old l_new hold_u hnew_u
      have hv1 : v < 2 * n + C1.size := by omega
      have hlv1 : level1 v = k := by rw [(hpres1 v (by omega)).2, hlv_eq]
      obtain ⟨hsz2, hRB2, hOr2, hLev2, hpres2, hlw2, hsw2⟩ :=
        append_or_gate n C1 h level1 hRB1 hOr1 hLev1 u' v (k + 1) hu' hv1 (by omega) (by omega) hk
      refine ⟨⟨C1.gates ++ [⟨GateOp.or, [u', v]⟩], 0⟩,
        fun x => if x = 2 * n + C1.size then k + 1 else level1 x,
        2 * n + C1.size, by omega, by omega, hRB2, hOr2, hLev2, ?_, by omega, hlw2, ?_⟩
      · intro x hx
        have hx1 : x < 2 * n + C1.size := by omega
        exact ⟨by rw [(hpres2 x hx1).1, (hpres1 x hx).1],
               by rw [(hpres2 x hx1).2, (hpres1 x hx).2]⟩
      · rw [hsw2, hsu', (hpres1 v (by omega)).1, hsupp]
        ext l
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ((rfl | ⟨hne, hlu⟩) | hlv)
          · exact Or.inl rfl
          · exact Or.inr ⟨hne, Or.inl hlu⟩
          · refine Or.inr ⟨?_, Or.inr hlv⟩
            rintro rfl
            exact hold_not_v hlv
        · rintro (rfl | ⟨hne, hlu | hlv⟩)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr ⟨hne, hlu⟩)
          · exact Or.inr hlv
    · have hold_not_u : l_old ∉ supp n C u := Finset.disjoint_right.mp hdisj hold_v
      obtain ⟨C1, level1, v', hge1, hsz1, hRB1, hOr1, hLev1, hpres1, hv', hlv', hsv'⟩ :=
        ih (Nat.le_of_succ_le hk) C level hRB hOr hLev v (by omega) hlv_eq hcard_v l_old l_new hold_v hnew_v
      have hu1 : u < 2 * n + C1.size := by omega
      have hlu1 : level1 u = k := by rw [(hpres1 u (by omega)).2, hlu_eq]
      obtain ⟨hsz2, hRB2, hOr2, hLev2, hpres2, hlw2, hsw2⟩ :=
        append_or_gate n C1 h level1 hRB1 hOr1 hLev1 u v' (k + 1) hu1 hv' (by omega) (by omega) hk
      refine ⟨⟨C1.gates ++ [⟨GateOp.or, [u, v']⟩], 0⟩,
        fun x => if x = 2 * n + C1.size then k + 1 else level1 x,
        2 * n + C1.size, by omega, by omega, hRB2, hOr2, hLev2, ?_, by omega, hlw2, ?_⟩
      · intro x hx
        have hx1 : x < 2 * n + C1.size := by omega
        exact ⟨by rw [(hpres2 x hx1).1, (hpres1 x hx).1],
               by rw [(hpres2 x hx1).2, (hpres1 x hx).2]⟩
      · rw [hsw2, hsv', (hpres1 u (by omega)).1, hsupp]
        ext l
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (hlu | (rfl | ⟨hne, hlv⟩))
          · refine Or.inr ⟨?_, Or.inl hlu⟩
            rintro rfl
            exact hold_not_u hlu
          · exact Or.inl rfl
          · exact Or.inr ⟨hne, Or.inr hlv⟩
        · rintro (rfl | ⟨hne, hlu | hlv⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hlu
          · exact Or.inr (Or.inr ⟨hne, hlv⟩)

lemma replace_many_leaves {n h : ℕ} (m : ℕ) :
    ∀ (C : Circuit) (level : ℕ → ℕ),
      ReadsBack (2 * n) C → isOr2 C → wireLevel n C h level →
      ∀ w < 2 * n + C.size, level w = h → (supp n C w).card = 2 ^ h →
      ∀ T : Finset (Fin (2 * n)), T.card = 2 ^ h → (supp n C w \ T).card = m →
      ∃ C' level' w',
        C.size ≤ C'.size ∧
        C'.size ≤ C.size + h * m ∧
        ReadsBack (2 * n) C' ∧
        isOr2 C' ∧
        wireLevel n C' h level' ∧
        (∀ u < 2 * n + C.size, supp n C' u = supp n C u ∧ level' u = level u) ∧
        w' < 2 * n + C'.size ∧
        supp n C' w' = T := by
  induction m with
  | zero =>
    intro C level hRB hOr hLev w hw hlw hcard T hT hdiff
    have hsub : supp n C w ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff)
    have heq : supp n C w = T := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact ⟨C, level, w, le_refl _, by simp, hRB, hOr, hLev, fun _ _ => ⟨rfl, rfl⟩, hw, heq⟩
  | succ m ih =>
    intro C level hRB hOr hLev w hw hlw hcard T hT hdiff
    have hpos_old : (supp n C w \ T).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨l_old, hl_old⟩ := hpos_old
    have hl_old_in : l_old ∈ supp n C w := (Finset.mem_sdiff.mp hl_old).1
    have hcard_other : (T \ supp n C w).card = m + 1 := by
      have h1 := Finset.card_sdiff_add_card_inter (supp n C w) T
      have h2 := Finset.card_sdiff_add_card_inter T (supp n C w)
      rw [Finset.inter_comm] at h2
      omega
    obtain ⟨l_new, hl_new⟩ := Finset.card_pos.mp (show 0 < (T \ supp n C w).card by omega)
    have hl_new_T : l_new ∈ T := (Finset.mem_sdiff.mp hl_new).1
    have hl_new_notIn : l_new ∉ supp n C w := (Finset.mem_sdiff.mp hl_new).2
    obtain ⟨C1, level1, w1, hge1, hsz1, hRB1, hOr1, hLev1, hpres1, hw1, hlw1, hsw1⟩ :=
      replace_one_leaf h (le_refl h) C level hRB hOr hLev w hw hlw hcard l_old l_new hl_old_in hl_new_notIn
    have hcard1 : (supp n C1 w1).card = 2 ^ h := by
      rw [hsw1, Finset.card_insert_of_notMem (fun hm => hl_new_notIn (Finset.mem_of_mem_erase hm)),
        Finset.card_erase_of_mem hl_old_in, hcard]
      have : 1 ≤ 2 ^ h := Nat.one_le_two_pow
      omega
    have hdiff_eq : supp n C1 w1 \ T = (supp n C w \ T).erase l_old := by
      rw [hsw1]
      ext l
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hne, hlw'⟩, hlT⟩
        · exact False.elim (hlT hl_new_T)
        · exact ⟨hne, hlw', hlT⟩
      · rintro ⟨hne, hlw', hlT⟩
        exact ⟨Or.inr ⟨hne, hlw'⟩, hlT⟩
    have hdiff1 : (supp n C1 w1 \ T).card = m := by
      rw [hdiff_eq, Finset.card_erase_of_mem hl_old, hdiff]
      omega
    obtain ⟨C2, level2, w2, hge2, hsz2, hRB2, hOr2, hLev2, hpres2, hw2, hsw2⟩ :=
      ih C1 level1 hRB1 hOr1 hLev1 w1 hw1 hlw1 hcard1 T hT hdiff1
    refine ⟨C2, level2, w2, by omega, ?_, hRB2, hOr2, hLev2, ?_, hw2, hsw2⟩
    · have : h * (m + 1) = h * m + h := by ring
      omega
    · intro u hu
      have hu1 : u < 2 * n + C1.size := by omega
      exact ⟨by rw [(hpres2 u hu1).1, (hpres1 u hu).1],
             by rw [(hpres2 u hu1).2, (hpres1 u hu).2]⟩

lemma conjunct2 {n d h : ℕ} (hd : d + 1 = 2 ^ h) (M B : Bank n)
    (hM_card : ∀ i, (M false i).card = d + 1)
    (hB_card : ∀ i, (B false i).card = d + 1)
    (hB_sym : B false = B true)
    (C : Circuit) (hC_makes : makes M C) (hC_shallow : shallow n C h) :
    ∃ C', makes B C' ∧ shallow n C' h ∧
      C'.size ≤ C.size + h * Finset.univ.sum (fun i : Fin n => (M false i \ B false i).card) := by
  obtain ⟨hRB, hOr, hWires⟩ := hC_makes
  obtain ⟨level, hLev⟩ := hC_shallow
  have hbuild : ∀ (I : Finset (Fin n)),
      ∃ C' level',
        C.size ≤ C'.size ∧
        C'.size ≤ C.size + h * I.sum (fun i => (M false i \ B false i).card) ∧
        ReadsBack (2 * n) C' ∧
        isOr2 C' ∧
        wireLevel n C' h level' ∧
        (∀ u < 2 * n + C.size, supp n C' u = supp n C u ∧ level' u = level u) ∧
        ∀ i ∈ I, ∃ w < 2 * n + C'.size, supp n C' w = targetSet (B false i) i := by
    intro I
    induction I using Finset.induction with
    | empty =>
      exact ⟨C, level, le_refl _, by simp, hRB, hOr, hLev, fun _ _ => ⟨rfl, rfl⟩,
        fun _ hi => by simp at hi⟩
    | @insert i I hi ih =>
      obtain ⟨C1, level1, hge1, hsz1, hRB1, hOr1, hLev1, hpres1, hI1⟩ := ih
      obtain ⟨wi, hwi, hwi_wires⟩ := hWires false i
      have hwi_supp : supp n C wi = targetSet (M false i) i :=
        (supp_eq_iff_wires C wi (M false i) i).mpr hwi_wires
      have hwi_card : (supp n C wi).card = 2 ^ h := by
        rw [hwi_supp, card_targetSet, hM_card i, hd]
      have hwi_lev_le : level wi ≤ h := by
        by_cases hlt : wi < 2 * n
        · rw [hLev.1 wi hlt]; exact Nat.zero_le _
        · set j := wi - 2 * n
          have hj : j < C.size := by omega
          have heq : wi = 2 * n + j := by omega
          rw [heq]; exact (hLev.2 j hj).1
      have hwi_lev : level wi = h := by
        have hle := card_supp_le_two_pow_level C level hRB hOr hLev wi hwi
        rw [hwi_card] at hle
        have hpow : h ≤ level wi := (Nat.pow_le_pow_iff_right (by norm_num)).mp hle
        omega
      have hwi1 : wi < 2 * n + C1.size := by omega
      have hwi1_supp : supp n C1 wi = targetSet (M false i) i := by
        rw [(hpres1 wi hwi).1, hwi_supp]
      have hwi1_lev : level1 wi = h := by
        rw [(hpres1 wi hwi).2, hwi_lev]
      have hwi1_card : (supp n C1 wi).card = 2 ^ h := by
        rw [hwi1_supp, card_targetSet, hM_card i, hd]
      have hT_card : (targetSet (B false i) i).card = 2 ^ h := by
        rw [card_targetSet, hB_card i, hd]
      have hdiff_card : (supp n C1 wi \ targetSet (B false i) i).card = (M false i \ B false i).card := by
        rw [hwi1_supp, card_targetSet_sdiff]
      obtain ⟨C2, level2, w', hge2, hsz2, hRB2, hOr2, hLev2, hpres2, hw', hsw'⟩ :=
        replace_many_leaves (M false i \ B false i).card C1 level1 hRB1 hOr1 hLev1
          wi hwi1 hwi1_lev hwi1_card (targetSet (B false i) i) hT_card hdiff_card
      refine ⟨C2, level2, by omega, ?_, hRB2, hOr2, hLev2, ?_, ?_⟩
      · rw [Finset.sum_insert hi, mul_add]
        omega
      · intro u hu
        have hu1 : u < 2 * n + C1.size := by omega
        exact ⟨by rw [(hpres2 u hu1).1, (hpres1 u hu).1],
               by rw [(hpres2 u hu1).2, (hpres1 u hu).2]⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjI
        · exact ⟨w', hw', hsw'⟩
        · obtain ⟨wj, hwj, hswj⟩ := hI1 j hjI
          exact ⟨wj, by omega, by rw [(hpres2 wj hwj).1, hswj]⟩
  obtain ⟨C', level', _, hsz, hRB', hOr', hLev', _, hall⟩ := hbuild Finset.univ
  refine ⟨C', ⟨hRB', hOr', ?_⟩, ⟨level', hLev'⟩, hsz⟩
  intro b i
  obtain ⟨w, hw, hsw⟩ := hall i (Finset.mem_univ i)
  refine ⟨w, hw, ?_⟩
  cases b
  · exact (supp_eq_iff_wires C' w (B false i) i).mp hsw
  · rw [← hB_sym]
    exact (supp_eq_iff_wires C' w (B false i) i).mp hsw

/-! ### Section 4: Structure of valid banks, lost, and 2-switches -/

def validBank {n : ℕ} (d h : ℕ) (M : Bank n) : Prop :=
  (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d + 1) ∧ fits M ∧ ∃ C, makes M C ∧ shallow n C h

def lost {n : ℕ} (M B : Bank n) : ℕ :=
  Finset.univ.sum (fun i : Fin n =>
    (M false i \ B false i).card + (M true i \ B true i).card)

def near {n : ℕ} (d h : ℕ) (M : Bank n) (F : Finset (Bank n)) : Prop :=
  ∀ B, B ∈ F ↔ validBank d h B ∧ lost M B = 4

lemma fits_iff {n : ℕ} (M : Bank n) (hdiag : ∀ b i, i ∈ M b i) :
    fits M ↔ ∀ i z, i ≠ z → z ∈ M false i ∨ i ∈ M true z := by
  constructor
  · intro h i z hne
    obtain ⟨j, hj0, hj1, hiff⟩ := h i z hne
    by_cases hji : j = i
    · subst hji; exact Or.inr hj1
    · have hjz : j = z := by
        by_contra hne'
        exact hji (hiff.mpr hne')
      subst hjz; exact Or.inl hj0
  · intro h i z hne
    rcases h i z hne with hz | hi
    · exact ⟨z, hz, hdiag true z, by simp [hne.symm]⟩
    · exact ⟨i, hdiag false i, hi, by simp [hne]⟩

lemma validBank_structure {n d h : ℕ} (hn : n = 2 * d + 1) {M : Bank n} (hM : validBank d h M) :
    (∀ b i, (M b i).card = d + 1) ∧
    (∀ i z, i ≠ z → (z ∈ M false i ↔ i ∉ M true z)) ∧
    (∀ v, (Finset.univ.filter (fun u => v ∈ M false u)).card = d + 1) := by
  obtain ⟨hdiag_card, hfits, _⟩ := hM
  have hdiag : ∀ b i, i ∈ M b i := fun b i => (hdiag_card b i).1
  have hfits' := (fits_iff M hdiag).mp hfits
  set S0 : Fin n → Finset (Fin n) := fun i => (M false i).erase i
  set S1 : Fin n → Finset (Fin n) := fun i => (M true i).erase i
  have hS0_le : ∀ i, (S0 i).card ≤ d := by
    intro i
    have h1 := (hdiag_card false i).2
    have h2 := Finset.card_erase_of_mem (hdiag false i)
    dsimp only [S0]
    omega
  have hS1_le : ∀ i, (S1 i).card ≤ d := by
    intro i
    have h1 := (hdiag_card true i).2
    have h2 := Finset.card_erase_of_mem (hdiag true i)
    dsimp only [S1]
    omega
  set OD := (Finset.univ : Finset (Fin n)).offDiag
  have hOD_card : OD.card = 2 * n * d := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, hn]
    have : (2 * d + 1) * (2 * d + 1) - (2 * d + 1) = 2 * (2 * d + 1) * d := by
      zify [show 2 * d + 1 ≤ (2 * d + 1) * (2 * d + 1) by nlinarith]
      ring
    exact this
  have hsum_S0 : ∑ p ∈ OD, (if p.2 ∈ S0 p.1 then 1 else 0) = ∑ i : Fin n, (S0 i).card := by
    have h1 : ∀ i : Fin n, (S0 i).card = ∑ z : Fin n, if i ≠ z ∧ z ∈ S0 i then 1 else 0 := by
      intro i
      rw [← Finset.card_filter]
      congr 1; ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S0, Finset.mem_erase]
      exact ⟨fun ⟨hne, hm⟩ => ⟨hne.symm, hne, hm⟩, fun ⟨_, hne, hm⟩ => ⟨hne, hm⟩⟩
    simp_rw [h1]
    rw [← Finset.sum_product']
    have hOD_eq : OD = (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2) := by
      ext ⟨i, z⟩; simp [OD]
    rw [hOD_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp_all
  have hsum_S1 : ∑ p ∈ OD, (if p.1 ∈ S1 p.2 then 1 else 0) = ∑ z : Fin n, (S1 z).card := by
    have h1 : ∀ z : Fin n, (S1 z).card = ∑ i : Fin n, if i ≠ z ∧ i ∈ S1 z then 1 else 0 := by
      intro z
      rw [← Finset.card_filter]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1, Finset.mem_erase]
      exact ⟨fun ⟨hne, hm⟩ => ⟨hne, hne, hm⟩, fun ⟨_, hne, hm⟩ => ⟨hne, hm⟩⟩
    simp_rw [h1]
    rw [Finset.sum_comm, ← Finset.sum_product']
    have hOD_eq : OD = (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2) := by
      ext ⟨i, z⟩; simp [OD]
    rw [hOD_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp_all
  have hsum_le_S0 : ∑ i : Fin n, (S0 i).card ≤ n * d := by
    calc ∑ i : Fin n, (S0 i).card ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ => hS0_le i
      _ = n * d := by simp
  have hsum_le_S1 : ∑ z : Fin n, (S1 z).card ≤ n * d := by
    calc ∑ z : Fin n, (S1 z).card ≤ ∑ _z : Fin n, d := Finset.sum_le_sum fun z _ => hS1_le z
      _ = n * d := by simp
  have hpoint_ge : ∀ p ∈ OD, 1 ≤ (if p.2 ∈ S0 p.1 then 1 else 0) + (if p.1 ∈ S1 p.2 then 1 else 0) := by
    intro ⟨i, z⟩ hp
    have hne : i ≠ z := (Finset.mem_offDiag.mp hp).2.2
    rcases hfits' i z hne with hz | hi
    · have : z ∈ S0 i := Finset.mem_erase.mpr ⟨hne.symm, hz⟩
      simp [this]
    · have : i ∈ S1 z := Finset.mem_erase.mpr ⟨hne, hi⟩
      simp [this]
  have hsum_ge : 2 * n * d ≤ ∑ p ∈ OD, ((if p.2 ∈ S0 p.1 then 1 else 0) + (if p.1 ∈ S1 p.2 then 1 else 0)) := by
    calc 2 * n * d = ∑ _p ∈ OD, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hOD_card]
      _ ≤ _ := Finset.sum_le_sum hpoint_ge
  have hsum_add : ∑ p ∈ OD, ((if p.2 ∈ S0 p.1 then 1 else 0) + (if p.1 ∈ S1 p.2 then 1 else 0)) =
      (∑ i : Fin n, (S0 i).card) + (∑ z : Fin n, (S1 z).card) := by
    rw [Finset.sum_add_distrib, hsum_S0, hsum_S1]
  have h2nd : 2 * n * d = n * d + n * d := by ring
  have hS0_sum_eq : ∑ i : Fin n, (S0 i).card = n * d := by omega
  have hS1_sum_eq : ∑ z : Fin n, (S1 z).card = n * d := by omega
  have hS0_eq : ∀ i, (S0 i).card = d := by
    have h := (Finset.sum_eq_sum_iff_of_le (fun i _ => hS0_le i)).mp (by rw [hS0_sum_eq]; simp)
    exact fun i => h i (Finset.mem_univ i)
  have hS1_eq : ∀ z, (S1 z).card = d := by
    have h := (Finset.sum_eq_sum_iff_of_le (fun z _ => hS1_le z)).mp (by rw [hS1_sum_eq]; simp)
    exact fun z => h z (Finset.mem_univ z)
  have hcard_eq : ∀ b i, (M b i).card = d + 1 := by
    intro b i
    cases b
    · have h1 := hS0_eq i
      dsimp only [S0] at h1
      have h2 := Finset.card_erase_of_mem (hdiag false i)
      have h3 := Finset.card_pos.mpr ⟨i, hdiag false i⟩
      omega
    · have h1 := hS1_eq i
      dsimp only [S1] at h1
      have h2 := Finset.card_erase_of_mem (hdiag true i)
      have h3 := Finset.card_pos.mpr ⟨i, hdiag true i⟩
      omega
  have hpoint_eq : ∀ p ∈ OD,
      (if p.2 ∈ S0 p.1 then 1 else 0) + (if p.1 ∈ S1 p.2 then 1 else 0) = 1 := by
    have hsum_eq : ∑ _p ∈ OD, 1 = ∑ p ∈ OD, ((if p.2 ∈ S0 p.1 then 1 else 0) + (if p.1 ∈ S1 p.2 then 1 else 0)) := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, hOD_card, hsum_add, hS0_sum_eq, hS1_sum_eq]; ring
    have h := (Finset.sum_eq_sum_iff_of_le hpoint_ge).mp hsum_eq
    exact fun p hp => (h p hp).symm
  have hcomp : ∀ i z, i ≠ z → (z ∈ M false i ↔ i ∉ M true z) := by
    intro i z hne
    have hp : (i, z) ∈ OD := Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩
    have heq := hpoint_eq (i, z) hp
    have hz_iff : z ∈ S0 i ↔ z ∈ M false i := by simp [S0, hne.symm]
    have hi_iff : i ∈ S1 z ↔ i ∈ M true z := by simp [S1, hne]
    rw [← hz_iff, ← hi_iff]
    by_cases h1 : z ∈ S0 i <;> by_cases h2 : i ∈ S1 z <;> simp_all
  have hindeg : ∀ v, (Finset.univ.filter (fun u => v ∈ M false u)).card = d + 1 := by
    intro v
    have hset : Finset.univ.filter (fun u => v ∈ M false u) = insert v (M true v)ᶜ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_compl]
      by_cases huv : u = v
      · subst huv; simp [hdiag false u]
      · simp [huv, hcomp u v huv]
    rw [hset, Finset.card_insert_of_notMem (by simp [hdiag true v]), Finset.card_compl,
      Fintype.card_fin, hcard_eq true v]
    omega
  exact ⟨hcard_eq, hcomp, hindeg⟩

lemma bank_ext_of_valid {n d h : ℕ} (hn : n = 2 * d + 1) {B₁ B₂ : Bank n}
    (h1 : validBank d h B₁) (h2 : validBank d h B₂) (hfalse : B₁ false = B₂ false) :
    B₁ = B₂ := by
  funext b u
  cases b
  · exact congrFun hfalse u
  · have ⟨_, hcomp1, _⟩ := validBank_structure hn h1
    have ⟨_, hcomp2, _⟩ := validBank_structure hn h2
    ext i
    by_cases hiu : i = u
    · subst hiu; simp [(h1.1 true i).1, (h2.1 true i).1]
    · have hc1 := hcomp1 i u hiu
      have hc2 := hcomp2 i u hiu
      rw [hfalse] at hc1
      tauto

lemma lost_eq_two_mul {n d h : ℕ} (hn : n = 2 * d + 1) {M B : Bank n}
    (hM : validBank d h M) (hB : validBank d h B) :
    lost M B = 2 * ∑ i : Fin n, (M false i \ B false i).card := by
  have ⟨hMc, hMcomp, _⟩ := validBank_structure hn hM
  have ⟨hBc, hBcomp, _⟩ := validBank_structure hn hB
  have htrue_eq : ∑ z : Fin n, (M true z \ B true z).card =
      ∑ i : Fin n, (B false i \ M false i).card := by
    have h1 : ∀ z : Fin n, (M true z \ B true z).card =
        ∑ i : Fin n, if i ∈ M true z ∧ i ∉ B true z then 1 else 0 := by
      intro z
      rw [← Finset.card_filter]
      congr 1; ext i; simp
    have h2 : ∀ i : Fin n, (B false i \ M false i).card =
        ∑ z : Fin n, if z ∈ B false i ∧ z ∉ M false i then 1 else 0 := by
      intro i
      rw [← Finset.card_filter]
      congr 1; ext z; simp
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => ?_
    by_cases hiz : i = z
    · subst hiz
      simp [(hM.1 false i).1, (hB.1 true i).1]
    · have hiff : (i ∈ M true z ∧ i ∉ B true z) ↔ (z ∈ B false i ∧ z ∉ M false i) := by
        rw [hMcomp i z hiz, hBcomp i z hiz]
        tauto
      by_cases hp : i ∈ M true z ∧ i ∉ B true z
      · simp [hp, hiff.mp hp]
      · simp [hp, mt hiff.mpr hp]
  have hdiff_symm : ∀ i : Fin n, (B false i \ M false i).card = (M false i \ B false i).card := by
    intro i
    have h1 := Finset.card_sdiff_add_card_inter (M false i) (B false i)
    have h2 := Finset.card_sdiff_add_card_inter (B false i) (M false i)
    rw [Finset.inter_comm] at h2
    have hm := hMc false i
    have hb := hBc false i
    omega
  unfold lost
  rw [Finset.sum_add_distrib, htrue_eq]
  simp_rw [hdiff_symm]
  ring

def diffSet {n : ℕ} (M : Bank n) (u₁ u₂ : Fin n) : Finset (Fin n) :=
  (M false u₁ \ M false u₂).erase u₁

def commonOut {n : ℕ} (M : Bank n) (u₁ u₂ : Fin n) : Finset (Fin n) :=
  ((M false u₁ ∩ M false u₂).erase u₁).erase u₂

def switchFalse {n : ℕ} (M : Bank n) (u₁ u₂ v₁ v₂ : Fin n) (u : Fin n) : Finset (Fin n) :=
  if u = u₁ then insert v₂ ((M false u₁).erase v₁)
  else if u = u₂ then insert v₁ ((M false u₂).erase v₂)
  else M false u

def switchBank {n : ℕ} (M : Bank n) (u₁ u₂ v₁ v₂ : Fin n) : Bank n :=
  fun b u =>
    if b = false then switchFalse M u₁ u₂ v₁ v₂ u
    else insert u (Finset.univ.filter (fun i => u ∉ switchFalse M u₁ u₂ v₁ v₂ i))

lemma switchBank_symm {n : ℕ} (M : Bank n) {u₁ u₂ v₁ v₂ : Fin n} (hne : u₁ ≠ u₂) :
    switchBank M u₁ u₂ v₁ v₂ = switchBank M u₂ u₁ v₂ v₁ := by
  have hf : switchFalse M u₁ u₂ v₁ v₂ = switchFalse M u₂ u₁ v₂ v₁ := by
    funext u
    unfold switchFalse
    split_ifs <;> simp_all
  funext b u
  simp [switchBank, hf]

lemma switchBank_valid_and_lost {n d h : ℕ} (hn : n = 2 * d + 1) (hdh : d + 1 ≤ 2 ^ h)
    {M : Bank n} (hM : validBank d h M)
    {u₁ u₂ v₁ v₂ : Fin n} (hu : u₁ ≠ u₂)
    (hv₁ : v₁ ∈ diffSet M u₁ u₂) (hv₂ : v₂ ∈ diffSet M u₂ u₁) :
    validBank d h (switchBank M u₁ u₂ v₁ v₂) ∧ lost M (switchBank M u₁ u₂ v₁ v₂) = 4 := by
  have ⟨hMc, hMcomp, hMindeg⟩ := validBank_structure hn hM
  have hv₁_ne_u₁ : v₁ ≠ u₁ := (Finset.mem_erase.mp hv₁).1
  have hv₁_in_u₁ : v₁ ∈ M false u₁ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv₁).2).1
  have hv₁_notin_u₂ : v₁ ∉ M false u₂ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv₁).2).2
  have hv₁_ne_u₂ : v₁ ≠ u₂ := fun h => hv₁_notin_u₂ (h ▸ (hM.1 false u₂).1)
  have hv₂_ne_u₂ : v₂ ≠ u₂ := (Finset.mem_erase.mp hv₂).1
  have hv₂_in_u₂ : v₂ ∈ M false u₂ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv₂).2).1
  have hv₂_notin_u₁ : v₂ ∉ M false u₁ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv₂).2).2
  have hv₂_ne_u₁ : v₂ ≠ u₁ := fun h => hv₂_notin_u₁ (h ▸ (hM.1 false u₁).1)
  have hv_ne : v₁ ≠ v₂ := fun h => hv₂_notin_u₁ (h ▸ hv₁_in_u₁)
  set B := switchBank M u₁ u₂ v₁ v₂
  have hB_diag_card : ∀ b i, i ∈ B b i ∧ (B b i).card ≤ d + 1 := by
    intro b i
    cases b
    · change i ∈ switchFalse M u₁ u₂ v₁ v₂ i ∧ (switchFalse M u₁ u₂ v₁ v₂ i).card ≤ d + 1
      unfold switchFalse
      split_ifs with h1 h2
      · subst h1
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hv₁_ne_u₁.symm, (hM.1 false i).1⟩), ?_⟩
        rw [Finset.card_insert_of_notMem (fun hm => hv₂_notin_u₁ (Finset.mem_of_mem_erase hm)),
          Finset.card_erase_of_mem hv₁_in_u₁, hMc false i]
        omega
      · subst h2
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hv₂_ne_u₂.symm, (hM.1 false i).1⟩), ?_⟩
        rw [Finset.card_insert_of_notMem (fun hm => hv₁_notin_u₂ (Finset.mem_of_mem_erase hm)),
          Finset.card_erase_of_mem hv₂_in_u₂, hMc false i]
        omega
      · exact ⟨(hM.1 false i).1, le_of_eq (hMc false i)⟩
    · refine ⟨by simp [B, switchBank], ?_⟩
      change (insert i (Finset.univ.filter (fun u => i ∉ switchFalse M u₁ u₂ v₁ v₂ u))).card ≤ d + 1
      have hdiag_f : ∀ u, u ∈ switchFalse M u₁ u₂ v₁ v₂ u := by
        intro u
        unfold switchFalse
        split_ifs with h1 h2
        · subst h1; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hv₁_ne_u₁.symm, (hM.1 false u).1⟩)
        · subst h2; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hv₂_ne_u₂.symm, (hM.1 false u).1⟩)
        · exact (hM.1 false u).1
      have hin_card : (Finset.univ.filter (fun u => i ∈ switchFalse M u₁ u₂ v₁ v₂ u)).card = d + 1 := by
        by_cases hi1 : i = v₁
        · subst hi1
          have hset : Finset.univ.filter (fun u => i ∈ switchFalse M u₁ u₂ i v₂ u) =
              insert u₂ ((Finset.univ.filter (fun u => i ∈ M false u)).erase u₁) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_erase]
            unfold switchFalse
            by_cases h1 : u = u₁
            · subst h1; simp [hu, hv_ne]
            · by_cases h2 : u = u₂
              · subst h2; simp [h1]
              · simp [h1, h2]
          rw [hset, Finset.card_insert_of_notMem (by simp [hv₁_notin_u₂]),
            Finset.card_erase_of_mem (by simp [hv₁_in_u₁]), hMindeg i]
          omega
        · by_cases hi2 : i = v₂
          · subst hi2
            have hset : Finset.univ.filter (fun u => i ∈ switchFalse M u₁ u₂ v₁ i u) =
                insert u₁ ((Finset.univ.filter (fun u => i ∈ M false u)).erase u₂) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_erase]
              unfold switchFalse
              by_cases h1 : u = u₁
              · subst h1; simp
              · by_cases h2 : u = u₂
                · subst h2; simp [h1, hv_ne.symm]
                · simp [h1, h2]
            rw [hset, Finset.card_insert_of_notMem (by simp [hv₂_notin_u₁]),
              Finset.card_erase_of_mem (by simp [hv₂_in_u₂]), hMindeg i]
            omega
          · have hset : Finset.univ.filter (fun u => i ∈ switchFalse M u₁ u₂ v₁ v₂ u) =
                Finset.univ.filter (fun u => i ∈ M false u) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              unfold switchFalse
              split_ifs <;> simp_all
            rw [hset, hMindeg i]
      have hnot_in : i ∉ Finset.univ.filter (fun u => i ∉ switchFalse M u₁ u₂ v₁ v₂ u) := by
        simp [hdiag_f i]
      rw [Finset.card_insert_of_notMem hnot_in]
      have hcomp_card : (Finset.univ.filter (fun u => i ∉ switchFalse M u₁ u₂ v₁ v₂ u)).card +
          (Finset.univ.filter (fun u => i ∈ switchFalse M u₁ u₂ v₁ v₂ u)).card = n := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
        have hunion : Finset.univ.filter (fun u => i ∉ switchFalse M u₁ u₂ v₁ v₂ u) ∪
            Finset.univ.filter (fun u => i ∈ switchFalse M u₁ u₂ v₁ v₂ u) = Finset.univ := by
          ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact (Classical.em _).symm
        rw [hunion, Finset.card_univ, Fintype.card_fin]
      omega
  have hB_fits : fits B := by
    rw [fits_iff B (fun b i => (hB_diag_card b i).1)]
    intro i z hne
    by_cases hmem : z ∈ B false i
    · exact Or.inl hmem
    · right
      simp only [B, switchBank, Bool.true_eq_false, ↓reduceIte, Finset.mem_insert,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr hmem
  have hB_valid : validBank d h B :=
    ⟨hB_diag_card, hB_fits, exists_circuit_of_card_le hdh B hB_diag_card⟩
  refine ⟨hB_valid, ?_⟩
  rw [lost_eq_two_mul hn hM hB_valid]
  have hsum : ∑ i : Fin n, (M false i \ B false i).card = 2 := by
    have hterm : ∀ i : Fin n, (M false i \ B false i).card = if i = u₁ ∨ i = u₂ then 1 else 0 := by
      intro i
      change (M false i \ switchFalse M u₁ u₂ v₁ v₂ i).card = _
      unfold switchFalse
      by_cases h1 : i = u₁
      · subst h1
        simp only [↓reduceIte, true_or]
        have hset : M false i \ insert v₂ ((M false i).erase v₁) = {v₁} := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, hnot⟩
            by_contra hne
            exact hnot (Or.inr ⟨hne, hx⟩)
          · rintro rfl
            exact ⟨hv₁_in_u₁, by simp [hv_ne]⟩
        simp [hset]
      · by_cases h2 : i = u₂
        · subst h2
          simp only [h1, ↓reduceIte, or_true]
          have hset : M false i \ insert v₁ ((M false i).erase v₂) = {v₂} := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
            constructor
            · rintro ⟨hx, hnot⟩
              by_contra hne
              exact hnot (Or.inr ⟨hne, hx⟩)
            · rintro rfl
              exact ⟨hv₂_in_u₂, by simp [hv_ne.symm]⟩
          simp [hset]
        · simp [h1, h2]
    simp_rw [hterm, ← Finset.card_filter]
    have hset : Finset.univ.filter (fun i : Fin n => i = u₁ ∨ i = u₂) = {u₁, u₂} := by
      ext i; simp
    rw [hset, Finset.card_pair hu]
  rw [hsum]

abbrev SwitchTuple (n : ℕ) := (Fin n × Fin n) × (Fin n × Fin n)

def switchTuples {n : ℕ} (M : Bank n) : Finset (SwitchTuple n) :=
  (Finset.univ : Finset (Fin n)).offDiag.biUnion fun p =>
    (diffSet M p.1 p.2 ×ˢ diffSet M p.2 p.1).image (fun q => (p, q))

def applySwitch {n : ℕ} (M : Bank n) (x : SwitchTuple n) : Bank n :=
  switchBank M x.1.1 x.1.2 x.2.1 x.2.2

lemma mem_switchTuples_iff {n : ℕ} (M : Bank n) (x : SwitchTuple n) :
    x ∈ switchTuples M ↔
      x.1.1 ≠ x.1.2 ∧ x.2.1 ∈ diffSet M x.1.1 x.1.2 ∧ x.2.2 ∈ diffSet M x.1.2 x.1.1 := by
  rcases x with ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩
  simp only [switchTuples, Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_product, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a₁, a₂⟩, hne, ⟨b₁, b₂⟩, ⟨hb1, hb2⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact ⟨hne, hb1, hb2⟩
  · rintro ⟨hne, hv1, hv2⟩
    exact ⟨(u₁, u₂), hne, (v₁, v₂), ⟨hv1, hv2⟩, rfl, rfl⟩

lemma card_switchTuples {n : ℕ} (M : Bank n) :
    (switchTuples M).card =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (diffSet M p.1 p.2).card * (diffSet M p.2 p.1).card := by
  unfold switchTuples
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_product]
  · intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, heq⟩ := hx2
    exact hne (Prod.mk.inj heq).1.symm

lemma two_mul_near_card {n d h : ℕ} (hn : n = 2 * d + 1) (hdh : d + 1 ≤ 2 ^ h)
    {M : Bank n} (hM : validBank d h M) {F : Finset (Bank n)} (hF : near d h M F) :
    2 * F.card =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (diffSet M p.1 p.2).card * (diffSet M p.2 p.1).card := by
  rw [← card_switchTuples M]
  have hmaps : ∀ x ∈ switchTuples M, applySwitch M x ∈ F := by
    intro x hx
    rw [mem_switchTuples_iff] at hx
    rw [hF]
    exact switchBank_valid_and_lost hn hdh hM hx.1 hx.2.1 hx.2.2
  have hfiber : ∀ B ∈ F, ((switchTuples M).filter (fun x => applySwitch M x = B)).card = 2 := by
    intro B hBF
    obtain ⟨hB, hlost⟩ := (hF B).mp hBF
    have ⟨hMc, _, hMindeg⟩ := validBank_structure hn hM
    have ⟨hBc, _, hBindeg⟩ := validBank_structure hn hB
    have hsum_minus : ∑ i : Fin n, (M false i \ B false i).card = 2 := by
      have := lost_eq_two_mul hn hM hB
      omega
    set Eminus : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun p => p.2 ∈ M false p.1 \ B false p.1)
    set Eplus : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun p => p.2 ∈ B false p.1 \ M false p.1)
    have hEminus_card : Eminus.card = 2 := by
      have h1 : Eminus.card = ∑ i : Fin n, (M false i \ B false i).card := by
        have hr : ∀ i : Fin n, (M false i \ B false i).card =
            ∑ j : Fin n, if j ∈ M false i \ B false i then 1 else 0 := by
          intro i; rw [← Finset.card_filter]; congr 1; ext j; simp
        simp_rw [hr]
        rw [← Finset.sum_product', ← Finset.card_filter]
        rfl
      rw [h1, hsum_minus]
    have hdiff_symm : ∀ i : Fin n, (B false i \ M false i).card = (M false i \ B false i).card := by
      intro i
      have h1 := Finset.card_sdiff_add_card_inter (M false i) (B false i)
      have h2 := Finset.card_sdiff_add_card_inter (B false i) (M false i)
      rw [Finset.inter_comm] at h2
      have hm := hMc false i
      have hb := hBc false i
      omega
    have hEplus_card : Eplus.card = 2 := by
      have h1 : Eplus.card = ∑ i : Fin n, (B false i \ M false i).card := by
        have hr : ∀ i : Fin n, (B false i \ M false i).card =
            ∑ j : Fin n, if j ∈ B false i \ M false i then 1 else 0 := by
          intro i; rw [← Finset.card_filter]; congr 1; ext j; simp
        simp_rw [hr]
        rw [← Finset.sum_product', ← Finset.card_filter]
        rfl
      rw [h1]
      simp_rw [hdiff_symm]
      exact hsum_minus
    obtain ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩, he_ne, hEminus_eq⟩ := Finset.card_eq_two.mp hEminus_card
    obtain ⟨f₁, f₂, hf_ne, hEplus_eq⟩ := Finset.card_eq_two.mp hEplus_card
    have hdisj : ∀ p, p ∈ Eminus → p ∉ Eplus := by
      intro p hm hp
      simp only [Eminus, Eplus, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hm hp
      exact hm.2 hp.1
    have hrow_bal : ∀ u : Fin n,
        (Eminus.filter (fun p => p.1 = u)).card = (Eplus.filter (fun p => p.1 = u)).card := by
      intro u
      have h1 : (Eminus.filter (fun p => p.1 = u)).card = (M false u \ B false u).card := by
        have : Eminus.filter (fun p => p.1 = u) = (M false u \ B false u).image (fun v => (u, v)) := by
          ext ⟨a, b⟩
          simp only [Eminus, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_sdiff, Prod.mk.injEq]
          exact ⟨fun ⟨h, ha⟩ => ⟨b, ha ▸ h, ha.symm, rfl⟩,
                 fun ⟨v, hv, ha, hb⟩ => ⟨ha ▸ hb ▸ hv, ha.symm⟩⟩
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      have h2 : (Eplus.filter (fun p => p.1 = u)).card = (B false u \ M false u).card := by
        have : Eplus.filter (fun p => p.1 = u) = (B false u \ M false u).image (fun v => (u, v)) := by
          ext ⟨a, b⟩
          simp only [Eplus, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_sdiff, Prod.mk.injEq]
          exact ⟨fun ⟨h, ha⟩ => ⟨b, ha ▸ h, ha.symm, rfl⟩,
                 fun ⟨v, hv, ha, hb⟩ => ⟨ha ▸ hb ▸ hv, ha.symm⟩⟩
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      rw [h1, h2, hdiff_symm u]
    have hcol_bal : ∀ v : Fin n,
        (Eminus.filter (fun p => p.2 = v)).card = (Eplus.filter (fun p => p.2 = v)).card := by
      intro v
      set IM := Finset.univ.filter (fun u => v ∈ M false u)
      set IB := Finset.univ.filter (fun u => v ∈ B false u)
      have h1 : (Eminus.filter (fun p => p.2 = v)).card = (IM \ IB).card := by
        have : Eminus.filter (fun p => p.2 = v) = (IM \ IB).image (fun u => (u, v)) := by
          ext ⟨a, b⟩
          simp only [Eminus, IM, IB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_sdiff, Prod.mk.injEq]
          exact ⟨fun ⟨h, hb⟩ => ⟨a, hb ▸ h, rfl, hb.symm⟩,
                 fun ⟨u, hu, ha, hb⟩ => ⟨ha ▸ hb ▸ hu, hb.symm⟩⟩
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      have h2 : (Eplus.filter (fun p => p.2 = v)).card = (IB \ IM).card := by
        have : Eplus.filter (fun p => p.2 = v) = (IB \ IM).image (fun u => (u, v)) := by
          ext ⟨a, b⟩
          simp only [Eplus, IM, IB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_sdiff, Prod.mk.injEq]
          exact ⟨fun ⟨h, hb⟩ => ⟨a, hb ▸ h, rfl, hb.symm⟩,
                 fun ⟨u, hu, ha, hb⟩ => ⟨ha ▸ hb ▸ hu, hb.symm⟩⟩
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      rw [h1, h2]
      have ha := Finset.card_sdiff_add_card_inter IM IB
      have hb := Finset.card_sdiff_add_card_inter IB IM
      rw [Finset.inter_comm] at hb
      have hm : IM.card = d + 1 := hMindeg v
      have hbv : IB.card = d + 1 := hBindeg v
      omega
    have hf_first : ∀ f ∈ Eplus, f.1 = u₁ ∨ f.1 = u₂ := by
      intro f hf
      have hpos : 0 < (Eplus.filter (fun p => p.1 = f.1)).card :=
        Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
      rw [← hrow_bal f.1] at hpos
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      have ⟨hpm, hp1⟩ := Finset.mem_filter.mp hp
      rw [hEminus_eq] at hpm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpm
      rcases hpm with rfl | rfl <;> [exact Or.inl hp1.symm; exact Or.inr hp1.symm]
    have hf_second : ∀ f ∈ Eplus, f.2 = v₁ ∨ f.2 = v₂ := by
      intro f hf
      have hpos : 0 < (Eplus.filter (fun p => p.2 = f.2)).card :=
        Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
      rw [← hcol_bal f.2] at hpos
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      have ⟨hpm, hp2⟩ := Finset.mem_filter.mp hp
      rw [hEminus_eq] at hpm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpm
      rcases hpm with rfl | rfl <;> [exact Or.inl hp2.symm; exact Or.inr hp2.symm]
    have hf1_in : f₁ ∈ Eplus := by rw [hEplus_eq]; simp
    have hf2_in : f₂ ∈ Eplus := by rw [hEplus_eq]; simp
    have hf_not_e : ∀ f ∈ Eplus, f ≠ (u₁, v₁) ∧ f ≠ (u₂, v₂) := by
      intro f hf
      refine ⟨fun h => hdisj (u₁, v₁) (by rw [hEminus_eq]; simp) (h ▸ hf),
              fun h => hdisj (u₂, v₂) (by rw [hEminus_eq]; simp) (h ▸ hf)⟩
    have hu_ne : u₁ ≠ u₂ := by
      intro heq
      have h1 := hf_first f₁ hf1_in
      have h2 := hf_second f₁ hf1_in
      have ⟨hne1, hne2⟩ := hf_not_e f₁ hf1_in
      rcases f₁ with ⟨a, b⟩
      dsimp only at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all
    have hv_ne : v₁ ≠ v₂ := by
      intro heq
      have h1 := hf_first f₁ hf1_in
      have h2 := hf_second f₁ hf1_in
      have ⟨hne1, hne2⟩ := hf_not_e f₁ hf1_in
      rcases f₁ with ⟨a, b⟩
      dsimp only at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all
    have hf_mem_swap : ∀ f ∈ Eplus, f = (u₁, v₂) ∨ f = (u₂, v₁) := by
      intro f hf
      have h1 := hf_first f hf
      have h2 := hf_second f hf
      have ⟨hne1, hne2⟩ := hf_not_e f hf
      rcases f with ⟨a, b⟩
      dsimp only at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all
    have hEplus_swap : Eplus = {(u₁, v₂), (u₂, v₁)} := by
      have hsub : Eplus ⊆ {(u₁, v₂), (u₂, v₁)} := by
        intro f hf
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hf_mem_swap f hf
      have hpair_ne : (u₁, v₂) ≠ (u₂, v₁) := fun h => hu_ne (Prod.mk.inj h).1
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hpair_ne, hEplus_card])
    have hm1 : (u₁, v₁) ∈ Eminus := by rw [hEminus_eq]; simp
    have hm2 : (u₂, v₂) ∈ Eminus := by rw [hEminus_eq]; simp
    have hp1 : (u₁, v₂) ∈ Eplus := by rw [hEplus_swap]; simp
    have hp2 : (u₂, v₁) ∈ Eplus := by rw [hEplus_swap]; simp
    simp only [Eminus, Eplus, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hm1 hm2 hp1 hp2
    have hv₁_diff : v₁ ∈ diffSet M u₁ u₂ := by
      rw [diffSet, Finset.mem_erase, Finset.mem_sdiff]
      exact ⟨fun h => hm1.2 (h ▸ (hB.1 false u₁).1), hm1.1, hp2.2⟩
    have hv₂_diff : v₂ ∈ diffSet M u₂ u₁ := by
      rw [diffSet, Finset.mem_erase, Finset.mem_sdiff]
      exact ⟨fun h => hm2.2 (h ▸ (hB.1 false u₂).1), hm2.1, hp1.2⟩
    have hB_eq : B = switchBank M u₁ u₂ v₁ v₂ := by
      apply bank_ext_of_valid hn hB (switchBank_valid_and_lost hn hdh hM hu_ne hv₁_diff hv₂_diff).1
      funext u
      ext v
      have hm_iff : (u, v) ∈ Eminus ↔ (u = u₁ ∧ v = v₁) ∨ (u = u₂ ∧ v = v₂) := by
        rw [hEminus_eq]; simp
      have hp_iff : (u, v) ∈ Eplus ↔ (u = u₁ ∧ v = v₂) ∨ (u = u₂ ∧ v = v₁) := by
        rw [hEplus_swap]; simp
      simp only [Eminus, Eplus, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hm_iff hp_iff
      change v ∈ B false u ↔ v ∈ switchFalse M u₁ u₂ v₁ v₂ u
      unfold switchFalse
      split_ifs with h1 h2
      · subst h1
        simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases hvv2 : v = v₂
        · subst hvv2; simp [hp1.1]
        · by_cases hvv1 : v = v₁
          · subst hvv1; simp [hm1.2, hvv2]
          · have hnotm : ¬(v ∈ M false u ∧ v ∉ B false u) := by
              rw [hm_iff]; simp [hu_ne, hvv1]
            have hnotp : ¬(v ∈ B false u ∧ v ∉ M false u) := by
              rw [hp_iff]; simp [hu_ne, hvv2]
            constructor
            · intro hb; refine Or.inr ⟨hvv1, ?_⟩; by_contra hm; exact hnotp ⟨hb, hm⟩
            · rintro (rfl | ⟨_, hm⟩)
              · exact False.elim (hvv2 rfl)
              · by_contra hb; exact hnotm ⟨hm, hb⟩
      · subst h2
        simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases hvv1 : v = v₁
        · subst hvv1; simp [hp2.1]
        · by_cases hvv2 : v = v₂
          · subst hvv2; simp [hm2.2, hvv1]
          · have hnotm : ¬(v ∈ M false u ∧ v ∉ B false u) := by
              rw [hm_iff]; simp [h1, hvv2]
            have hnotp : ¬(v ∈ B false u ∧ v ∉ M false u) := by
              rw [hp_iff]; simp [h1, hvv1]
            constructor
            · intro hb; refine Or.inr ⟨hvv2, ?_⟩; by_contra hm; exact hnotp ⟨hb, hm⟩
            · rintro (rfl | ⟨_, hm⟩)
              · exact False.elim (hvv1 rfl)
              · by_contra hb; exact hnotm ⟨hm, hb⟩
      · have hnotm : ¬(v ∈ M false u ∧ v ∉ B false u) := by
          rw [hm_iff]; simp [h1, h2]
        have hnotp : ¬(v ∈ B false u ∧ v ∉ M false u) := by
          rw [hp_iff]; simp [h1, h2]
        constructor
        · intro hb; by_contra hm; exact hnotp ⟨hb, hm⟩
        · intro hm; by_contra hb; exact hnotm ⟨hm, hb⟩
    set t1 : SwitchTuple n := ((u₁, u₂), (v₁, v₂))
    set t2 : SwitchTuple n := ((u₂, u₁), (v₂, v₁))
    have ht_ne : t1 ≠ t2 := fun h => hu_ne (Prod.mk.inj (Prod.mk.inj h).1).1
    have hfilt : (switchTuples M).filter (fun x => applySwitch M x = B) = {t1, t2} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, happ⟩
        rcases x with ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
        rw [mem_switchTuples_iff] at hx
        obtain ⟨ha_ne, hb1, hb2⟩ := hx
        have hb1_in : b₁ ∈ M false a₁ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hb1).2).1
        have hb2_in : b₂ ∈ M false a₂ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hb2).2).1
        have hb1_notin_a2 : b₁ ∉ M false a₂ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hb1).2).2
        have hb2_notin_a1 : b₂ ∉ M false a₁ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hb2).2).2
        have hb_ne : b₁ ≠ b₂ := fun h => hb2_notin_a1 (h ▸ hb1_in)
        have hBa1 : b₁ ∉ B false a₁ := by
          rw [← happ]
          change b₁ ∉ switchFalse M a₁ a₂ b₁ b₂ a₁
          simp [switchFalse, hb_ne]
        have hBa2 : b₂ ∉ B false a₂ := by
          rw [← happ]
          change b₂ ∉ switchFalse M a₁ a₂ b₁ b₂ a₂
          simp [switchFalse, ha_ne.symm, hb_ne.symm]
        have hm_a1 : (a₁, b₁) ∈ Eminus := by simp [Eminus, hb1_in, hBa1]
        have hm_a2 : (a₂, b₂) ∈ Eminus := by simp [Eminus, hb2_in, hBa2]
        rw [hEminus_eq] at hm_a1 hm_a2
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm_a1 hm_a2
        rcases hm_a1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hm_a2 with ⟨heq, _⟩ | ⟨rfl, rfl⟩
          · exact False.elim (ha_ne heq.symm)
          · exact Or.inl rfl
        · rcases hm_a2 with ⟨rfl, rfl⟩ | ⟨heq, _⟩
          · exact Or.inr rfl
          · exact False.elim (ha_ne heq.symm)
      · rintro (rfl | rfl)
        · refine ⟨(mem_switchTuples_iff M t1).mpr ⟨hu_ne, hv₁_diff, hv₂_diff⟩, hB_eq.symm⟩
        · refine ⟨(mem_switchTuples_iff M t2).mpr ⟨hu_ne.symm, hv₂_diff, hv₁_diff⟩, ?_⟩
          rw [hB_eq]; exact (switchBank_symm M hu_ne).symm
    rw [hfilt, Finset.card_pair ht_ne]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  rw [Finset.sum_congr rfl hfiber]
  simp [mul_comm]

lemma card_diffSet_mul_int {n t d h : ℕ} (hd : d = 2 * t + 1) (hn : n = 2 * d + 1)
    {M : Bank n} (hM : validBank d h M) (hMsym : M false = M true)
    {u₁ u₂ : Fin n} (hne : u₁ ≠ u₂) :
    ((diffSet M u₁ u₂).card : ℤ) * ((diffSet M u₂ u₁).card : ℤ) =
      (t : ℤ) * ((t : ℤ) + 1) - (2 * (t : ℤ) + 1) * (((commonOut M u₁ u₂).card : ℤ) - (t : ℤ)) +
        (((commonOut M u₁ u₂).card : ℤ) - (t : ℤ)) ^ 2 ∧
    ((diffSet M u₁ u₂).card : ℤ) + ((diffSet M u₂ u₁).card : ℤ) +
      2 * ((commonOut M u₁ u₂).card : ℤ) = 2 * (d : ℤ) - 1 := by
  have ⟨hMc, hMcomp, _⟩ := validBank_structure hn hM
  have htourn : u₂ ∈ M false u₁ ↔ u₁ ∉ M false u₂ := by
    have := hMcomp u₁ u₂ hne
    rw [← hMsym] at this
    exact this
  have hsplit : ∀ a b : Fin n, a ≠ b →
      (diffSet M a b).card + (commonOut M a b).card =
        if b ∈ M false a then d - 1 else d := by
    intro a b hab
    have hdisj : Disjoint (diffSet M a b) (commonOut M a b) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [diffSet, commonOut, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_inter] at hx1 hx2
      exact hx1.2.2 hx2.2.2.2
    have hunion : diffSet M a b ∪ commonOut M a b = ((M false a).erase a).erase b := by
      ext x
      simp only [Finset.mem_union, diffSet, commonOut, Finset.mem_erase, Finset.mem_sdiff,
        Finset.mem_inter]
      constructor
      · rintro (⟨hxa, hma, hnb⟩ | ⟨hxb, hxa, hma, _⟩)
        · exact ⟨fun h => hnb (h ▸ (hM.1 false b).1), hxa, hma⟩
        · exact ⟨hxb, hxa, hma⟩
      · rintro ⟨hxb, hxa, hma⟩
        by_cases hmb : x ∈ M false b
        · exact Or.inr ⟨hxb, hxa, hma, hmb⟩
        · exact Or.inl ⟨hxa, hma, hmb⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hcard_a : ((M false a).erase a).card = d := by
      rw [Finset.card_erase_of_mem (hM.1 false a).1, hMc false a]; omega
    split_ifs with hb
    · have hb' : b ∈ (M false a).erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      rw [Finset.card_erase_of_mem hb', hcard_a]
    · have hb' : b ∉ (M false a).erase a := fun hm => hb (Finset.mem_of_mem_erase hm)
      rw [Finset.erase_eq_of_notMem hb', hcard_a]
  have h1 := hsplit u₁ u₂ hne
  have h2 := hsplit u₂ u₁ hne.symm
  have hd_pos : 1 ≤ d := by omega
  by_cases hu12 : u₂ ∈ M false u₁
  · have hu21 : u₁ ∉ M false u₂ := htourn.mp hu12
    simp only [hu12, ↓reduceIte] at h1
    simp only [hu21, ↓reduceIte] at h2
    have h1z : ((diffSet M u₁ u₂).card : ℤ) + ((commonOut M u₁ u₂).card : ℤ) = (d : ℤ) - 1 := by
      omega
    have h2z : ((diffSet M u₂ u₁).card : ℤ) + ((commonOut M u₁ u₂).card : ℤ) = (d : ℤ) := by
      have hcomm : commonOut M u₂ u₁ = commonOut M u₁ u₂ := by
        ext x; simp only [commonOut, Finset.mem_erase, Finset.mem_inter]; tauto
      rw [hcomm] at h2; omega
    have hdz : (d : ℤ) = 2 * (t : ℤ) + 1 := by omega
    constructor
    · nlinarith
    · omega
  · have hu21 : u₁ ∈ M false u₂ := by tauto
    simp only [hu12, ↓reduceIte] at h1
    simp only [hu21, ↓reduceIte] at h2
    have h1z : ((diffSet M u₁ u₂).card : ℤ) + ((commonOut M u₁ u₂).card : ℤ) = (d : ℤ) := by
      omega
    have h2z : ((diffSet M u₂ u₁).card : ℤ) + ((commonOut M u₁ u₂).card : ℤ) = (d : ℤ) - 1 := by
      have hcomm : commonOut M u₂ u₁ = commonOut M u₁ u₂ := by
        ext x; simp only [commonOut, Finset.mem_erase, Finset.mem_inter]; tauto
      rw [hcomm] at h2; omega
    have hdz : (d : ℤ) = 2 * (t : ℤ) + 1 := by omega
    constructor
    · nlinarith
    · omega

lemma sum_commonOut_eq {n t d h : ℕ} (hd : d = 2 * t + 1) (hn : n = 2 * d + 1)
    {M : Bank n} (hM : validBank d h M) :
    ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ((commonOut M p.1 p.2).card : ℤ) =
      (n : ℤ) * ((n : ℤ) - 1) * (t : ℤ) := by
  have ⟨_, _, hMindeg⟩ := validBank_structure hn hM
  have hnat : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (commonOut M p.1 p.2).card =
      n * d * (d - 1) := by
    have h1 : ∀ p : Fin n × Fin n, (commonOut M p.1 p.2).card =
        ∑ v : Fin n, if v ≠ p.1 ∧ v ≠ p.2 ∧ v ∈ M false p.1 ∧ v ∈ M false p.2 then 1 else 0 := by
      intro ⟨u₁, u₂⟩
      rw [← Finset.card_filter]
      congr 1; ext v
      simp only [commonOut, Finset.mem_erase, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and]
      tauto
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hv : ∀ v : Fin n,
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
          (if v ≠ p.1 ∧ v ≠ p.2 ∧ v ∈ M false p.1 ∧ v ∈ M false p.2 then 1 else 0) =
        d * (d - 1) := by
      intro v
      set InV := (Finset.univ.filter (fun u => v ∈ M false u)).erase v
      have hInV_card : InV.card = d := by
        rw [Finset.card_erase_of_mem (by simp [(hM.1 false v).1]), hMindeg v]; omega
      have hset : ((Finset.univ : Finset (Fin n)).offDiag.filter
          (fun p => v ≠ p.1 ∧ v ≠ p.2 ∧ v ∈ M false p.1 ∧ v ∈ M false p.2)) = InV.offDiag := by
        ext ⟨u₁, u₂⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          InV, Finset.mem_erase]
        tauto
      rw [← Finset.card_filter, hset, Finset.offDiag_card, hInV_card]
      zify [show d ≤ d * d by nlinarith, show 1 ≤ d by omega]
      ring
    simp_rw [hv]
    simp [mul_assoc]
  have hcast : (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ((commonOut M p.1 p.2).card : ℤ)) =
      ((n * d * (d - 1) : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, hnat]
  rw [hcast]
  have hd_pos : 1 ≤ d := by omega
  push_cast [Nat.cast_sub hd_pos]
  have hdz : (d : ℤ) = 2 * (t : ℤ) + 1 := by omega
  have hnz : (n : ℤ) = 2 * (d : ℤ) + 1 := by omega
  rw [hnz, hdz]
  ring

lemma two_mul_near_card_formula {n t d h : ℕ} (hd : d = 2 * t + 1) (hn : n = 2 * d + 1)
    (hdh : d + 1 ≤ 2 ^ h) {M : Bank n} (hM : validBank d h M) (hMsym : M false = M true)
    {F : Finset (Bank n)} (hF : near d h M F) :
    2 * (F.card : ℤ) =
      2 * ((n.choose 2 * t * (t + 1) : ℕ) : ℤ) +
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
          (((commonOut M p.1 p.2).card : ℤ) - (t : ℤ)) ^ 2 := by
  have h2F := two_mul_near_card hn hdh hM hF
  have hcast : 2 * (F.card : ℤ) =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        ((diffSet M p.1 p.2).card : ℤ) * ((diffSet M p.2 p.1).card : ℤ) := by
    have : ((2 * F.card : ℕ) : ℤ) =
        ((∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
          (diffSet M p.1 p.2).card * (diffSet M p.2 p.1).card : ℕ) : ℤ) := by
      exact_mod_cast h2F
    push_cast at this
    exact this
  rw [hcast]
  have hterm : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      ((diffSet M p.1 p.2).card : ℤ) * ((diffSet M p.2 p.1).card : ℤ) =
        (t : ℤ) * ((t : ℤ) + 1) - (2 * (t : ℤ) + 1) * (((commonOut M p.1 p.2).card : ℤ) - (t : ℤ)) +
          (((commonOut M p.1 p.2).card : ℤ) - (t : ℤ)) ^ 2 := fun p hp =>
    (card_diffSet_mul_int hd hn hM hMsym (Finset.mem_offDiag.mp hp).2.2).1
  rw [Finset.sum_congr rfl hterm]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hOD_card : (((Finset.univ : Finset (Fin n)).offDiag.card : ℕ) : ℤ) =
      (n : ℤ) * ((n : ℤ) - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    have h1 : n ≤ n * n := Nat.le_mul_self n
    rw [Nat.cast_sub h1]
    push_cast; ring
  have hsum_zero : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      (((commonOut M p.1 p.2).card : ℤ) - (t : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib, sum_commonOut_eq hd hn hM, Finset.sum_const, nsmul_eq_mul,
      hOD_card]
    ring
  rw [hsum_zero, mul_zero, sub_zero, Finset.sum_const, nsmul_eq_mul, hOD_card]
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
    obtain ⟨k, hk⟩ := heven
    omega
  have hchoose_z : 2 * ((n.choose 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    have hn1 : 1 ≤ n := by omega
    have : ((2 * n.choose 2 : ℕ) : ℤ) = ((n * (n - 1) : ℕ) : ℤ) := by exact_mod_cast hchoose
    push_cast [Nat.cast_sub hn1] at this
    exact this
  push_cast
  linear_combination (t : ℤ) * ((t : ℤ) + 1) * (-hchoose_z)

/-! ### Section 5: Sign matrix, Gram identity, Cauchy-Schwarz, and Conjunct 1 -/

def signMat {n : ℕ} (M : Bank n) (i j : Fin n) : ℤ :=
  if i = j then 0 else if j ∈ M false i then 1 else -1

lemma signMat_skew {n d h : ℕ} (hn : n = 2 * d + 1)
    {M : Bank n} (hM : validBank d h M) (hMsym : M false = M true) (i j : Fin n) :
    signMat M j i = -signMat M i j := by
  have ⟨_, hMcomp, _⟩ := validBank_structure hn hM
  unfold signMat
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    have ht : j ∈ M false i ↔ i ∉ M false j := by
      have := hMcomp i j hij
      rw [← hMsym] at this
      exact this
    by_cases hm : j ∈ M false i
    · simp [hij, hji, hm, ht.mp hm]
    · have hm' : i ∈ M false j := by tauto
      simp [hij, hji, hm, hm']

lemma signMat_row_sum {n d h : ℕ} (hn : n = 2 * d + 1)
    {M : Bank n} (hM : validBank d h M) (i : Fin n) :
    ∑ j : Fin n, signMat M i j = 0 := by
  have ⟨hMc, _, _⟩ := validBank_structure hn hM
  have hsplit : ∑ j : Fin n, signMat M i j =
      (((M false i).erase i).card : ℤ) - (((Finset.univ \ M false i)).card : ℤ) := by
    have h1 : ∀ j : Fin n, signMat M i j =
        (if j ∈ (M false i).erase i then (1 : ℤ) else 0) -
        (if j ∈ Finset.univ \ M false i then (1 : ℤ) else 0) := by
      intro j
      unfold signMat
      by_cases hij : i = j
      · subst hij; simp [(hM.1 false i).1]
      · by_cases hm : j ∈ M false i
        · simp [hij, Ne.symm hij, hm]
        · simp [hij, Ne.symm hij, hm]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_boole]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsplit, Finset.card_erase_of_mem (hM.1 false i).1, Finset.card_sdiff,
    Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hMc false i]
  omega

lemma signMat_gram_diag {n : ℕ} (M : Bank n) (u : Fin n) :
    ∑ w : Fin n, signMat M u w * signMat M u w = (n : ℤ) - 1 := by
  have hterm : ∀ w : Fin n, signMat M u w * signMat M u w = if u = w then 0 else 1 := by
    intro w; unfold signMat; split_ifs <;> ring
  simp_rw [hterm]
  have hsum : ∑ w : Fin n, (if u = w then (0 : ℤ) else 1) =
      ∑ w : Fin n, ((1 : ℤ) - if u = w then 1 else 0) := by
    refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
  rw [hsum, Finset.sum_sub_distrib]
  simp

lemma signMat_gram_offdiag {n t d h : ℕ} (hd : d = 2 * t + 1) (hn : n = 2 * d + 1)
    {M : Bank n} (hM : validBank d h M) (hMsym : M false = M true)
    {u v : Fin n} (hne : u ≠ v) :
    ∑ w : Fin n, signMat M u w * signMat M v w =
      4 * (((commonOut M u v).card : ℤ) - (t : ℤ)) - 1 := by
  set U := ((Finset.univ : Finset (Fin n)).erase u).erase v
  have hU_card : (U.card : ℤ) = (n : ℤ) - 2 := by
    have hv_in : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
    rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin]
    have : 2 ≤ n := by omega
    omega
  have hsum_U : ∑ w : Fin n, signMat M u w * signMat M v w =
      ∑ w ∈ U, signMat M u w * signMat M v w := by
    symm
    apply Finset.sum_subset (Finset.subset_univ U)
    intro w _ hw
    have : w = u ∨ w = v := by
      simp only [U, Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hw
      by_cases h1 : w = v
      · exact Or.inr h1
      · exact Or.inl (hw h1)
    rcases this with rfl | rfl <;> simp [signMat]
  rw [hsum_U]
  set Dset := diffSet M u v ∪ diffSet M v u
  have hD_sub : Dset ⊆ U := by
    intro w hw
    simp only [Dset, Finset.mem_union, diffSet, Finset.mem_erase, Finset.mem_sdiff] at hw
    simp only [U, Finset.mem_erase, Finset.mem_univ, and_true]
    rcases hw with ⟨hwu, hmu, hnv⟩ | ⟨hwv, hmv, hnu⟩
    · exact ⟨fun h => hnv (h ▸ (hM.1 false v).1), hwu⟩
    · exact ⟨hwv, fun h => hnu (h ▸ (hM.1 false u).1)⟩
  have hD_disj : Disjoint (diffSet M u v) (diffSet M v u) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [diffSet, Finset.mem_erase, Finset.mem_sdiff] at h1 h2
    exact h1.2.2 h2.2.1
  have hD_card : (Dset.card : ℤ) = ((diffSet M u v).card : ℤ) + ((diffSet M v u).card : ℤ) := by
    rw [Finset.card_union_of_disjoint hD_disj]; push_cast; rfl
  have hval : ∀ w ∈ U, signMat M u w * signMat M v w = 1 - 2 * (if w ∈ Dset then (1 : ℤ) else 0) := by
    intro w hw
    simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hw
    have hwu : u ≠ w := hw.2.symm
    have hwv : v ≠ w := hw.1.symm
    have hmemD : w ∈ Dset ↔ (w ∈ M false u ∧ w ∉ M false v) ∨ (w ∈ M false v ∧ w ∉ M false u) := by
      simp only [Dset, Finset.mem_union, diffSet, Finset.mem_erase, Finset.mem_sdiff,
        hw.1, hw.2, ne_eq, not_false_eq_true, true_and]
    unfold signMat
    simp only [hwu, hwv, ↓reduceIte]
    by_cases h1 : w ∈ M false u <;> by_cases h2 : w ∈ M false v <;> simp_all
  rw [Finset.sum_congr rfl hval, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, mul_one, hU_card]
  have hD_sum : ∑ w ∈ U, (if w ∈ Dset then (1 : ℤ) else 0) = (Dset.card : ℤ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hD_sub]
  rw [hD_sum, hD_card]
  have hlin := (card_diffSet_mul_int hd hn hM hMsym hne).2
  have hdz : (d : ℤ) = 2 * (t : ℤ) + 1 := by omega
  have hnz : (n : ℤ) = 2 * (d : ℤ) + 1 := by omega
  linarith

lemma sq_sum_le_card_mul_sum_sq_int {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℤ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i j, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * (f i * f j) + (f j) ^ 2 := fun i j => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

lemma conjunct1 {n t d h : ℕ} (hd : d = 2 * t + 1) (hn : n = 2 * d + 1) (hdh : d + 1 ≤ 2 ^ h)
    {M B : Bank n} (hM : validBank d h M) (hMsym : M false = M true)
    (hB : validBank d h B) (hBsym : B false = B true)
    {F G : Finset (Bank n)} (hF : near d h M F) (hG : near d h B G)
    (hFcard : F.card = n.choose 2 * t * (t + 1))
    (X : Finset (Fin n))
    (hX : ∀ i j, i ∉ X ∨ j ∉ X → (j ∈ M false i ↔ j ∈ B false i)) :
    (n - (X.card - 1) ^ 2) * Finset.univ.sum (fun i : Fin n => (M false i \ B false i).card) ≤
      2 * (G.card - F.card) := by
  set a := Finset.univ.sum (fun i : Fin n => (M false i \ B false i).card)
  set r := X.card
  by_cases hnr : n ≤ (r - 1) ^ 2
  · have : n - (r - 1) ^ 2 = 0 := Nat.sub_eq_zero_of_le hnr
    rw [this, zero_mul]
    exact Nat.zero_le _
  have hlt : (r - 1) ^ 2 < n := Nat.lt_of_not_ge hnr
  -- Step 1: M is doubly regular, and F.card ≤ G.card with 32*(G.card - F.card) = ∑_{u≠v} (TT_{u,v}+1)^2
  have hF_form := two_mul_near_card_formula hd hn hdh hM hMsym hF
  have hG_form := two_mul_near_card_formula hd hn hdh hB hBsym hG
  have hM_sum_zero : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      (((commonOut M p.1 p.2).card : ℤ) - (t : ℤ)) ^ 2 = 0 := by
    have hFz : (F.card : ℤ) = ((n.choose 2 * t * (t + 1) : ℕ) : ℤ) := by exact_mod_cast hFcard
    linarith
  have hM_c : ∀ u v : Fin n, u ≠ v → ((commonOut M u v).card : ℤ) = (t : ℤ) := by
    intro u v huv
    have hnonneg : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (0 : ℤ) ≤ (((commonOut M p.1 p.2).card : ℤ) - (t : ℤ)) ^ 2 :=
      fun _ _ => sq_nonneg _
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hM_sum_zero (u, v)
      (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, huv⟩)
    have hsq : (((commonOut M u v).card : ℤ) - (t : ℤ)) = 0 := sq_eq_zero_iff.mp hzero
    linarith
  have hFG_le : F.card ≤ G.card := by
    have hnonneg : 0 ≤ ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (((commonOut B p.1 p.2).card : ℤ) - (t : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hFz : (F.card : ℤ) = ((n.choose 2 * t * (t + 1) : ℕ) : ℤ) := by exact_mod_cast hFcard
    have : (F.card : ℤ) ≤ (G.card : ℤ) := by linarith
    exact_mod_cast this
  set S := signMat M
  set T := signMat B
  set D : Fin n → Fin n → ℤ := fun i j => T i j - S i j
  have hS_gram : ∀ u v : Fin n,
      ∑ w : Fin n, S u w * S v w = (if u = v then (n : ℤ) else 0) - 1 := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [S, signMat_gram_diag]
    · simp only [huv, ↓reduceIte, zero_sub]
      have hg := signMat_gram_offdiag hd hn hM hMsym huv
      rw [hM_c u v huv] at hg
      linarith
  have h32e : 32 * ((G.card : ℤ) - (F.card : ℤ)) =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (∑ w : Fin n, T p.1 w * T p.2 w + 1) ^ 2 := by
    have hterm : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (∑ w : Fin n, T p.1 w * T p.2 w + 1) ^ 2 =
          16 * (((commonOut B p.1 p.2).card : ℤ) - (t : ℤ)) ^ 2 := by
      intro p hp
      have hg := signMat_gram_offdiag hd hn hB hBsym (Finset.mem_offDiag.mp hp).2.2
      rw [show ∑ w, T p.1 w * T p.2 w = 4 * (((commonOut B p.1 p.2).card : ℤ) - (t : ℤ)) - 1 from hg]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hFz : (F.card : ℤ) = ((n.choose 2 * t * (t + 1) : ℕ) : ℤ) := by exact_mod_cast hFcard
    linarith
  -- Step 2: Properties of D
  have hD_supp : ∀ i j, i ∉ X ∨ j ∉ X → D i j = 0 := by
    intro i j hij
    have hiff := hX i j hij
    simp only [D, T, S, signMat]
    by_cases heq : i = j
    · simp [heq]
    · by_cases hm : j ∈ M false i
      · simp [heq, hm, hiff.mp hm]
      · simp [heq, hm, mt hiff.mpr hm]
  have hD_row_sum : ∀ i, ∑ j : Fin n, D i j = 0 := by
    intro i
    simp only [D, Finset.sum_sub_distrib, T, S, signMat_row_sum hn hB, signMat_row_sum hn hM, sub_self]
  have hD_norm : ∑ i ∈ X, ∑ j : Fin n, (D i j) ^ 2 = 8 * (a : ℤ) := by
    have hall : ∑ i : Fin n, ∑ j : Fin n, (D i j) ^ 2 = ∑ i ∈ X, ∑ j : Fin n, (D i j) ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ X)
      intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      rw [hD_supp i j (Or.inl hi)]; ring
    rw [← hall]
    have ⟨hMc, _, _⟩ := validBank_structure hn hM
    have ⟨hBc, _, _⟩ := validBank_structure hn hB
    have hrow : ∀ i : Fin n, ∑ j : Fin n, (D i j) ^ 2 = 8 * ((M false i \ B false i).card : ℤ) := by
      intro i
      have hterm : ∀ j : Fin n, (D i j) ^ 2 =
          4 * ((if j ∈ M false i \ B false i then (1 : ℤ) else 0) +
               (if j ∈ B false i \ M false i then (1 : ℤ) else 0)) := by
        intro j
        by_cases hij : i = j
        · subst hij
          simp [D, T, S, signMat, (hM.1 false i).1, (hB.1 false i).1]
        · simp only [D, T, S, signMat, hij, ↓reduceIte, Finset.mem_sdiff]
          by_cases hm : j ∈ M false i <;> by_cases hb : j ∈ B false i <;> simp [hm, hb]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hsym : (B false i \ M false i).card = (M false i \ B false i).card := by
        have h1 := Finset.card_sdiff_add_card_inter (M false i) (B false i)
        have h2 := Finset.card_sdiff_add_card_inter (B false i) (M false i)
        rw [Finset.inter_comm] at h2
        have hm := hMc false i
        have hb := hBc false i
        omega
      rw [hsym]
      ring
    simp_rw [hrow, ← Finset.mul_sum]
    simp [a]
  -- Step 3: Total squared action of S on any zero-sum vector x
  have hS_action : ∀ x : Fin n → ℤ, (∑ w : Fin n, x w = 0) →
      ∑ v : Fin n, (∑ w : Fin n, x w * S v w) ^ 2 = (n : ℤ) * ∑ w : Fin n, (x w) ^ 2 := by
    intro x hx
    have hexp : ∀ v : Fin n, (∑ w : Fin n, x w * S v w) ^ 2 =
        ∑ w1 : Fin n, ∑ w2 : Fin n, x w1 * x w2 * (S v w1 * S v w2) := by
      intro v
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w2 _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ w1 : Fin n,
        ∑ v : Fin n, ∑ w2 : Fin n, x w1 * x w2 * (S v w1 * S v w2) =
        ∑ w2 : Fin n, x w1 * x w2 * (∑ v : Fin n, S v w1 * S v w2) := by
      intro w1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w2 _ => by rw [← Finset.mul_sum]
    simp_rw [hswap]
    have hcol_gram : ∀ w1 w2 : Fin n,
        ∑ v : Fin n, S v w1 * S v w2 = (if w1 = w2 then (n : ℤ) else 0) - 1 := by
      intro w1 w2
      have hskew : ∀ v : Fin n, S v w1 * S v w2 = S w1 v * S w2 v := by
        intro v
        dsimp only [S]
        rw [signMat_skew hn hM hMsym w1 v, signMat_skew hn hM hMsym w2 v]
        ring
      simp_rw [hskew]
      exact hS_gram w1 w2
    simp_rw [hcol_gram, mul_sub, mul_one, Finset.sum_sub_distrib]
    have hdiag_part : ∑ w1 : Fin n, ∑ w2 : Fin n, x w1 * x w2 * (if w1 = w2 then (n : ℤ) else 0) =
        (n : ℤ) * ∑ w1 : Fin n, (x w1) ^ 2 := by
      have hinner : ∀ w1 : Fin n,
          ∑ w2 : Fin n, x w1 * x w2 * (if w1 = w2 then (n : ℤ) else 0) = (n : ℤ) * (x w1) ^ 2 := by
        intro w1
        rw [Finset.sum_eq_single w1]
        · simp [sq]; ring
        · intro w2 _ hne; simp [hne.symm]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      simp_rw [hinner, ← Finset.mul_sum]
    have hoff_part : ∑ w1 : Fin n, ∑ w2 : Fin n, x w1 * x w2 = 0 := by
      simp_rw [← Finset.mul_sum, hx, mul_zero, Finset.sum_const_zero]
    rw [hdiag_part, hoff_part, sub_zero]
  -- Step 4: Inside block bound for x supported on X
  have hinside : ∀ x : Fin n → ℤ, (∀ w ∉ X, x w = 0) →
      ∑ v ∈ X, (∑ w : Fin n, x w * S v w) ^ 2 ≤
        ((r - 1 : ℕ) : ℤ) ^ 2 * ∑ w : Fin n, (x w) ^ 2 := by
    intro x hsupp
    by_cases hr0 : r = 0
    · have hXempty : X = ∅ := Finset.card_eq_zero.mp hr0
      simp [hXempty, hr0]
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hr_cast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    have hpt : ∀ v ∈ X, (∑ w : Fin n, x w * S v w) ^ 2 ≤
        ((r - 1 : ℕ) : ℤ) * ∑ w ∈ X.erase v, (x w) ^ 2 := by
      intro v hv
      have hred : ∑ w : Fin n, x w * S v w = ∑ w ∈ X.erase v, x w * S v w := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro w _ hw
        by_cases hwv : w = v
        · subst hwv; simp [S, signMat]
        · have hwX : w ∉ X := fun h => hw (Finset.mem_erase.mpr ⟨hwv, h⟩)
          rw [hsupp w hwX, zero_mul]
      rw [hred]
      have hcs := sq_sum_le_card_mul_sum_sq_int (X.erase v) (fun w => x w * S v w)
      have hcard_er : (X.erase v).card = r - 1 := Finset.card_erase_of_mem hv
      rw [hcard_er] at hcs
      have hsq_eq : ∑ w ∈ X.erase v, (x w * S v w) ^ 2 = ∑ w ∈ X.erase v, (x w) ^ 2 := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have hvw : v ≠ w := (Finset.mem_erase.mp hw).1.symm
        have hSsq : (S v w) ^ 2 = 1 := by
          unfold S signMat; simp only [hvw, ↓reduceIte]; split_ifs <;> ring
        calc (x w * S v w) ^ 2 = (x w) ^ 2 * (S v w) ^ 2 := by ring
          _ = (x w) ^ 2 := by rw [hSsq, mul_one]
      rw [hsq_eq] at hcs
      exact hcs
    calc ∑ v ∈ X, (∑ w : Fin n, x w * S v w) ^ 2
        ≤ ∑ v ∈ X, ((r - 1 : ℕ) : ℤ) * ∑ w ∈ X.erase v, (x w) ^ 2 := Finset.sum_le_sum hpt
      _ = ((r - 1 : ℕ) : ℤ) * ∑ v ∈ X, ∑ w ∈ X.erase v, (x w) ^ 2 := by rw [← Finset.mul_sum]
      _ = ((r - 1 : ℕ) : ℤ) * ∑ w ∈ X, ((r - 1 : ℕ) : ℤ) * (x w) ^ 2 := by
          congr 1
          have h1 : ∀ v ∈ X, ∑ w ∈ X.erase v, (x w) ^ 2 =
              ∑ w ∈ X, if w ≠ v then (x w) ^ 2 else 0 := by
            intro v _
            rw [← Finset.sum_filter]
            congr 1; ext w; simp [Finset.mem_erase]; tauto
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [← Finset.sum_filter]
          have hfilt : X.filter (fun v => w ≠ v) = X.erase w := by
            ext v; simp [Finset.mem_erase]; tauto
          rw [hfilt, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hw]
      _ = ((r - 1 : ℕ) : ℤ) ^ 2 * ∑ w ∈ X, (x w) ^ 2 := by
          rw [← Finset.mul_sum]; ring
      _ = ((r - 1 : ℕ) : ℤ) ^ 2 * ∑ w : Fin n, (x w) ^ 2 := by
          congr 1
          apply Finset.sum_subset (Finset.subset_univ X)
          intro w _ hw
          rw [hsupp w hw]; ring
  -- Step 5: Cross blocks of T T^T
  have hcross_eq : ∀ u ∈ X, ∀ v ∈ Xᶜ,
      ∑ w : Fin n, T u w * T v w + 1 = ∑ w : Fin n, D u w * S v w := by
    intro u hu v hv
    have hv_notX : v ∉ X := Finset.mem_compl.mp hv
    have huv : u ≠ v := fun h => hv_notX (h ▸ hu)
    have hTv : ∀ w, T v w = S v w := by
      intro w
      have := hD_supp v w (Or.inl hv_notX)
      dsimp only [D] at this
      linarith
    have hTu : ∀ w, T u w = S u w + D u w := fun w => by dsimp only [D]; ring
    have hterm : ∀ w, T u w * T v w = S u w * S v w + D u w * S v w := by
      intro w; rw [hTu w, hTv w]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hSuv := hS_gram u v
    simp only [huv, ↓reduceIte, zero_sub] at hSuv
    linarith
  have hcross_le : 2 * ∑ u ∈ X, ∑ v ∈ Xᶜ, (∑ w : Fin n, D u w * S v w) ^ 2 ≤
      32 * ((G.card : ℤ) - (F.card : ℤ)) := by
    rw [h32e]
    set B1 := X ×ˢ Xᶜ
    set B2 := Xᶜ ×ˢ X
    have hB1_sub : B1 ⊆ (Finset.univ : Finset (Fin n)).offDiag := by
      intro ⟨u, v⟩ h
      simp only [B1, Finset.mem_product, Finset.mem_compl] at h
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, fun heq => h.2 ((show u = v from heq) ▸ h.1)⟩
    have hB2_sub : B2 ⊆ (Finset.univ : Finset (Fin n)).offDiag := by
      intro ⟨u, v⟩ h
      simp only [B2, Finset.mem_product, Finset.mem_compl] at h
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, fun heq => h.1 ((show u = v from heq) ▸ h.2)⟩
    have hB_disj : Disjoint B1 B2 := by
      rw [Finset.disjoint_left]
      intro ⟨u, v⟩ h1 h2
      simp only [B1, B2, Finset.mem_product, Finset.mem_compl] at h1 h2
      exact h2.1 h1.1
    have hsub_le : ∑ p ∈ B1 ∪ B2, (∑ w : Fin n, T p.1 w * T p.2 w + 1) ^ 2 ≤
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (∑ w : Fin n, T p.1 w * T p.2 w + 1) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hB1_sub hB2_sub)
        (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_union hB_disj] at hsub_le
    have hB1_eq : ∑ p ∈ B1, (∑ w : Fin n, T p.1 w * T p.2 w + 1) ^ 2 =
        ∑ u ∈ X, ∑ v ∈ Xᶜ, (∑ w : Fin n, D u w * S v w) ^ 2 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
      rw [hcross_eq u hu v hv]
    have hB2_eq : ∑ p ∈ B2, (∑ w : Fin n, T p.1 w * T p.2 w + 1) ^ 2 =
        ∑ u ∈ X, ∑ v ∈ Xᶜ, (∑ w : Fin n, D u w * S v w) ^ 2 := by
      rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
      have hcomm : ∑ w : Fin n, T v w * T u w = ∑ w : Fin n, T u w * T v w :=
        Finset.sum_congr rfl fun w _ => mul_comm _ _
      rw [hcomm, hcross_eq u hu v hv]
    linarith
  -- Step 6: Combine per-row outside action bound and sum over u ∈ X
  have hout_row : ∀ u ∈ X,
      ((n : ℤ) - ((r - 1 : ℕ) : ℤ) ^ 2) * ∑ w : Fin n, (D u w) ^ 2 ≤
        ∑ v ∈ Xᶜ, (∑ w : Fin n, D u w * S v w) ^ 2 := by
    intro u _
    have htot := hS_action (D u) (hD_row_sum u)
    have hins := hinside (D u) (fun w hw => hD_supp u w (Or.inr hw))
    have hsplit : ∑ v : Fin n, (∑ w : Fin n, D u w * S v w) ^ 2 =
        ∑ v ∈ X, (∑ w : Fin n, D u w * S v w) ^ 2 +
        ∑ v ∈ Xᶜ, (∑ w : Fin n, D u w * S v w) ^ 2 := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    linarith
  have hsum_out : ((n : ℤ) - ((r - 1 : ℕ) : ℤ) ^ 2) * (8 * (a : ℤ)) ≤
      ∑ u ∈ X, ∑ v ∈ Xᶜ, (∑ w : Fin n, D u w * S v w) ^ 2 := by
    rw [← hD_norm, Finset.mul_sum]
    exact Finset.sum_le_sum hout_row
  have hineq_z : ((n : ℤ) - ((r - 1 : ℕ) : ℤ) ^ 2) * (a : ℤ) ≤
      2 * ((G.card : ℤ) - (F.card : ℤ)) := by
    linarith
  have hcast_lhs : (((n - (r - 1) ^ 2) * a : ℕ) : ℤ) =
      ((n : ℤ) - ((r - 1 : ℕ) : ℤ) ^ 2) * (a : ℤ) := by
    have hle : (r - 1) ^ 2 ≤ n := Nat.le_of_lt hlt
    push_cast [Nat.cast_sub hle]
    rfl
  have hcast_rhs : ((2 * (G.card - F.card) : ℕ) : ℤ) =
      2 * ((G.card : ℤ) - (F.card : ℤ)) := by
    push_cast [Nat.cast_sub hFG_le]
    rfl
  exact_mod_cast (show (((n - (r - 1) ^ 2) * a : ℕ) : ℤ) ≤ ((2 * (G.card - F.card) : ℕ) : ℤ) by
    rw [hcast_lhs, hcast_rhs]; exact hineq_z)

lemma main_proof :
∀ n : Nat, 1 ≤ n →
  let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
    ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
  let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
  let shallow := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (h : Nat) =>
    ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
      ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)
  ∀ t h : Nat, 1 ≤ t →
    let d := 2*t+1
    n = 2*d+1 → d+1 ≤ 2^h →
    let valid := fun (M : Bool → Fin n → Finset (Fin n)) =>
      (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d+1) ∧ fits M ∧
        ∃ C, makes M C ∧ shallow C h
    let lost := fun (M B : Bool → Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n =>
        (M false i \ B false i).card + (M true i \ B true i).card)
    let near := fun (M : Bool → Fin n → Finset (Fin n))
        (F : Finset (Bool → Fin n → Finset (Fin n))) =>
      ∀ B, B ∈ F ↔ valid B ∧ lost M B = 4
    ∀ M B, valid M → M false = M true → valid B → B false = B true →
      ∀ F G, near M F → near B G → F.card = (n.choose 2)*t*(t+1) →
      ∀ X : Finset (Fin n),
        (∀ i j, i ∉ X ∨ j ∉ X → (j ∈ M false i ↔ j ∈ B false i)) →
        let a := Finset.univ.sum (fun i : Fin n => (M false i \ B false i).card)
        let r := X.card
        (n-(r-1)^2)*a ≤ 2*(G.card-F.card) ∧
        (d+1 = 2^h → ∀ C, makes M C → shallow C h →
          ∃ C', makes B C' ∧ shallow C' h ∧ C'.size ≤ C.size+h*a) := by
  intro n _ fits' makes' shallow' t h _ d hn hdh valid' lost' near' M B hM hMsym hB hBsym
    F G hF hG hFcard X hX a r
  have hM' : validBank d h M := hM
  have hB' : validBank d h B := hB
  have hF' : near d h M F := hF
  have hG' : near d h B G := hG
  refine ⟨?_, ?_⟩
  · exact conjunct1 rfl hn hdh hM' hMsym hB' hBsym hF' hG' hFcard X hX
  · intro hd_pow C hC_makes hC_shallow
    have ⟨hMc, _, _⟩ := validBank_structure hn hM'
    have ⟨hBc, _, _⟩ := validBank_structure hn hB'
    exact conjunct2 hd_pow M B (hMc false) (hBc false) hBsym C hC_makes hC_shallow

end PEqualNP.Outside.L_lib_1977

theorem PEqualNP.Outside.L_lib_1977 :
∀ n : Nat, 1 ≤ n →
  let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
    ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
  let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
  let shallow := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (h : Nat) =>
    ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
      ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)
  ∀ t h : Nat, 1 ≤ t →
    let d := 2*t+1
    n = 2*d+1 → d+1 ≤ 2^h →
    let valid := fun (M : Bool → Fin n → Finset (Fin n)) =>
      (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d+1) ∧ fits M ∧
        ∃ C, makes M C ∧ shallow C h
    let lost := fun (M B : Bool → Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n =>
        (M false i \ B false i).card + (M true i \ B true i).card)
    let near := fun (M : Bool → Fin n → Finset (Fin n))
        (F : Finset (Bool → Fin n → Finset (Fin n))) =>
      ∀ B, B ∈ F ↔ valid B ∧ lost M B = 4
    ∀ M B, valid M → M false = M true → valid B → B false = B true →
      ∀ F G, near M F → near B G → F.card = (n.choose 2)*t*(t+1) →
      ∀ X : Finset (Fin n),
        (∀ i j, i ∉ X ∨ j ∉ X → (j ∈ M false i ↔ j ∈ B false i)) →
        let a := Finset.univ.sum (fun i : Fin n => (M false i \ B false i).card)
        let r := X.card
        (n-(r-1)^2)*a ≤ 2*(G.card-F.card) ∧
        (d+1 = 2^h → ∀ C, makes M C → shallow C h →
          ∃ C', makes B C' ∧ shallow C' h ∧ C'.size ≤ C.size+h*a) :=
  PEqualNP.Outside.L_lib_1977.main_proof

