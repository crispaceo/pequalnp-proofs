import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67347

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

/-! ## Section 0: Matrices and Submatrix -/

def M6 (i j : Fin 6) : Bool := Nat.testBit 28250334614 (6 * i.val + j.val)
def M3 (i j : Fin 3) : Bool := Nat.testBit 171 (3 * i.val + j.val)

def rowMap : Fin 3 → Fin 6
  | ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ => ⟨3, by omega⟩
  | ⟨2, _⟩ => ⟨5, by omega⟩

def colMap : Fin 3 → Fin 6
  | ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ => ⟨3, by omega⟩
  | ⟨2, _⟩ => ⟨5, by omega⟩

theorem M6_sub (i j : Fin 3) : M6 (rowMap i) (colMap j) = M3 i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-! ## Section 1: Basic `Circuit.wires` and Monotonicity Lemmas -/

private theorem foldl_append_length (f : List Bool → Gate → Bool) :
    ∀ (gs : List Gate) (x : List Bool),
      (gs.foldl (fun w g => w ++ [f w g]) x).length = x.length + gs.length
  | [], x => by simp
  | g :: gs, x => by
    simp only [List.foldl_cons, List.length_cons]
    rw [foldl_append_length f gs (x ++ [f x g]), List.length_append]
    simp; omega

private theorem foldl_append_getD_lt (f : List Bool → Gate → Bool) :
    ∀ (gs : List Gate) (x : List Bool) (i : ℕ),
      i < x.length → (gs.foldl (fun w g => w ++ [f w g]) x).getD i false = x.getD i false
  | [], _, _, _ => rfl
  | g :: gs, x, i, hi => by
    simp only [List.foldl_cons]
    have hi' : i < (x ++ [f x g]).length := by simp; omega
    rw [foldl_append_getD_lt f gs (x ++ [f x g]) i hi']
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.gates.length :=
  foldl_append_length _ C.gates x

theorem wires_getD_input (C : Circuit) (x : List Bool) {i : ℕ} (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false :=
  foldl_append_getD_lt _ C.gates x i hi

theorem wires_getD_oob (C : Circuit) (x : List Bool) {w : ℕ}
    (hw : x.length + C.gates.length ≤ w) :
    (C.wires x).getD w false = false := by
  have hlen : (C.wires x).length ≤ w := by rw [wires_length]; exact hw
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

theorem gateAt_eq_getElem (C : Circuit) {j : ℕ} (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem wires_getD_gate (C : Circuit) (x : List Bool) (hRB : ReadsBack x.length C)
    {j : ℕ} (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => (C.wires x).getD i false) := by
  set step : List Bool → Gate → List Bool :=
    fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hw : C.wires x =
      (C.gates.drop (j + 1)).foldl step
        (step ((C.gates.take j).foldl step x) C.gates[j]) := by
    unfold Circuit.wires
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  set wj := (C.gates.take j).foldl step x
  have hwj_len : wj.length = x.length + j := by
    have := foldl_append_length (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
      (C.gates.take j) x
    simpa [wj, step, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)] using this
  have hget : (C.wires x).getD (x.length + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun i => wj.getD i false) := by
    rw [hw]
    have hlt : x.length + j < (step wj C.gates[j]).length := by
      simp [step, hwj_len]
    rw [foldl_append_getD_lt (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
      (C.gates.drop (j + 1)) (step wj C.gates[j]) (x.length + j) hlt]
    simp [step, List.getD_eq_getElem?_getD, hwj_len]
  rw [hget, gateAt_eq_getElem C hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi_lt : i < x.length + j := by
    have := hRB j hj i
    rw [gateAt_eq_getElem C hj] at this
    exact this hi
  have hlt1 : i < (step wj C.gates[j]).length := by simp [step, hwj_len]; omega
  rw [hw, foldl_append_getD_lt (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
    (C.gates.drop (j + 1)) (step wj C.gates[j]) i hlt1]
  have hi_wj : i < wj.length := by omega
  simp [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hi_wj]

def ListLE (x y : List Bool) : Prop :=
  x.length = y.length ∧ ∀ i, x.getD i false = true → y.getD i false = true

private theorem gateOp_eval_mono {op : GateOp}
    (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    {a b : List Bool} (hle : ListLE a b) (ha : op.eval a = true) :
    op.eval b = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, id_eq] at ha ⊢
    intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hi' : i < a.length := by rw [hle.1]; exact hi
    have h1 : a.getD i false = true := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      exact ha a[i] (List.getElem_mem hi')
    have h2 := hle.2 i h1
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h2
  · simp only [GateOp.eval, List.any_eq_true, id_eq] at ha ⊢
    rcases ha with ⟨x, hx, rfl⟩
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨i, hi, hxi⟩
    have hi' : i < b.length := by rw [← hle.1]; exact hi
    have h1 : a.getD i false = true := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hxi]
    have h2 := hle.2 i h1
    refine ⟨b[i], List.getElem_mem hi', ?_⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using h2

private theorem foldl_wires_mono :
    ∀ (gs : List Gate) (x y : List Bool),
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) →
      ListLE x y →
      ListLE (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x)
             (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) y)
  | [], _, _, _, hle => hle
  | g :: gs, x, y, hM, hle => by
    simp only [List.foldl_cons]
    apply foldl_wires_mono gs
    · intro g' hg'; exact hM g' (List.mem_cons_of_mem g hg')
    · refine ⟨by simp [hle.1], ?_⟩
      intro i hi
      by_cases hlt : i < x.length
      · have hlt' : i < y.length := by rw [← hle.1]; exact hlt
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] at hi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt']
        have := hle.2 i
        simpa [List.getD_eq_getElem?_getD] using this hi
      · by_cases heq : i = x.length
        · subst heq
          have h1 : g.op.eval (g.inputs.map fun k => x.getD k false) = true := by
            simpa [List.getD_eq_getElem?_getD] using hi
          have hmap : ListLE (g.inputs.map fun k => x.getD k false)
                             (g.inputs.map fun k => y.getD k false) := by
            refine ⟨by simp, ?_⟩
            intro k hk
            by_cases hklt : k < g.inputs.length
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hklt, Option.map_some, Option.getD_some] at hk ⊢
              exact hle.2 g.inputs[k] hk
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)] at hk
              cases hk
          have h2 := gateOp_eval_mono (hM g (List.mem_cons_self ..)) hmap h1
          simpa [List.getD_eq_getElem?_getD, hle.1] using h2
        · have hge : (x ++ [g.op.eval (g.inputs.map fun k => x.getD k false)]).length ≤ i := by
            simp; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at hi
          cases hi

theorem eval_mono {C : Circuit} (hM : Monotone2 C) {x y : List Bool}
    (hle : ListLE x y) (hx : C.eval x = true) : C.eval y = true := by
  have hm := foldl_wires_mono C.gates x y (fun g hg => (hM g hg).1) hle
  exact hm.2 C.output hx

/-! ## Section 2: Reachability and Input Sensitivity -/

inductive Reach (n : ℕ) (C : Circuit) : ℕ → Prop where
  | out : Reach n C C.output
  | step {j i : ℕ} : j < C.gates.length → Reach n C (n + j) →
      i ∈ (gateAt C j).inputs → Reach n C i

theorem wires_eq_on_reach {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    {x y : List Bool} (hx : x.length = n) (hy : y.length = n)
    (hag : ∀ i < n, Reach n C i → x.getD i false = y.getD i false) :
    ∀ w, Reach n C w → (C.wires x).getD w false = (C.wires y).getD w false := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw
    by_cases hlt : w < n
    · rw [wires_getD_input C x (by omega), wires_getD_input C y (by omega)]
      exact hag w hlt hw
    · by_cases hlt2 : w < n + C.gates.length
      · obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
        have hj : j < C.gates.length := by omega
        have hRBx : ReadsBack x.length C := by simpa [hx] using hRB
        have hRBy : ReadsBack y.length C := by simpa [hy] using hRB
        have gx := wires_getD_gate C x hRBx hj
        have gy := wires_getD_gate C y hRBy hj
        rw [hx] at gx; rw [hy] at gy
        rw [gx, gy]
        congr 1
        apply List.map_congr_left
        intro i hi
        exact ih i (hRB j hj i hi) (Reach.step hj hw hi)
      · rw [wires_getD_oob C x (by omega), wires_getD_oob C y (by omega)]

theorem oneEach_length {n m : ℕ} (u : Fin n) (v : Fin m) :
    (oneEach u v).length = n + m := by
  simp [oneEach]

theorem input_must_be_reach {n m : ℕ} {A : Fin n → Fin m → Bool} {C : Circuit}
    (hM : Monotone2 C) (hRB : ReadsBack (n + m) C) (hRep : Represents A C)
    (z : ℕ) (u₁ u₂ : Fin n) (v₁ v₂ : Fin m)
    (h1 : A u₁ v₁ = true) (h0 : A u₂ v₂ = false)
    (hle : ∀ i < n + m, i ≠ z →
      (oneEach u₁ v₁).getD i false = true → (oneEach u₂ v₂).getD i false = true) :
    Reach (n + m) C z := by
  by_contra hnr
  let x' : List Bool := List.ofFn (fun i : Fin (n + m) =>
    if i.val = z then false else (oneEach u₁ v₁).getD i.val false)
  have hx'len : x'.length = n + m := by simp [x']
  have hag : ∀ i < n + m, Reach (n + m) C i →
      (oneEach u₁ v₁).getD i false = x'.getD i false := by
    intro i hi hri
    have hne : i ≠ z := fun h => hnr (h ▸ hri)
    simp [x', List.getD_eq_getElem?_getD, hi, hne]
  have hev : C.eval x' = true := by
    have h1' : C.eval (oneEach u₁ v₁) = true := by rw [hRep u₁ v₁]; exact h1
    have heq := wires_eq_on_reach hRB (oneEach_length u₁ v₁) hx'len hag C.output Reach.out
    exact heq.symm.trans h1'
  have hle' : ListLE x' (oneEach u₂ v₂) := by
    refine ⟨by rw [hx'len, oneEach_length], ?_⟩
    intro i hi
    by_cases hlt : i < n + m
    · rw [List.getD_eq_getElem?_getD] at hi
      simp only [x', List.getElem?_ofFn, hlt, dite_true, Option.getD_some] at hi
      by_cases heq : i = z
      · simp [heq] at hi
      · simp only [heq, ite_false] at hi
        exact hle i hlt heq hi
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hx'len]; omega)] at hi
      cases hi
  have h2 := eval_mono hM hle' hev
  rw [hRep u₂ v₂, h0] at h2
  cases h2

theorem output_lt_bound {n : ℕ} {C : Circuit} {x : List Bool}
    (hx : x.length = n) (hev : C.eval x = true) : C.output < n + C.gates.length := by
  by_contra hge
  have h0 : (C.wires x).getD C.output false = false := wires_getD_oob C x (by omega)
  unfold Circuit.eval at hev
  rw [h0] at hev
  cases hev

theorem reach_lt_bound {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    (hout : C.output < n + C.gates.length) :
    ∀ w, Reach n C w → w < n + C.gates.length := by
  intro w hw
  induction hw with
  | out => exact hout
  | step hj _ hi =>
    have := hRB _ hj _ hi
    omega

/-! ## Section 3: Part 1 — Zero-Restriction Reduction (12 gates on M6 -> 6 gates on M3) -/

def inZ (i : ℕ) : Bool :=
  i == 0 || i == 1 || i == 4 || i == 6 || i == 7 || i == 10

inductive IsZero (C : Circuit) : ℕ → Prop where
  | inp {i : ℕ} : inZ i = true → IsZero C i
  | and_gate {j i : ℕ} : j < C.gates.length → (gateAt C j).op = .and →
      i ∈ (gateAt C j).inputs → IsZero C i → IsZero C (12 + j)
  | or_gate {j : ℕ} : j < C.gates.length → (gateAt C j).op = .or →
      (∀ i ∈ (gateAt C j).inputs, IsZero C i) → IsZero C (12 + j)

theorem isZero_eval_false {C : Circuit} (hRB : ReadsBack 12 C) {x : List Bool}
    (hx : x.length = 12) (hxz : ∀ i < 12, inZ i = true → x.getD i false = false) :
    ∀ w, IsZero C w → (C.wires x).getD w false = false := by
  intro w hw
  induction hw with
  | inp hi =>
    rename_i i
    have hlt : i < 12 := by simp [inZ] at hi; omega
    rw [wires_getD_input C x (by omega)]
    exact hxz i hlt hi
  | and_gate hj hop hi _ ih =>
    have hRBx : ReadsBack x.length C := by simpa [hx] using hRB
    have hg := wires_getD_gate C x hRBx hj
    rw [hx] at hg
    rw [hg, hop]
    simp only [GateOp.eval, List.all_eq_false, id_eq]
    exact ⟨false, List.mem_map.mpr ⟨_, hi, ih⟩, by decide⟩
  | or_gate hj hop _ ih =>
    have hRBx : ReadsBack x.length C := by simpa [hx] using hRB
    have hg := wires_getD_gate C x hRBx hj
    rw [hx] at hg
    rw [hg, hop]
    simp only [GateOp.eval, List.any_eq_false, id_eq]
    intro b hb
    rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
    rw [ih i hi]
    decide

theorem oneEach_rowMap_colMap_zero (u v : Fin 3) (i : ℕ) (hi : i < 12) (hz : inZ i = true) :
    (oneEach (rowMap u) (colMap v)).getD i false = false := by
  fin_cases u <;> fin_cases v <;> interval_cases i <;> simp_all [inZ, rowMap, colMap, oneEach]

def mapIn6 : ℕ → ℕ
  | 2 => 0
  | 3 => 1
  | 5 => 2
  | 8 => 3
  | 9 => 4
  | 11 => 5
  | _ => 0

theorem mapIn6_lt {i : ℕ} (hi : i < 12) (hnz : inZ i = false) : mapIn6 i < 6 := by
  interval_cases i <;> simp_all [inZ, mapIn6]

theorem mapIn6_eval (u v : Fin 3) {i : ℕ} (hi : i < 12) (hnz : inZ i = false) :
    (oneEach u v).getD (mapIn6 i) false = (oneEach (rowMap u) (colMap v)).getD i false := by
  fin_cases u <;> fin_cases v <;> interval_cases i <;> simp_all [inZ, mapIn6, rowMap, colMap, oneEach]

private theorem list_filter_card_le_one {l : List ℕ} (hlen : l.length ≤ 2)
    (P : ℕ → Bool) (hex : ∃ x ∈ l, P x = false) :
    (l.filter P).toFinset.card ≤ 1 := by
  calc (l.filter P).toFinset.card
      ≤ (l.filter P).length := List.toFinset_card_le _
    _ ≤ 1 := by
        rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
        · simp at hex
        · rcases hex with ⟨x, hx, hp⟩
          simp at hx; subst hx; simp [hp]
        · rcases hex with ⟨x, hx, hp⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · cases hb : P b <;> simp [hp, hb]
          · cases ha : P a <;> simp [hp, ha]
        · simp at hlen

private theorem list_count_sum_le_length (l : List ℕ) (S : Finset ℕ) :
    ∑ w ∈ S, l.count w ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.count_cons, List.length_cons]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ w ∈ S, (if a == w then 1 else 0) ≤ 1 := by
      by_cases ha : a ∈ S
      · rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [beq_iff_eq, Ne.symm hba]
        · intro h; exact absurd ha h
      · rw [Finset.sum_eq_zero]
        · omega
        · intro b hb; have hne : a ≠ b := fun h => ha (h ▸ hb); simp [beq_iff_eq, hne]
    omega

private theorem idxOf_eq_filter_lt : ∀ (l : List ℕ) (j : ℕ),
    l.Pairwise (· < ·) → j ∈ l → l.idxOf j = (l.filter (fun k => decide (k < j))).length
  | [], _, _, hj => by cases hj
  | a :: t, j, hpw, hj => by
    rw [List.pairwise_cons] at hpw
    simp only [List.mem_cons] at hj
    rcases hj with rfl | hjt
    · have hfilt : (t.filter (fun k => decide (k < j))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro k hk
        have := hpw.1 k hk
        simp; omega
      simp [List.idxOf_cons_self, hfilt]
    · have halt : a < j := hpw.1 j hjt
      have hne : (a == j) = false := by simp [Nat.ne_of_lt halt]
      simp [List.idxOf_cons, hne, halt, idxOf_eq_filter_lt t j hpw.2 hjt]

private def redirAux (R B : Finset ℕ) (Rlist : List ℕ) (pickB : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, w =>
    if w < 12 then mapIn6 w
    else
      let j := w - 12
      if decide (j ∈ R) then 6 + Rlist.idxOf j
      else if decide (j ∈ B) then redirAux R B Rlist pickB fuel (pickB j)
      else 0

theorem reduce_M6_to_M3 {C : Circuit} (hM : Monotone2 C) (hRB : ReadsBack 12 C)
    (hSz : C.size ≤ 12) (hRep : Represents M6 C) :
    ∃ C' : Circuit, Monotone2 C' ∧ ReadsBack 6 C' ∧ C'.size ≤ 6 ∧ Represents M3 C' := by
  classical
  have hout_lt : C.output < 12 + C.gates.length :=
    output_lt_bound (oneEach_length (2 : Fin 6) (2 : Fin 6)) (by rw [hRep 2 2]; rfl)
  have hnotz_out : ¬ IsZero C C.output := by
    intro hz
    have h0 := isZero_eval_false hRB (oneEach_length (rowMap 0) (colMap 0))
      (oneEach_rowMap_colMap_zero 0 0) C.output hz
    have h1 : C.eval (oneEach (rowMap 0) (colMap 0)) = true := by
      rw [hRep, M6_sub]; rfl
    exact Bool.false_ne_true (h0.symm.trans h1)
  have hreach_Z : ∀ z ∈ ({0, 1, 4, 6, 7, 10} : Finset ℕ), Reach 12 C z := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact input_must_be_reach hM hRB hRep 0 0 5 2 2 rfl rfl (by decide)
    · exact input_must_be_reach hM hRB hRep 1 1 5 2 2 rfl rfl (by decide)
    · exact input_must_be_reach hM hRB hRep 4 4 0 0 0 rfl rfl (by decide)
    · exact input_must_be_reach hM hRB hRep 6 4 4 0 2 rfl rfl (by decide)
    · exact input_must_be_reach hM hRB hRep 7 2 2 1 5 rfl rfl (by decide)
    · exact input_must_be_reach hM hRB hRep 10 2 2 4 5 rfl rfl (by decide)
  let M0 : Finset ℕ := (Finset.range C.gates.length).filter
    (fun j => Reach 12 C (12 + j) ∧ IsZero C (12 + j))
  let B : Finset ℕ := (Finset.range C.gates.length).filter
    (fun j => Reach 12 C (12 + j) ∧ ¬ IsZero C (12 + j) ∧ ∃ i ∈ (gateAt C j).inputs, IsZero C i)
  let R : Finset ℕ := (Finset.range C.gates.length).filter
    (fun j => Reach 12 C (12 + j) ∧ ¬ IsZero C (12 + j) ∧ ∀ i ∈ (gateAt C j).inputs, ¬ IsZero C i)
  have hdisj_M0B : Disjoint M0 B := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [M0, B, Finset.mem_filter] at h1 h2; exact h2.2.2.1 h1.2.2
  have hdisj_M0R : Disjoint M0 R := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [M0, R, Finset.mem_filter] at h1 h2; exact h2.2.2.1 h1.2.2
  have hdisj_BR : Disjoint B R := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [B, R, Finset.mem_filter] at h1 h2
    rcases h1.2.2.2 with ⟨i, hi, hzi⟩
    exact h2.2.2.2 i hi hzi
  let Zset : Finset ℕ := {0, 1, 4, 6, 7, 10}
  have hZcard : Zset.card = 6 := by decide
  let W0 : Finset ℕ := Zset ∪ M0.image (fun j => 12 + j)
  have hW0_card : W0.card = 6 + M0.card := by
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun a b h => by omega), hZcard]
    · rw [Finset.disjoint_left]; intro w hw1 hw2
      simp only [Finset.mem_image] at hw2
      rcases hw2 with ⟨j, _, rfl⟩
      simp [Zset] at hw1; omega
  have hW0_sub : W0 ⊆ (M0 ∪ B).biUnion
      (fun j => ((gateAt C j).inputs.filter (fun i => decide (IsZero C i))).toFinset) := by
    intro w hw
    have ⟨hrw, hzw⟩ : Reach 12 C w ∧ IsZero C w := by
      simp only [W0, Finset.mem_union, Finset.mem_image] at hw
      rcases hw with hw | ⟨j, hj, rfl⟩
      · refine ⟨hreach_Z w hw, IsZero.inp ?_⟩
        simp [Zset] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · simp [M0] at hj; exact hj.2
    cases hrw with
    | out => exact absurd hzw hnotz_out
    | step hj hrj hi =>
      rename_i j
      rw [Finset.mem_biUnion]
      refine ⟨j, ?_, ?_⟩
      · rw [Finset.mem_union]
        by_cases hzj : IsZero C (12 + j)
        · left; simp [M0, hj, hrj, hzj]
        · right; simp [B, hj, hrj, hzj]; exact ⟨w, hi, hzw⟩
      · simp [List.mem_toFinset, hi, hzw]
  have hcard_le : W0.card ≤ 2 * M0.card + B.card := by
    calc W0.card
        ≤ ((M0 ∪ B).biUnion (fun j =>
            ((gateAt C j).inputs.filter (fun i => decide (IsZero C i))).toFinset)).card :=
          Finset.card_le_card hW0_sub
      _ ≤ ∑ j ∈ M0 ∪ B,
            ((gateAt C j).inputs.filter (fun i => decide (IsZero C i))).toFinset.card :=
          Finset.card_biUnion_le
      _ = (∑ j ∈ M0, ((gateAt C j).inputs.filter (fun i => decide (IsZero C i))).toFinset.card) +
          (∑ j ∈ B, ((gateAt C j).inputs.filter (fun i => decide (IsZero C i))).toFinset.card) :=
          Finset.sum_union hdisj_M0B
      _ ≤ (∑ _j ∈ M0, 2) + (∑ _j ∈ B, 1) := by
          apply Nat.add_le_add
          · apply Finset.sum_le_sum; intro j hj
            simp only [M0, Finset.mem_filter, Finset.mem_range] at hj
            have hgj := hM (gateAt C j) (by rw [gateAt_eq_getElem C hj.1]; exact List.getElem_mem hj.1)
            calc ((gateAt C j).inputs.filter _).toFinset.card
                ≤ ((gateAt C j).inputs.filter _).length := List.toFinset_card_le _
              _ ≤ (gateAt C j).inputs.length := List.length_filter_le _ _
              _ ≤ 2 := hgj.2
          · apply Finset.sum_le_sum; intro j hj
            simp only [B, Finset.mem_filter, Finset.mem_range] at hj
            have hgj := hM (gateAt C j) (by rw [gateAt_eq_getElem C hj.1]; exact List.getElem_mem hj.1)
            have hop : (gateAt C j).op = .or := by
              rcases hgj.1 with h | h
              · rcases hj.2.2.2 with ⟨i, hi, hzi⟩
                exact absurd (IsZero.and_gate hj.1 h hi hzi) hj.2.2.1
              · exact h
            have hex : ∃ i ∈ (gateAt C j).inputs, decide (IsZero C i) = false := by
              by_contra hall
              have hzall : ∀ i ∈ (gateAt C j).inputs, IsZero C i := by
                intro i hi; by_contra hnz; exact hall ⟨i, hi, by simp [hnz]⟩
              exact hj.2.2.1 (IsZero.or_gate hj.1 hop hzall)
            exact list_filter_card_le_one hgj.2 _ hex
      _ = 2 * M0.card + B.card := by simp [Nat.mul_comm]
  have hR_le : R.card ≤ 6 := by
    have hsub : M0 ∪ B ∪ R ⊆ Finset.range C.gates.length := by
      intro j hj
      simp only [Finset.mem_union] at hj
      rcases hj with (hj | hj) | hj <;>
        simp [M0, B, R] at hj <;> exact Finset.mem_range.mpr hj.1
    have hcard_u : (M0 ∪ B ∪ R).card = M0.card + B.card + R.card := by
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hdisj_M0B]
      rw [Finset.disjoint_union_left]; exact ⟨hdisj_M0R, hdisj_BR⟩
    have hle_sz : M0.card + B.card + R.card ≤ C.gates.length := by
      calc M0.card + B.card + R.card = (M0 ∪ B ∪ R).card := hcard_u.symm
        _ ≤ (Finset.range C.gates.length).card := Finset.card_le_card hsub
        _ = C.gates.length := Finset.card_range _
    have : C.gates.length ≤ 12 := hSz
    omega
  let Rlist : List ℕ := (List.range C.gates.length).filter (fun j => decide (j ∈ R))
  have hRlist_mem : ∀ j, j ∈ Rlist ↔ j ∈ R := by
    intro j
    simp only [Rlist, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · exact And.right
    · intro hj; refine ⟨?_, hj⟩; simp [R] at hj; exact hj.1
  have hRlist_nodup : Rlist.Nodup := List.Nodup.filter _ List.nodup_range
  have hRlist_len : Rlist.length = R.card := by
    have heq : Rlist.toFinset = R := by ext j; simp [hRlist_mem]
    rw [← heq, List.toFinset_card_of_nodup hRlist_nodup]
  have hRlist_sorted : Rlist.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hB_pick : ∀ j, j ∈ B → ∃ i ∈ (gateAt C j).inputs, ¬ IsZero C i := by
    intro j hj
    simp only [B, Finset.mem_filter, Finset.mem_range] at hj
    have hgj := hM (gateAt C j) (by rw [gateAt_eq_getElem C hj.1]; exact List.getElem_mem hj.1)
    have hop : (gateAt C j).op = .or := by
      rcases hgj.1 with h | h
      · rcases hj.2.2.2 with ⟨i, hi, hzi⟩
        exact absurd (IsZero.and_gate hj.1 h hi hzi) hj.2.2.1
      · exact h
    by_contra hall
    have hzall : ∀ i ∈ (gateAt C j).inputs, IsZero C i := by
      intro i hi; by_contra hnz; exact hall ⟨i, hi, hnz⟩
    exact hj.2.2.1 (IsZero.or_gate hj.1 hop hzall)
  let pickB (j : ℕ) : ℕ := if h : j ∈ B then Classical.choose (hB_pick j h) else 0
  have hpickB_spec : ∀ j (hj : j ∈ B), pickB j ∈ (gateAt C j).inputs ∧ ¬ IsZero C (pickB j) := by
    intro j hj; simp only [pickB, hj, dite_true]; exact Classical.choose_spec (hB_pick j hj)
  have hpickB_lt : ∀ j, j ∈ B → pickB j < 12 + j := by
    intro j hj
    have hj_lt : j < C.gates.length := by simp [B] at hj; exact hj.1
    exact hRB j hj_lt _ (hpickB_spec j hj).1
  have hredirAux_indep : ∀ w f₁ f₂, w < f₁ → w < f₂ →
      redirAux R B Rlist pickB f₁ w = redirAux R B Rlist pickB f₂ w := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro f₁ f₂ hf₁ hf₂
      obtain ⟨g₁, rfl⟩ : ∃ g₁, f₁ = g₁ + 1 := ⟨f₁ - 1, by omega⟩
      obtain ⟨g₂, rfl⟩ : ∃ g₂, f₂ = g₂ + 1 := ⟨f₂ - 1, by omega⟩
      by_cases h12 : w < 12
      · simp [redirAux, h12]
      · simp only [redirAux, h12, ite_false]
        by_cases hjR : w - 12 ∈ R
        · simp [hjR]
        · simp only [hjR, decide_false, Bool.false_eq_true, ite_false]
          by_cases hjB : w - 12 ∈ B
          · simp only [hjB, decide_true, ite_true]
            have hlt : pickB (w - 12) < w := by
              have := hpickB_lt (w - 12) hjB; omega
            exact ih (pickB (w - 12)) hlt g₁ g₂ (by omega) (by omega)
          · simp [hjB]
  let redir (w : ℕ) : ℕ := redirAux R B Rlist pickB (w + 1) w
  have hredir_lt12 : ∀ w < 12, redir w = mapIn6 w := by
    intro w hw; simp [redir, redirAux, hw]
  have hredir_R : ∀ j ∈ R, redir (12 + j) = 6 + Rlist.idxOf j := by
    intro j hjR
    have h1 : ¬ (12 + j < 12) := by omega
    simp [redir, redirAux, h1, hjR]
  have hredir_B : ∀ j, j ∈ B → redir (12 + j) = redir (pickB j) := by
    intro j hjB
    have hnotR : j ∉ R := fun hR => Finset.disjoint_left.mp hdisj_BR hjB hR
    have h1 : ¬ (12 + j < 12) := by omega
    have hlt : pickB j < 12 + j := hpickB_lt j hjB
    calc redir (12 + j)
        = redirAux R B Rlist pickB (12 + j) (pickB j) := by
          simp [redir, redirAux, h1, hnotR, hjB]
      _ = redirAux R B Rlist pickB (pickB j + 1) (pickB j) :=
          hredirAux_indep (pickB j) (12 + j) (pickB j + 1) hlt (by omega)
      _ = redir (pickB j) := rfl
  have hredir_bound : ∀ w, Reach 12 C w → ¬ IsZero C w →
      ∀ k, w < 12 + k → redir w < 6 + (Rlist.filter (fun r => decide (r < k))).length := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro hrw hnz k hwk
      by_cases h12 : w < 12
      · rw [hredir_lt12 w h12]
        have hnz' : inZ w = false := by
          cases h : inZ w
          · rfl
          · exact absurd (IsZero.inp h) hnz
        have := mapIn6_lt h12 hnz'
        omega
      · obtain ⟨j, rfl⟩ : ∃ j, w = 12 + j := ⟨w - 12, by omega⟩
        have hj_lt : j < C.gates.length := by
          have := reach_lt_bound hRB hout_lt (12 + j) hrw; omega
        by_cases hjR : j ∈ R
        · rw [hredir_R j hjR]
          have hjm : j ∈ Rlist := (hRlist_mem j).mpr hjR
          rw [idxOf_eq_filter_lt Rlist j hRlist_sorted hjm]
          have hjk : j < k := by omega
          have hsub : (Rlist.filter (fun r => decide (r < j))).toFinset ⊂
              (Rlist.filter (fun r => decide (r < k))).toFinset := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨j, ?_, ?_⟩
              · simp [List.mem_toFinset, hjm, hjk]
              · simp [List.mem_toFinset]
            · intro x hx
              simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx ⊢
              exact ⟨hx.1, by omega⟩
          have hnd1 : (Rlist.filter (fun r => decide (r < j))).Nodup :=
            List.Nodup.filter _ hRlist_nodup
          have hnd2 : (Rlist.filter (fun r => decide (r < k))).Nodup :=
            List.Nodup.filter _ hRlist_nodup
          have hlt_add : (Rlist.filter (fun r => decide (r < j))).length <
              (Rlist.filter (fun r => decide (r < k))).length := by
            rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
            exact Finset.card_lt_card hsub
          omega
        · have hjB : j ∈ B := by
            by_contra hnotB
            apply hjR
            simp only [R, Finset.mem_filter, Finset.mem_range]
            refine ⟨hj_lt, hrw, hnz, ?_⟩
            intro i hi hzi
            apply hnotB
            simp only [B, Finset.mem_filter, Finset.mem_range]
            exact ⟨hj_lt, hrw, hnz, ⟨i, hi, hzi⟩⟩
          rw [hredir_B j hjB]
          have hspec := hpickB_spec j hjB
          have hilt : pickB j < 12 + j := hpickB_lt j hjB
          exact ih (pickB j) hilt (Reach.step hj_lt hrw hspec.1) hspec.2 k (by omega)
  let C' : Circuit := {
    gates := Rlist.map (fun j => ⟨(gateAt C j).op, (gateAt C j).inputs.map redir⟩)
    output := redir C.output
  }
  have hC'_size : C'.size ≤ 6 := by
    simp [C', Circuit.size, hRlist_len]; exact hR_le
  have hC'_mono : Monotone2 C' := by
    intro g hg
    simp only [C', List.mem_map] at hg
    rcases hg with ⟨j, hj, rfl⟩
    have hjR : j ∈ R := (hRlist_mem j).mp hj
    have hj_lt : j < C.gates.length := by simp [R] at hjR; exact hjR.1
    have hgj := hM (gateAt C j) (by rw [gateAt_eq_getElem C hj_lt]; exact List.getElem_mem hj_lt)
    exact ⟨hgj.1, by simpa using hgj.2⟩
  have hC'_RB : ReadsBack 6 C' := by
    intro idx hidx i hi
    simp only [C', List.length_map] at hidx
    rw [gateAt_eq_getElem C' (by simp [C', hidx])] at hi
    simp only [C', List.getElem_map, List.mem_map] at hi
    rcases hi with ⟨i0, hi0, rfl⟩
    set j := Rlist[idx]
    have hjm : j ∈ Rlist := List.getElem_mem hidx
    have hjR : j ∈ R := (hRlist_mem j).mp hjm
    have hjR_spec : j < C.gates.length ∧ Reach 12 C (12 + j) ∧ ¬ IsZero C (12 + j) ∧
        ∀ x ∈ (gateAt C j).inputs, ¬ IsZero C x := by
      simpa [R] using hjR
    have hri0 : Reach 12 C i0 := Reach.step hjR_spec.1 hjR_spec.2.1 hi0
    have hnzi0 : ¬ IsZero C i0 := hjR_spec.2.2.2 i0 hi0
    have hilt : i0 < 12 + j := hRB j hjR_spec.1 i0 hi0
    have hbd := hredir_bound i0 hri0 hnzi0 j hilt
    have hidx_eq : Rlist.idxOf j = idx := List.Nodup.idxOf_getElem hRlist_nodup idx hidx
    rw [← idxOf_eq_filter_lt Rlist j hRlist_sorted hjm, hidx_eq] at hbd
    exact hbd
  have hC'_eval : ∀ (u v : Fin 3) (w : ℕ), Reach 12 C w → ¬ IsZero C w →
      (C'.wires (oneEach u v)).getD (redir w) false =
      (C.wires (oneEach (rowMap u) (colMap v))).getD w false := by
    intro u v w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro hrw hnz
      by_cases h12 : w < 12
      · rw [hredir_lt12 w h12]
        have hnz' : inZ w = false := by
          cases h : inZ w
          · rfl
          · exact absurd (IsZero.inp h) hnz
        rw [wires_getD_input C' _ (by rw [oneEach_length]; exact mapIn6_lt h12 hnz')]
        rw [wires_getD_input C _ (by rw [oneEach_length]; omega)]
        exact mapIn6_eval u v h12 hnz'
      · obtain ⟨j, rfl⟩ : ∃ j, w = 12 + j := ⟨w - 12, by omega⟩
        have hj_lt : j < C.gates.length := by
          have := reach_lt_bound hRB hout_lt (12 + j) hrw; omega
        have hRB12 : ReadsBack (oneEach (rowMap u) (colMap v)).length C := by
          rw [oneEach_length]; exact hRB
        have hRB6 : ReadsBack (oneEach u v).length C' := by
          rw [oneEach_length]; exact hC'_RB
        by_cases hjR : j ∈ R
        · rw [hredir_R j hjR]
          have hjm : j ∈ Rlist := (hRlist_mem j).mpr hjR
          set idx := Rlist.idxOf j
          have hidx_lt : idx < C'.gates.length := by
            simp [C', idx, List.idxOf_lt_length_iff.mpr hjm]
          have hg' := wires_getD_gate C' (oneEach u v) hRB6 hidx_lt
          rw [oneEach_length] at hg'
          have hg := wires_getD_gate C (oneEach (rowMap u) (colMap v)) hRB12 hj_lt
          rw [oneEach_length] at hg
          rw [hg', hg]
          have hget' : gateAt C' idx = ⟨(gateAt C j).op, (gateAt C j).inputs.map redir⟩ := by
            rw [gateAt_eq_getElem C' hidx_lt]
            simp only [C', List.getElem_map, idx, List.getElem_idxOf]
          rw [hget', List.map_map]
          congr 1
          apply List.map_congr_left
          intro i0 hi0
          have hjR_spec : ∀ x ∈ (gateAt C j).inputs, ¬ IsZero C x := by
            simp [R] at hjR; exact hjR.2.2.2
          exact ih i0 (hRB j hj_lt i0 hi0) (Reach.step hj_lt hrw hi0) (hjR_spec i0 hi0)
        · have hjB : j ∈ B := by
            by_contra hnotB
            apply hjR
            simp only [R, Finset.mem_filter, Finset.mem_range]
            refine ⟨hj_lt, hrw, hnz, ?_⟩
            intro i hi hzi
            apply hnotB
            simp only [B, Finset.mem_filter, Finset.mem_range]
            exact ⟨hj_lt, hrw, hnz, ⟨i, hi, hzi⟩⟩
          rw [hredir_B j hjB]
          set i0 := pickB j
          have hspec := hpickB_spec j hjB
          have hih := ih i0 (hRB j hj_lt i0 hspec.1) (Reach.step hj_lt hrw hspec.1) hspec.2
          rw [hih]
          have hg := wires_getD_gate C (oneEach (rowMap u) (colMap v)) hRB12 hj_lt
          rw [oneEach_length] at hg
          rw [hg]
          have hgj := hM (gateAt C j) (by rw [gateAt_eq_getElem C hj_lt]; exact List.getElem_mem hj_lt)
          have hop : (gateAt C j).op = .or := by
            rcases hgj.1 with h | h
            · simp only [B, Finset.mem_filter] at hjB
              rcases hjB.2.2.2 with ⟨i1, hi1, hzi1⟩
              exact absurd (IsZero.and_gate hj_lt h hi1 hzi1) hnz
            · exact h
          rw [hop]
          have hB_other : ∀ i1 ∈ (gateAt C j).inputs, i1 = i0 ∨ IsZero C i1 := by
            simp only [B, Finset.mem_filter] at hjB
            rcases hjB.2.2.2 with ⟨iz, hiz, hziz⟩
            have hlen := hgj.2
            have hi0m : i0 ∈ (gateAt C j).inputs := hspec.1
            have hi0nz : ¬ IsZero C i0 := hspec.2
            rcases hlist : (gateAt C j).inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
            · rw [hlist] at hi0m; cases hi0m
            · intro i1 hi1
              rw [hlist] at hi0m
              simp only [List.mem_singleton] at hi1 hi0m
              left; exact hi1.trans hi0m.symm
            · intro i1 hi1
              rw [hlist] at hi0m hiz
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi1 hi0m hiz
              rcases hi0m with rfl | rfl <;> rcases hiz with rfl | rfl
              · exact absurd hziz hi0nz
              · rcases hi1 with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr hziz
              · rcases hi1 with rfl | rfl
                · exact Or.inr hziz
                · exact Or.inl rfl
              · exact absurd hziz hi0nz
            · rw [hlist] at hlen; simp at hlen
          symm
          apply Bool.eq_iff_iff.mpr
          simp only [GateOp.eval, List.any_eq_true, id_eq, List.mem_map]
          constructor
          · rintro ⟨_, ⟨i1, hi1, rfl⟩, hval⟩
            rcases hB_other i1 hi1 with rfl | hzi1
            · exact hval
            · have hf := isZero_eval_false hRB (oneEach_length (rowMap u) (colMap v))
                (oneEach_rowMap_colMap_zero u v) i1 hzi1
              rw [hf] at hval; cases hval
          · intro hval
            exact ⟨true, ⟨i0, hspec.1, hval⟩, rfl⟩
  refine ⟨C', hC'_mono, hC'_RB, hC'_size, ?_⟩
  intro u v
  unfold Circuit.eval
  dsimp only [C']
  rw [hC'_eval u v C.output Reach.out hnotz_out]
  exact (hRep (rowMap u) (colMap v)).trans (M6_sub u v)

/-! ## Section 4: Part 2 — Formula / 1-Shared-Gate Decomposition on M3 -/

def baseSet (x : ℕ) : Prop :=
  x = 0 ∨ x = 7 ∨ x = 56 ∨ x = 73 ∨ x = 146 ∨ x = 292 ∨ x = 448 ∨ x = 511

inductive InF : ℕ → ℕ → Prop where
  | base {k x : ℕ} : baseSet x → InF k x
  | and {k i j x y : ℕ} : i + j + 1 ≤ k → InF i x → InF j y → InF k (x &&& y)
  | or {k i j x y : ℕ} : i + j + 1 ≤ k → InF i x → InF j y → InF k (x ||| y)

inductive InB : ℕ → ℕ → Prop where
  | target {k : ℕ} : InB k 171
  | and {k i j x y z : ℕ} : i + j + 1 ≤ k → InF i y → InB j z → x &&& y = z → InB k x
  | or {k i j x y z : ℕ} : i + j + 1 ≤ k → InF i y → InB j z → x ||| y = z → InB k x

inductive InR1 (v : ℕ) : ℕ → ℕ → Prop where
  | var {k : ℕ} : InR1 v k v
  | and {k i j x y : ℕ} : i + j + 1 ≤ k → InR1 v i x → InF j y → InR1 v k (x &&& y)
  | or {k i j x y : ℕ} : i + j + 1 ≤ k → InR1 v i x → InF j y → InR1 v k (x ||| y)

inductive InR2 (v : ℕ) : ℕ → ℕ → Prop where
  | join_and {k a b x y : ℕ} : a + b + 1 ≤ k → InR1 v a x → InR1 v b y → InR2 v k (x &&& y)
  | join_or {k a b x y : ℕ} : a + b + 1 ≤ k → InR1 v a x → InR1 v b y → InR2 v k (x ||| y)
  | lift_and {k i j x y : ℕ} : i + j + 1 ≤ k → InR2 v i x → InF j y → InR2 v k (x &&& y)
  | lift_or {k i j x y : ℕ} : i + j + 1 ≤ k → InR2 v i x → InF j y → InR2 v k (x ||| y)

theorem InF_mono {k₁ k₂ x : ℕ} (hle : k₁ ≤ k₂) (h : InF k₁ x) : InF k₂ x := by
  cases h with
  | base hb => exact InF.base hb
  | and hij hx hy => exact InF.and (by omega) hx hy
  | or hij hx hy => exact InF.or (by omega) hx hy

theorem InB_mono {k₁ k₂ x : ℕ} (hle : k₁ ≤ k₂) (h : InB k₁ x) : InB k₂ x := by
  cases h with
  | target => exact InB.target
  | and hij hy hz heq => exact InB.and (by omega) hy hz heq
  | or hij hy hz heq => exact InB.or (by omega) hy hz heq

theorem InR1_mono {v k₁ k₂ x : ℕ} (hle : k₁ ≤ k₂) (h : InR1 v k₁ x) : InR1 v k₂ x := by
  cases h with
  | var => exact InR1.var
  | and hij hx hy => exact InR1.and (by omega) hx hy
  | or hij hx hy => exact InR1.or (by omega) hx hy

theorem land_lt_512 {x y : ℕ} (hx : x < 512) : x &&& y < 512 :=
  Nat.lt_of_le_of_lt Nat.and_le_left hx

theorem lor_lt_512 {x y : ℕ} (hx : x < 512) (hy : y < 512) : x ||| y < 512 :=
  Nat.or_lt_two_pow (n := 9) hx hy

theorem InF_lt {k x : ℕ} (h : InF k x) : x < 512 := by
  induction h with
  | base hb => rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  | and _ _ _ ihx _ => exact land_lt_512 ihx
  | or _ _ _ ihx ihy => exact lor_lt_512 ihx ihy

theorem InR1_lt {v k x : ℕ} (hv : v < 512) (h : InR1 v k x) : x < 512 := by
  induction h with
  | var => exact hv
  | and _ _ _ ihx => exact land_lt_512 ihx
  | or _ _ hy ihx => exact lor_lt_512 ihx (InF_lt hy)

theorem InR2_split {v m z : ℕ} (h : InR2 v m z) :
    ∀ c, InB c z →
    ∃ a b c' x y h0, a + b + c' + 1 ≤ m + c ∧
      InR1 v a x ∧ InR1 v b y ∧ (h0 = x &&& y ∨ h0 = x ||| y) ∧ InB c' h0 := by
  induction h with
  | join_and hab hx hy =>
    intro c hbc
    exact ⟨_, _, c, _, _, _, by omega, hx, hy, Or.inl rfl, hbc⟩
  | join_or hab hx hy =>
    intro c hbc
    exact ⟨_, _, c, _, _, _, by omega, hx, hy, Or.inr rfl, hbc⟩
  | lift_and hij hx0 hy ih =>
    rename_i k i j x y
    intro c hbc
    rcases ih (c + j + 1) (InB.and (by omega) hy hbc rfl) with ⟨a, b, c', x', y', h0, hbd, hx, hy', hop, hbc'⟩
    exact ⟨a, b, c', x', y', h0, by omega, hx, hy', hop, hbc'⟩
  | lift_or hij hx0 hy ih =>
    rename_i k i j x y
    intro c hbc
    rcases ih (c + j + 1) (InB.or (by omega) hy hbc rfl) with ⟨a, b, c', x', y', h0, hbd, hx, hy', hop, hbc'⟩
    exact ⟨a, b, c', x', y', h0, by omega, hx, hy', hop, hbc'⟩

private def pack9 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : ℕ :=
  (if b0 then 1 else 0) + 2 * ((if b1 then 1 else 0) + 2 * ((if b2 then 1 else 0) +
  2 * ((if b3 then 1 else 0) + 2 * ((if b4 then 1 else 0) + 2 * ((if b5 then 1 else 0) +
  2 * ((if b6 then 1 else 0) + 2 * ((if b7 then 1 else 0) + 2 * (if b8 then 1 else 0))))))))

private theorem bit_add_land (b c : Bool) (x y : ℕ) :
    ((if b then 1 else 0) + 2 * x) &&& ((if c then 1 else 0) + 2 * y) =
      (if b && c then 1 else 0) + 2 * (x &&& y) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_land]
  cases i with
  | zero => cases b <;> cases c <;> simp [Nat.testBit_zero]
  | succ k =>
    cases b <;> cases c <;>
      simp [Nat.testBit_succ, Nat.add_mul_div_left]

private theorem bit_add_lor (b c : Bool) (x y : ℕ) :
    ((if b then 1 else 0) + 2 * x) ||| ((if c then 1 else 0) + 2 * y) =
      (if b || c then 1 else 0) + 2 * (x ||| y) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_lor]
  cases i with
  | zero => cases b <;> cases c <;> simp [Nat.testBit_zero]
  | succ k =>
    cases b <;> cases c <;>
      simp [Nat.testBit_succ, Nat.add_mul_div_left]

private theorem pack9_land (b0 b1 b2 b3 b4 b5 b6 b7 b8 c0 c1 c2 c3 c4 c5 c6 c7 c8 : Bool) :
    pack9 b0 b1 b2 b3 b4 b5 b6 b7 b8 &&& pack9 c0 c1 c2 c3 c4 c5 c6 c7 c8 =
    pack9 (b0 && c0) (b1 && c1) (b2 && c2) (b3 && c3) (b4 && c4)
          (b5 && c5) (b6 && c6) (b7 && c7) (b8 && c8) := by
  simp only [pack9, bit_add_land]
  cases b8 <;> cases c8 <;> rfl

private theorem pack9_lor (b0 b1 b2 b3 b4 b5 b6 b7 b8 c0 c1 c2 c3 c4 c5 c6 c7 c8 : Bool) :
    pack9 b0 b1 b2 b3 b4 b5 b6 b7 b8 ||| pack9 c0 c1 c2 c3 c4 c5 c6 c7 c8 =
    pack9 (b0 || c0) (b1 || c1) (b2 || c2) (b3 || c3) (b4 || c4)
          (b5 || c5) (b6 || c6) (b7 || c7) (b8 || c8) := by
  simp only [pack9, bit_add_lor]
  cases b8 <;> cases c8 <;> rfl

def truthVec (C : Circuit) (w : ℕ) : ℕ :=
  pack9
    ((C.wires (oneEach (0 : Fin 3) (0 : Fin 3))).getD w false)
    ((C.wires (oneEach (0 : Fin 3) (1 : Fin 3))).getD w false)
    ((C.wires (oneEach (0 : Fin 3) (2 : Fin 3))).getD w false)
    ((C.wires (oneEach (1 : Fin 3) (0 : Fin 3))).getD w false)
    ((C.wires (oneEach (1 : Fin 3) (1 : Fin 3))).getD w false)
    ((C.wires (oneEach (1 : Fin 3) (2 : Fin 3))).getD w false)
    ((C.wires (oneEach (2 : Fin 3) (0 : Fin 3))).getD w false)
    ((C.wires (oneEach (2 : Fin 3) (1 : Fin 3))).getD w false)
    ((C.wires (oneEach (2 : Fin 3) (2 : Fin 3))).getD w false)

theorem truthVec_input (C : Circuit) {i : ℕ} (hi : i < 6) : baseSet (truthVec C i) := by
  have h1 : ∀ u v : Fin 3, (C.wires (oneEach u v)).getD i false = (oneEach u v).getD i false :=
    fun u v => wires_getD_input C (oneEach u v) (by rw [oneEach_length]; omega)
  simp only [truthVec, h1, baseSet]
  interval_cases i <;> decide

theorem truthVec_output {C : Circuit} (hRep : Represents M3 C) : truthVec C C.output = 171 := by
  have h : ∀ u v : Fin 3, (C.wires (oneEach u v)).getD C.output false = M3 u v := hRep
  simp only [truthVec, h]
  decide

theorem truthVec_gate {C : Circuit} (hM : Monotone2 C) (hRB : ReadsBack 6 C)
    {j : ℕ} (hj : j < C.gates.length) :
    ((gateAt C j).inputs = [] ∧ baseSet (truthVec C (6 + j))) ∨
    (∃ a, (gateAt C j).inputs = [a] ∧ truthVec C (6 + j) = truthVec C a) ∨
    (∃ a b, (gateAt C j).inputs = [a, b] ∧
      (truthVec C (6 + j) = truthVec C a &&& truthVec C b ∨
       truthVec C (6 + j) = truthVec C a ||| truthVec C b)) := by
  have hgj := hM (gateAt C j) (by rw [gateAt_eq_getElem C hj]; exact List.getElem_mem hj)
  have hRB' : ∀ u v : Fin 3, (C.wires (oneEach u v)).getD (6 + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => (C.wires (oneEach u v)).getD i false) := by
    intro u v
    have := wires_getD_gate C (oneEach u v) (by rw [oneEach_length]; exact hRB) hj
    simpa [oneEach_length] using this
  have hop_cases : (gateAt C j).op = .and ∨ (gateAt C j).op = .or := by simpa using hgj.1
  rcases hlist : (gateAt C j).inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · left
    refine ⟨rfl, ?_⟩
    rcases hop_cases with hop | hop
    · simp only [truthVec, hRB', hlist, hop, GateOp.eval, List.map_nil, List.all_nil, baseSet]; decide
    · simp only [truthVec, hRB', hlist, hop, GateOp.eval, List.map_nil, List.any_nil, baseSet]; decide
  · right; left
    refine ⟨a, rfl, ?_⟩
    rcases hop_cases with hop | hop
    · simp only [truthVec, hRB', hlist, hop, GateOp.eval, List.map_cons, List.map_nil,
        List.all_cons, List.all_nil, id_eq, Bool.and_true]
    · simp only [truthVec, hRB', hlist, hop, GateOp.eval, List.map_cons, List.map_nil,
        List.any_cons, List.any_nil, id_eq, Bool.or_false]
  · right; right
    refine ⟨a, b, rfl, ?_⟩
    rcases hop_cases with hop | hop
    · left
      simp only [truthVec, hRB', hlist, hop, GateOp.eval, List.map_cons, List.map_nil,
        List.all_cons, List.all_nil, id_eq, Bool.and_true]
      rw [pack9_land]
    · right
      simp only [truthVec, hRB', hlist, hop, GateOp.eval, List.map_cons, List.map_nil,
        List.any_cons, List.any_nil, id_eq, Bool.or_false]
      rw [pack9_lor]
  · rw [hlist] at hgj; simp at hgj

inductive ReachAvoid (C : Circuit) (ban : Option ℕ) (u : ℕ) : ℕ → Prop where
  | refl : ReachAvoid C ban u u
  | step {j i : ℕ} : j < C.gates.length → ban ≠ some j →
      ReachAvoid C ban u (6 + j) → i ∈ (gateAt C j).inputs → ReachAvoid C ban u i

theorem reachAvoid_le {C : Circuit} (hRB : ReadsBack 6 C) {ban : Option ℕ} {u w : ℕ}
    (h : ReachAvoid C ban u w) : w ≤ u := by
  induction h with
  | refl => exact le_refl _
  | step hj _ _ hi ih =>
    have := hRB _ hj _ hi
    omega

theorem reachAvoid_trans {C : Circuit} {ban : Option ℕ} {u v w : ℕ}
    (h1 : ReachAvoid C ban u v) (h2 : ReachAvoid C ban v w) : ReachAvoid C ban u w := by
  induction h2 with
  | refl => exact h1
  | step hj hne _ hi ih => exact ReachAvoid.step hj hne ih hi

theorem reachAvoid_to_reach {C : Circuit} {ban : Option ℕ} {u w : ℕ}
    (hu : Reach 6 C u) (h : ReachAvoid C ban u w) : Reach 6 C w := by
  induction h with
  | refl => exact hu
  | step hj _ _ hi ih => exact Reach.step hj ih hi

theorem reachAvoid_weaken {C : Circuit} {ban : Option ℕ} {u w : ℕ}
    (h : ReachAvoid C ban u w) : ReachAvoid C none u w := by
  induction h with
  | refl => exact ReachAvoid.refl
  | step hj _ _ hi ih => exact ReachAvoid.step hj (by simp) ih hi

theorem reach_to_reachAvoid_none {C : Circuit} {w : ℕ} (h : Reach 6 C w) :
    ReachAvoid C none C.output w := by
  induction h with
  | out => exact ReachAvoid.refl
  | step hj _ hi ih => exact ReachAvoid.step hj (by simp) ih hi

theorem reachAvoid_step_fst {C : Circuit} {ban : Option ℕ} {j w : ℕ}
    (h : ReachAvoid C ban (6 + j) w) (hne : w ≠ 6 + j) :
    ∃ i ∈ (gateAt C j).inputs, ReachAvoid C ban i w := by
  induction h with
  | refl => exact absurd rfl hne
  | step hj' hban hprev hi ih =>
    rename_i j' i'
    by_cases heq : 6 + j' = 6 + j
    · have hjj : j' = j := by omega
      subst hjj
      exact ⟨i', hi, ReachAvoid.refl⟩
    · rcases ih heq with ⟨i0, hi0, hpath⟩
      exact ⟨i0, hi0, ReachAvoid.step hj' hban hpath hi⟩

theorem reachAvoid_has_parent {C : Circuit} {ban : Option ℕ} {u w : ℕ}
    (h : ReachAvoid C ban u w) (hne : w ≠ u) :
    ∃ j < C.gates.length, ban ≠ some j ∧ ReachAvoid C ban u (6 + j) ∧ w ∈ (gateAt C j).inputs := by
  cases h with
  | refl => exact absurd rfl hne
  | step hj hban hprev hi => exact ⟨_, hj, hban, hprev, hi⟩

theorem decompose_M3 {C : Circuit} (hM : Monotone2 C) (hRB : ReadsBack 6 C)
    (hSz : C.size ≤ 6) (hRep : Represents M3 C) :
    InF 6 171 ∨
    (∃ s v a b c x y h0, 1 ≤ s ∧ s ≤ 5 ∧ s + a + b + c ≤ 5 ∧
      InF s v ∧ InR1 v a x ∧ InR1 v b y ∧ (h0 = x &&& y ∨ h0 = x ||| y) ∧ InB c h0) := by
  classical
  have hout_lt : C.output < 6 + C.gates.length :=
    output_lt_bound (oneEach_length (0 : Fin 3) (0 : Fin 3)) (by rw [hRep 0 0]; rfl)
  have hout_ge : 6 ≤ C.output := by
    by_contra hlt
    have h1 := truthVec_input C (by omega : C.output < 6)
    have h2 := truthVec_output hRep
    rw [h2] at h1
    rcases h1 with h | h | h | h | h | h | h | h <;> omega
  obtain ⟨j_out, hj_out_eq⟩ : ∃ j_out, C.output = 6 + j_out := ⟨C.output - 6, by omega⟩
  have hj_out_lt : j_out < C.gates.length := by omega
  have hreach_in : ∀ i < 6, Reach 6 C i := by
    intro i hi
    interval_cases i
    · exact input_must_be_reach hM hRB hRep 0 0 2 0 0 rfl rfl (by decide)
    · exact input_must_be_reach hM hRB hRep 1 1 0 2 2 rfl rfl (by decide)
    · exact input_must_be_reach hM hRB hRep 2 2 1 1 1 rfl rfl (by decide)
    · exact input_must_be_reach hM hRB hRep 3 1 1 0 1 rfl rfl (by decide)
    · exact input_must_be_reach hM hRB hRep 4 2 2 1 0 rfl rfl (by decide)
    · exact input_must_be_reach hM hRB hRep 5 1 1 2 1 rfl rfl (by decide)
  let A : Finset ℕ := (Finset.range C.gates.length).filter (fun j => Reach 6 C (6 + j))
  have hj_out_A : j_out ∈ A := by
    simp [A, hj_out_lt, ← hj_out_eq, Reach.out]
  have hA_le : A.card ≤ 6 := by
    calc A.card ≤ (Finset.range C.gates.length).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = C.gates.length := Finset.card_range _
      _ ≤ 6 := hSz
  let fo (w : ℕ) : ℕ := ∑ j ∈ A, (gateAt C j).inputs.count w
  let W : Finset ℕ := Finset.range 6 ∪ (A.erase j_out).image (fun j => 6 + j)
  have hW_card : W.card = A.card + 5 := by
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_range, Finset.card_image_of_injective _ (fun a b h => by omega),
        Finset.card_erase_of_mem hj_out_A]
      have : 1 ≤ A.card := Finset.card_pos.mpr ⟨j_out, hj_out_A⟩
      omega
    · rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Finset.mem_range] at h1
      simp only [Finset.mem_image] at h2
      rcases h2 with ⟨j, _, rfl⟩; omega
  have hfo_pos : ∀ w ∈ W, 1 ≤ fo w := by
    intro w hw
    have ⟨hrw, hne⟩ : Reach 6 C w ∧ w ≠ C.output := by
      simp only [W, Finset.mem_union, Finset.mem_range, Finset.mem_image, Finset.mem_erase] at hw
      rcases hw with hlt | ⟨j, ⟨hjneq, hjA⟩, rfl⟩
      · exact ⟨hreach_in w hlt, by omega⟩
      · simp only [A, Finset.mem_filter, Finset.mem_range] at hjA
        exact ⟨hjA.2, by omega⟩
    cases hrw with
    | out => exact absurd rfl hne
    | step hj hrj hi =>
      rename_i j
      have hjA : j ∈ A := by simp [A, hj, hrj]
      have hcnt : 1 ≤ (gateAt C j).inputs.count w := List.count_pos_iff.mpr hi
      calc 1 ≤ (gateAt C j).inputs.count w := hcnt
        _ ≤ fo w := Finset.single_le_sum (f := fun k => (gateAt C k).inputs.count w) (fun _ _ => Nat.zero_le _) hjA
  have hsum_fo : ∑ w ∈ W, fo w ≤ ∑ j ∈ A, (gateAt C j).inputs.length := by
    calc ∑ w ∈ W, fo w
        = ∑ w ∈ W, ∑ j ∈ A, (gateAt C j).inputs.count w := rfl
      _ = ∑ j ∈ A, ∑ w ∈ W, (gateAt C j).inputs.count w := Finset.sum_comm
      _ ≤ ∑ j ∈ A, (gateAt C j).inputs.length := by
          apply Finset.sum_le_sum; intro j _
          exact list_count_sum_le_length _ _
  have hsum_len : ∑ j ∈ A, (gateAt C j).inputs.length ≤ 2 * A.card := by
    calc ∑ j ∈ A, (gateAt C j).inputs.length
        ≤ ∑ _j ∈ A, 2 := by
          apply Finset.sum_le_sum; intro j hj
          simp only [A, Finset.mem_filter, Finset.mem_range] at hj
          exact (hM (gateAt C j) (by rw [gateAt_eq_getElem C hj.1]; exact List.getElem_mem hj.1)).2
      _ = 2 * A.card := by simp [Nat.mul_comm]
  have hexcess : (∑ w ∈ W, (fo w - 1)) + (∑ j ∈ A, (2 - (gateAt C j).inputs.length)) ≤ 1 := by
    have h1 : (∑ w ∈ W, (fo w - 1)) + W.card = ∑ w ∈ W, fo w := by
      have : ∑ w ∈ W, ((fo w - 1) + 1) = ∑ w ∈ W, fo w := by
        apply Finset.sum_congr rfl; intro w hw; have := hfo_pos w hw; omega
      rw [← this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : (∑ j ∈ A, (2 - (gateAt C j).inputs.length)) +
        (∑ j ∈ A, (gateAt C j).inputs.length) = 2 * A.card := by
      rw [← Finset.sum_add_distrib]
      have : ∑ j ∈ A, ((2 - (gateAt C j).inputs.length) + (gateAt C j).inputs.length) =
          ∑ _j ∈ A, 2 := by
        apply Finset.sum_congr rfl; intro j hj
        simp only [A, Finset.mem_filter, Finset.mem_range] at hj
        have := (hM (gateAt C j) (by rw [gateAt_eq_getElem C hj.1]; exact List.getElem_mem hj.1)).2
        omega
      rw [this]; simp [Nat.mul_comm]
    omega
  -- Reusable disjointness lemma for ReachAvoid subtrees restricted to S ⊆ A where all k ∈ S have fo = 1
  have hdisj_S : ∀ (S : Finset ℕ) (ban : Option ℕ) (j a b : ℕ),
      S ⊆ A → j ∈ A → (gateAt C j).inputs = [a, b] →
      (∀ k ∈ S, k < j → fo (6 + k) = 1) →
      (∀ m ∈ A, ban ≠ some m → ReachAvoid C ban a (6 + m) →
        ∀ k ∈ S, ReachAvoid C ban (6 + m) (6 + k) → m ∈ S) →
      Disjoint (S.filter fun k => ReachAvoid C ban a (6 + k))
               (S.filter fun k => ReachAvoid C ban b (6 + k)) := by
    intro S ban j a b hSA hjA hinputs hfo1 hup
    by_contra hnd
    rw [Finset.not_disjoint_iff] at hnd
    set I := (S.filter fun k => ReachAvoid C ban a (6 + k)) ∩
             (S.filter fun k => ReachAvoid C ban b (6 + k))
    have hIne : I.Nonempty := by
      rcases hnd with ⟨k, hk1, hk2⟩; exact ⟨k, Finset.mem_inter.mpr ⟨hk1, hk2⟩⟩
    set k := I.max' hIne
    have hkI : k ∈ I := Finset.max'_mem I hIne
    have hk_max : ∀ m ∈ I, m ≤ k := fun m hm => Finset.le_max' I m hm
    simp only [I, Finset.mem_inter, Finset.mem_filter] at hkI
    rcases hkI with ⟨⟨hkS, hka⟩, ⟨_, hkb⟩⟩
    have hj_lt : j < C.gates.length := by simp [A] at hjA; exact hjA.1
    have hrj : Reach 6 C (6 + j) := by simp [A] at hjA; exact hjA.2
    have ha_lt : a < 6 + j := hRB j hj_lt a (by simp [hinputs])
    have hb_lt : b < 6 + j := hRB j hj_lt b (by simp [hinputs])
    have hk_lt_j : k < j := by have := reachAvoid_le hRB hka; omega
    have hfo_k : fo (6 + k) = 1 := hfo1 k hkS hk_lt_j
    have hfo_ge2 : 2 ≤ fo (6 + k) := by
      by_cases h1 : 6 + k = a
      · by_cases h2 : 6 + k = b
        · have hcnt : (gateAt C j).inputs.count (6 + k) = 2 := by
            rw [hinputs, ← h1, ← h2]; simp
          calc 2 = (gateAt C j).inputs.count (6 + k) := hcnt.symm
            _ ≤ fo (6 + k) := Finset.single_le_sum (f := fun x => (gateAt C x).inputs.count (6 + k)) (fun _ _ => Nat.zero_le _) hjA
        · rcases reachAvoid_has_parent hkb h2 with ⟨j2, hj2_lt, _, hj2b, hkj2⟩
          have hr_b : Reach 6 C b := Reach.step hj_lt hrj (by simp [hinputs])
          have hj2A : j2 ∈ A := by
            simp [A, hj2_lt, reachAvoid_to_reach hr_b hj2b]
          have hj2_ne : j2 ≠ j := by
            have := reachAvoid_le hRB hj2b; omega
          have hc1 : 1 ≤ (gateAt C j).inputs.count (6 + k) :=
            List.count_pos_iff.mpr (by simp [hinputs, h1])
          have hc2 : 1 ≤ (gateAt C j2).inputs.count (6 + k) :=
            List.count_pos_iff.mpr hkj2
          have hpair : (gateAt C j).inputs.count (6 + k) + (gateAt C j2).inputs.count (6 + k) ≤ fo (6 + k) := by
            have hsub : ({j, j2} : Finset ℕ) ⊆ A := by
              intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
            calc (gateAt C j).inputs.count (6 + k) + (gateAt C j2).inputs.count (6 + k)
                = ∑ x ∈ ({j, j2} : Finset ℕ), (gateAt C x).inputs.count (6 + k) := by
                  rw [Finset.sum_pair hj2_ne.symm]
              _ ≤ fo (6 + k) := Finset.sum_le_sum_of_subset hsub
          omega
      · by_cases h2 : 6 + k = b
        · rcases reachAvoid_has_parent hka h1 with ⟨j1, hj1_lt, _, hj1a, hkj1⟩
          have hr_a : Reach 6 C a := Reach.step hj_lt hrj (by simp [hinputs])
          have hj1A : j1 ∈ A := by simp [A, hj1_lt, reachAvoid_to_reach hr_a hj1a]
          have hj1_ne : j1 ≠ j := by have := reachAvoid_le hRB hj1a; omega
          have hc1 : 1 ≤ (gateAt C j).inputs.count (6 + k) :=
            List.count_pos_iff.mpr (by simp [hinputs, h2])
          have hc2 : 1 ≤ (gateAt C j1).inputs.count (6 + k) :=
            List.count_pos_iff.mpr hkj1
          have hpair : (gateAt C j).inputs.count (6 + k) + (gateAt C j1).inputs.count (6 + k) ≤ fo (6 + k) := by
            have hsub : ({j, j1} : Finset ℕ) ⊆ A := by
              intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
            calc (gateAt C j).inputs.count (6 + k) + (gateAt C j1).inputs.count (6 + k)
                = ∑ x ∈ ({j, j1} : Finset ℕ), (gateAt C x).inputs.count (6 + k) := by
                  rw [Finset.sum_pair hj1_ne.symm]
              _ ≤ fo (6 + k) := Finset.sum_le_sum_of_subset hsub
          omega
        · rcases reachAvoid_has_parent hka h1 with ⟨j1, hj1_lt, hban1, hj1a, hkj1⟩
          rcases reachAvoid_has_parent hkb h2 with ⟨j2, hj2_lt, _, hj2b, hkj2⟩
          have hr_a : Reach 6 C a := Reach.step hj_lt hrj (by simp [hinputs])
          have hr_b : Reach 6 C b := Reach.step hj_lt hrj (by simp [hinputs])
          have hj1A : j1 ∈ A := by simp [A, hj1_lt, reachAvoid_to_reach hr_a hj1a]
          have hj2A : j2 ∈ A := by simp [A, hj2_lt, reachAvoid_to_reach hr_b hj2b]
          have hj1_ne_j2 : j1 ≠ j2 := by
            intro heq; subst heq
            have hj1S : j1 ∈ S := hup j1 hj1A hban1 hj1a k hkS
              (ReachAvoid.step hj1_lt hban1 ReachAvoid.refl hkj1)
            have hj1I : j1 ∈ I := Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨hj1S, hj1a⟩, Finset.mem_filter.mpr ⟨hj1S, hj2b⟩⟩
            have hle := hk_max j1 hj1I
            have hlt : 6 + k < 6 + j1 := hRB j1 hj1_lt (6 + k) hkj1
            omega
          have hc1 : 1 ≤ (gateAt C j1).inputs.count (6 + k) := List.count_pos_iff.mpr hkj1
          have hc2 : 1 ≤ (gateAt C j2).inputs.count (6 + k) := List.count_pos_iff.mpr hkj2
          have hpair : (gateAt C j1).inputs.count (6 + k) + (gateAt C j2).inputs.count (6 + k) ≤ fo (6 + k) := by
            have hsub : ({j1, j2} : Finset ℕ) ⊆ A := by
              intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
            calc (gateAt C j1).inputs.count (6 + k) + (gateAt C j2).inputs.count (6 + k)
                = ∑ x ∈ ({j1, j2} : Finset ℕ), (gateAt C x).inputs.count (6 + k) := by
                  rw [Finset.sum_pair hj1_ne_j2]
              _ ≤ fo (6 + k) := Finset.sum_le_sum_of_subset hsub
          omega
    omega
  -- Reusable formula-extraction lemma for a tree-like subset (ban = none)
  have htree_InF : ∀ (u : ℕ), Reach 6 C u →
      (∀ k ∈ A.filter (fun k => ReachAvoid C none u (6 + k)), 6 + k < u → fo (6 + k) = 1) →
      InF (A.filter (fun k => ReachAvoid C none u (6 + k))).card (truthVec C u) := by
    intro u
    induction u using Nat.strongRecOn with
    | ind u ih =>
      intro hru hfo1
      by_cases hlt6 : u < 6
      · exact InF.base (truthVec_input C hlt6)
      · obtain ⟨j, rfl⟩ : ∃ j, u = 6 + j := ⟨u - 6, by omega⟩
        have hj_lt : j < C.gates.length := by
          have := reach_lt_bound hRB hout_lt (6 + j) hru; omega
        have hjA : j ∈ A := by simp [A, hj_lt, hru]
        rcases truthVec_gate hM hRB hj_lt with ⟨_, hb⟩ | ⟨a, ha_in, ha_eq⟩ | ⟨a, b, hab_in, hab_eq⟩
        · exact InF.base hb
        · rw [ha_eq]
          have ha_lt : a < 6 + j := hRB j hj_lt a (by simp [ha_in])
          have hra : Reach 6 C a := Reach.step hj_lt hru (by simp [ha_in])
          have hsub : A.filter (fun k => ReachAvoid C none a (6 + k)) ⊆
              A.filter (fun k => ReachAvoid C none (6 + j) (6 + k)) := by
            intro k hk
            simp only [Finset.mem_filter] at hk ⊢
            exact ⟨hk.1, reachAvoid_trans (ReachAvoid.step hj_lt (by simp) ReachAvoid.refl (by simp [ha_in])) hk.2⟩
          have hfo_a : ∀ k ∈ A.filter (fun k => ReachAvoid C none a (6 + k)), 6 + k < a → fo (6 + k) = 1 :=
            fun k hk hka => hfo1 k (hsub hk) (by omega)
          exact InF_mono (Finset.card_le_card hsub) (ih a ha_lt hra hfo_a)
        · have ha_lt : a < 6 + j := hRB j hj_lt a (by simp [hab_in])
          have hb_lt : b < 6 + j := hRB j hj_lt b (by simp [hab_in])
          have hra : Reach 6 C a := Reach.step hj_lt hru (by simp [hab_in])
          have hrb : Reach 6 C b := Reach.step hj_lt hru (by simp [hab_in])
          let Su := A.filter (fun k => ReachAvoid C none (6 + j) (6 + k))
          let Sa := A.filter (fun k => ReachAvoid C none a (6 + k))
          let Sb := A.filter (fun k => ReachAvoid C none b (6 + k))
          have hSa_sub : Sa ⊆ Su := by
            intro k hk; simp only [Sa, Su, Finset.mem_filter] at hk ⊢
            exact ⟨hk.1, reachAvoid_trans (ReachAvoid.step hj_lt (by simp) ReachAvoid.refl (by simp [hab_in])) hk.2⟩
          have hSb_sub : Sb ⊆ Su := by
            intro k hk; simp only [Sb, Su, Finset.mem_filter] at hk ⊢
            exact ⟨hk.1, reachAvoid_trans (ReachAvoid.step hj_lt (by simp) ReachAvoid.refl (by simp [hab_in])) hk.2⟩
          have hSa_eq : Sa = Su.filter (fun k => ReachAvoid C none a (6 + k)) := by
            ext k; simp only [Sa, Su, Finset.mem_filter]
            constructor
            · rintro ⟨hkA, hka⟩
              exact ⟨⟨hkA, reachAvoid_trans (ReachAvoid.step hj_lt (by simp) ReachAvoid.refl (by simp [hab_in])) hka⟩, hka⟩
            · rintro ⟨⟨hkA, _⟩, hka⟩; exact ⟨hkA, hka⟩
          have hSb_eq : Sb = Su.filter (fun k => ReachAvoid C none b (6 + k)) := by
            ext k; simp only [Sb, Su, Finset.mem_filter]
            constructor
            · rintro ⟨hkA, hkb⟩
              exact ⟨⟨hkA, reachAvoid_trans (ReachAvoid.step hj_lt (by simp) ReachAvoid.refl (by simp [hab_in])) hkb⟩, hkb⟩
            · rintro ⟨⟨hkA, _⟩, hkb⟩; exact ⟨hkA, hkb⟩
          have hdisj : Disjoint Sa Sb := by
            rw [hSa_eq, hSb_eq]
            exact hdisj_S Su none j a b (Finset.filter_subset _ _) hjA hab_in
              (fun k hk hkj => hfo1 k hk (by omega))
              (fun m hm _ hma _ _ _ => Finset.mem_filter.mpr
                ⟨hm, reachAvoid_trans (ReachAvoid.step hj_lt (by simp) ReachAvoid.refl (by simp [hab_in])) hma⟩)
          have hj_in_Su : j ∈ Su := Finset.mem_filter.mpr ⟨hjA, ReachAvoid.refl⟩
          have hj_notin_Sa : j ∉ Sa := by
            intro h; simp only [Sa, Finset.mem_filter] at h
            have := reachAvoid_le hRB h.2; omega
          have hj_notin_Sb : j ∉ Sb := by
            intro h; simp only [Sb, Finset.mem_filter] at h
            have := reachAvoid_le hRB h.2; omega
          have hsub_erase : Sa ∪ Sb ⊆ Su.erase j := by
            intro k hk
            rw [Finset.mem_erase]
            rcases Finset.mem_union.mp hk with hka | hkb
            · exact ⟨fun h => hj_notin_Sa (h ▸ hka), hSa_sub hka⟩
            · exact ⟨fun h => hj_notin_Sb (h ▸ hkb), hSb_sub hkb⟩
          have hcard_le : Sa.card + Sb.card + 1 ≤ Su.card := by
            have h1 : (Sa ∪ Sb).card ≤ (Su.erase j).card := Finset.card_le_card hsub_erase
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hj_in_Su] at h1
            have hpos : 1 ≤ Su.card := Finset.card_pos.mpr ⟨j, hj_in_Su⟩
            omega
          have hfa := ih a ha_lt hra (fun k hk hka => hfo1 k (hSa_sub hk) (by omega))
          have hfb := ih b hb_lt hrb (fun k hk hkb => hfo1 k (hSb_sub hk) (by omega))
          rcases hab_eq with heq | heq
          · rw [heq]; exact InF.and hcard_le hfa hfb
          · rw [heq]; exact InF.or hcard_le hfa hfb
  -- Now split into Case A (all gates in A.erase j_out have fo = 1) vs Case B (some g has fo ≥ 2)
  by_cases hcaseA : ∀ k ∈ A.erase j_out, fo (6 + k) = 1
  · left
    have hfo_out : ∀ k ∈ A.filter (fun k => ReachAvoid C none C.output (6 + k)),
        6 + k < C.output → fo (6 + k) = 1 := by
      intro k hk hlt
      simp only [Finset.mem_filter] at hk
      exact hcaseA k (Finset.mem_erase.mpr ⟨by omega, hk.1⟩)
    have hinf := htree_InF C.output Reach.out hfo_out
    rw [truthVec_output hRep] at hinf
    have hle6 : (A.filter (fun k => ReachAvoid C none C.output (6 + k))).card ≤ 6 :=
      le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hA_le
    exact InF_mono hle6 hinf
  · right
    have hex_g : ∃ g ∈ A.erase j_out, 2 ≤ fo (6 + g) := by
      by_contra hno
      apply hcaseA
      intro k hk
      have hkW : 6 + k ∈ W := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
      have hpos := hfo_pos (6 + k) hkW
      have hle1 : ¬ (2 ≤ fo (6 + k)) := fun h => hno ⟨k, hk, h⟩
      omega
    rcases hex_g with ⟨g, hg_erase, hg_fo2⟩
    have hg_ne_out : g ≠ j_out := (Finset.mem_erase.mp hg_erase).1
    have hgA : g ∈ A := (Finset.mem_erase.mp hg_erase).2
    have hgW : 6 + g ∈ W := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g, hg_erase, rfl⟩)
    have hg_term : 1 ≤ fo (6 + g) - 1 := by omega
    have hsum_w_ge1 : 1 ≤ ∑ w ∈ W, (fo w - 1) :=
      le_trans hg_term (Finset.single_le_sum (f := fun w => fo w - 1) (fun _ _ => Nat.zero_le _) hgW)
    have hsum_w_eq1 : ∑ w ∈ W, (fo w - 1) = 1 := by omega
    have hsum_len_eq0 : ∑ j ∈ A, (2 - (gateAt C j).inputs.length) = 0 := by omega
    -- Deduce exact fanout and exact fan-in 2
    have hfo_g_eq2 : fo (6 + g) = 2 := by
      have := Finset.single_le_sum (f := fun w => fo w - 1) (fun _ _ => Nat.zero_le _) hgW
      omega
    have hfo_other_eq1 : ∀ w ∈ W, w ≠ 6 + g → fo w = 1 := by
      intro w hw hne
      have hpair : (fo (6 + g) - 1) + (fo w - 1) ≤ ∑ x ∈ W, (fo x - 1) := by
        have hsub : ({6 + g, w} : Finset ℕ) ⊆ W := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        calc (fo (6 + g) - 1) + (fo w - 1)
            = ∑ x ∈ ({6 + g, w} : Finset ℕ), (fo x - 1) := by rw [Finset.sum_pair hne.symm]
          _ ≤ ∑ x ∈ W, (fo x - 1) := Finset.sum_le_sum_of_subset hsub
      have hpos := hfo_pos w hw
      omega
    have hlen_eq2 : ∀ j ∈ A, (gateAt C j).inputs.length = 2 := by
      intro j hj
      have hle2 : (gateAt C j).inputs.length ≤ 2 := by
        simp only [A, Finset.mem_filter, Finset.mem_range] at hj
        exact (hM (gateAt C j) (by rw [gateAt_eq_getElem C hj.1]; exact List.getElem_mem hj.1)).2
      have h0 : 2 - (gateAt C j).inputs.length = 0 := by
        have := Finset.single_le_sum (f := fun x => 2 - (gateAt C x).inputs.length)
          (fun _ _ => Nat.zero_le _) hj
        omega
      omega
    have hA_eq6 : A.card = 6 := by
      have h1 : (∑ w ∈ W, (fo w - 1)) + W.card = ∑ w ∈ W, fo w := by
        have : ∑ w ∈ W, ((fo w - 1) + 1) = ∑ w ∈ W, fo w := by
          apply Finset.sum_congr rfl; intro w hw; have := hfo_pos w hw; omega
        rw [← this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    -- Lower subtree SubG := gates reachable from 6 + g
    let SubG : Finset ℕ := A.filter (fun k => ReachAvoid C none (6 + g) (6 + k))
    have hg_in_SubG : g ∈ SubG := Finset.mem_filter.mpr ⟨hgA, ReachAvoid.refl⟩
    have hjout_notin_SubG : j_out ∉ SubG := by
      intro h
      simp only [SubG, Finset.mem_filter] at h
      have hle1 : 6 + j_out ≤ 6 + g := reachAvoid_le hRB h.2
      have hrg : Reach 6 C (6 + g) := by simp [A] at hgA; exact hgA.2
      have hle2 : 6 + g ≤ 6 + j_out := by
        rw [← hj_out_eq]; exact reachAvoid_le hRB (reach_to_reachAvoid_none hrg)
      exact hg_ne_out (by omega)
    have hSubG_sub : SubG ⊆ A := Finset.filter_subset _ _
    have hs_pos : 1 ≤ SubG.card := Finset.card_pos.mpr ⟨g, hg_in_SubG⟩
    have hs_le5 : SubG.card ≤ 5 := by
      have hsub : SubG ⊆ A.erase j_out := by
        intro k hk; exact Finset.mem_erase.mpr ⟨fun h => hjout_notin_SubG (h ▸ hk), hSubG_sub hk⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hj_out_A, hA_eq6] at this
      exact this
    have hInF_g : InF SubG.card (truthVec C (6 + g)) := by
      have hrg : Reach 6 C (6 + g) := by simp [A] at hgA; exact hgA.2
      apply htree_InF (6 + g) hrg
      intro k hk hlt
      simp only [Finset.mem_filter] at hk
      have hkne_out : k ≠ j_out := fun h => hjout_notin_SubG (h ▸ Finset.mem_filter.mpr hk)
      have hkW : 6 + k ∈ W := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hkne_out, hk.1⟩, rfl⟩)
      exact hfo_other_eq1 (6 + k) hkW (by omega)
    -- Upper part Top := A \ SubG
    let Top : Finset ℕ := A \ SubG
    have hTop_card : Top.card = 6 - SubG.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSubG_sub, hA_eq6]
    have hTop_sub_A : Top ⊆ A := Finset.sdiff_subset
    have hTop_fo1 : ∀ k ∈ Top, k ≠ j_out → fo (6 + k) = 1 := by
      intro k hk hkne
      have hkA : k ∈ A := hTop_sub_A hk
      have hkg : k ≠ g := fun h => (Finset.mem_sdiff.mp hk).2 (h ▸ hg_in_SubG)
      have hkW : 6 + k ∈ W := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hkne, hkA⟩, rfl⟩)
      exact hfo_other_eq1 (6 + k) hkW (by omega)
    -- No gate in Top can read any wire 6 + k with k ∈ SubG \ {g}
    have hTop_no_sub : ∀ j ∈ Top, ∀ k ∈ SubG, k ≠ g → 6 + k ∉ (gateAt C j).inputs := by
      intro j hj k hk hkg hmem
      have hkA : k ∈ A := hSubG_sub hk
      have hkne_out : k ≠ j_out := fun h => hjout_notin_SubG (h ▸ hk)
      have hkW : 6 + k ∈ W := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hkne_out, hkA⟩, rfl⟩)
      have hfo_k : fo (6 + k) = 1 := hfo_other_eq1 (6 + k) hkW (by omega)
      have hka : ReachAvoid C none (6 + g) (6 + k) := (Finset.mem_filter.mp hk).2
      rcases reachAvoid_has_parent hka (by omega) with ⟨j1, hj1_lt, _, hj1g, hkj1⟩
      have hrg : Reach 6 C (6 + g) := by simp [A] at hgA; exact hgA.2
      have hj1A : j1 ∈ A := by simp [A, hj1_lt, reachAvoid_to_reach hrg hj1g]
      have hj1_SubG : j1 ∈ SubG := Finset.mem_filter.mpr ⟨hj1A, hj1g⟩
      have hj_ne_j1 : j ≠ j1 := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hj1_SubG)
      have hc1 : 1 ≤ (gateAt C j).inputs.count (6 + k) := List.count_pos_iff.mpr hmem
      have hc2 : 1 ≤ (gateAt C j1).inputs.count (6 + k) := List.count_pos_iff.mpr hkj1
      have hpair : (gateAt C j).inputs.count (6 + k) + (gateAt C j1).inputs.count (6 + k) ≤ fo (6 + k) := by
        have hsub : ({j, j1} : Finset ℕ) ⊆ A := by
          intro x hx; simp at hx; rcases hx with rfl | rfl; exact hTop_sub_A hj; exact hj1A
        calc (gateAt C j).inputs.count (6 + k) + (gateAt C j1).inputs.count (6 + k)
            = ∑ x ∈ ({j, j1} : Finset ℕ), (gateAt C x).inputs.count (6 + k) := by
              rw [Finset.sum_pair hj_ne_j1]
          _ ≤ fo (6 + k) := Finset.sum_le_sum_of_subset hsub
      omega
    -- Define TopG u and usesG_wire u
    let TopG (u : ℕ) : Finset ℕ := Top.filter (fun k => ReachAvoid C (some g) u (6 + k))
    let usesG (u : ℕ) : ℕ :=
      if u = 6 + g then 1 else ∑ k ∈ TopG u, (gateAt C k).inputs.count (6 + g)
    have hTopG_g : TopG (6 + g) = ∅ := by
      have hsame : ∀ w, ReachAvoid C (some g) (6 + g) w → w = 6 + g := by
        intro w hw
        induction hw with
        | refl => rfl
        | step hj' hban' hprev' hi' ih =>
          rename_i j' i'
          have : j' = g := by omega
          exact absurd (congrArg some this.symm) hban'
      ext k; simp only [TopG, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hk hpath
      have := hsame (6 + k) hpath
      have hgk : g = k := by omega
      exact (Finset.mem_sdiff.mp hk).2 (hgk ▸ hg_in_SubG)
    -- TopG C.output = Top
    have hTopG_out : TopG C.output = Top := by
      ext k; simp only [TopG, Finset.mem_filter, and_iff_left_iff_imp]
      intro hkTop
      have hkA : k ∈ A := hTop_sub_A hkTop
      have hrk : Reach 6 C (6 + k) := by simp [A] at hkA; exact hkA.2
      -- Any path in Reach 6 C (6 + k) cannot pass through 6 + g, else k ∈ SubG
      have hlift : ∀ w, Reach 6 C w → ¬ ReachAvoid C none (6 + g) w → ReachAvoid C (some g) C.output w := by
        intro w hw
        induction hw with
        | out => intro _; exact ReachAvoid.refl
        | step hj hprev hi ih =>
          rename_i j i
          intro hnotg
          have hj_ne_g : j ≠ g := by
            intro heq; subst heq
            exact hnotg (ReachAvoid.step hj (by simp) ReachAvoid.refl hi)
          have hprev_notg : ¬ ReachAvoid C none (6 + g) (6 + j) := by
            intro hgp
            exact hnotg (ReachAvoid.step hj (by simp) hgp hi)
          exact ReachAvoid.step hj (by simp [Ne.symm hj_ne_g]) (ih hprev_notg) hi
      apply hlift (6 + k) hrk
      intro hgp
      exact (Finset.mem_sdiff.mp hkTop).2 (Finset.mem_filter.mpr ⟨hkA, hgp⟩)
    -- usesG C.output = 2
    have husesG_out : usesG C.output = 2 := by
      have hne : C.output ≠ 6 + g := by omega
      simp only [usesG, hne, ite_false, hTopG_out]
      have hsub_zero : ∑ k ∈ SubG, (gateAt C k).inputs.count (6 + g) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        rw [List.count_eq_zero]
        intro hmem
        have hk_lt : k < C.gates.length := by have := hSubG_sub hk; simp [A] at this; exact this.1
        have hlt : 6 + g < 6 + k := hRB k hk_lt (6 + g) hmem
        have hle : 6 + k ≤ 6 + g := reachAvoid_le hRB (Finset.mem_filter.mp hk).2
        omega
      have hsplit : ∑ k ∈ A, (gateAt C k).inputs.count (6 + g) =
          (∑ k ∈ Top, (gateAt C k).inputs.count (6 + g)) +
          (∑ k ∈ SubG, (gateAt C k).inputs.count (6 + g)) := by
        rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hSubG_sub]
      have : fo (6 + g) = 2 := hfo_g_eq2
      change ∑ k ∈ A, (gateAt C k).inputs.count (6 + g) = 2 at this
      omega
    have hno_sub_avoid : ∀ w, ReachAvoid C (some g) C.output w → ∀ k ∈ SubG, k ≠ g → w ≠ 6 + k := by
      intro w hw
      induction hw with
      | refl =>
        intro k hk _ hEq
        have hkj : k = j_out := by omega
        subst hkj
        exact hjout_notin_SubG hk
      | step hj' hban' hprev hi' ih =>
        rename_i j' i'
        intro k hk hkg hEq
        subst hEq
        have hj'A : j' ∈ A := by simp [A, hj', reachAvoid_to_reach Reach.out hprev]
        have hj'ne_g : j' ≠ g := fun h => hban' (congrArg some h.symm)
        have hj'Top : j' ∈ Top := by
          rw [Finset.mem_sdiff]; refine ⟨hj'A, ?_⟩
          intro hj'Sub
          exact ih j' hj'Sub hj'ne_g rfl
        exact hTop_no_sub j' hj'Top k hk hkg hi'
    -- Main induction on u with ReachAvoid C (some g) C.output u
    set v := truthVec C (6 + g)
    have hmain_top : ∀ u, ReachAvoid C (some g) C.output u →
        (usesG u = 0 → InF (TopG u).card (truthVec C u)) ∧
        (usesG u = 1 → InR1 v (TopG u).card (truthVec C u)) ∧
        (usesG u = 2 → InR2 v (TopG u).card (truthVec C u)) := by
      intro u
      induction u using Nat.strongRecOn with
      | ind u ih =>
        intro hpath
        by_cases hlt6 : u < 6
        · have hne : u ≠ 6 + g := by omega
          have hTg : TopG u = ∅ := by
            ext k; simp only [TopG, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ hp; have := reachAvoid_le hRB hp; omega
          have hu0 : usesG u = 0 := by simp [usesG, hne, hTg]
          refine ⟨fun _ => InF.base (truthVec_input C hlt6), fun h => by omega, fun h => by omega⟩
        · by_cases hug : u = 6 + g
          · subst hug
            have hu1 : usesG (6 + g) = 1 := by simp [usesG]
            refine ⟨fun h => by omega, fun _ => InR1.var, fun h => by omega⟩
          · obtain ⟨j, rfl⟩ : ∃ j, u = 6 + j := ⟨u - 6, by omega⟩
            have hru : Reach 6 C (6 + j) := reachAvoid_to_reach Reach.out hpath
            have hj_lt : j < C.gates.length := by
              have := reach_lt_bound hRB hout_lt (6 + j) hru; omega
            have hjA : j ∈ A := by simp [A, hj_lt, hru]
            have hj_ne_g : j ≠ g := by omega
            have hjTop : j ∈ Top :=
              Finset.mem_sdiff.mpr ⟨hjA, fun hjSub => hno_sub_avoid (6 + j) hpath j hjSub hj_ne_g rfl⟩
            -- Gate j has exactly 2 inputs [a, b]
            have hlen2 := hlen_eq2 j hjA
            rcases truthVec_gate hM hRB hj_lt with ⟨hnil, _⟩ | ⟨a, ha_in, _⟩ | ⟨a, b, hab_in, hab_eq⟩
            · rw [hnil] at hlen2; simp at hlen2
            · rw [ha_in] at hlen2; simp at hlen2
            · have ha_lt : a < 6 + j := hRB j hj_lt a (by simp [hab_in])
              have hb_lt : b < 6 + j := hRB j hj_lt b (by simp [hab_in])
              have hpa : ReachAvoid C (some g) C.output a :=
                ReachAvoid.step hj_lt (by simp [Ne.symm hj_ne_g]) hpath (by simp [hab_in])
              have hpb : ReachAvoid C (some g) C.output b :=
                ReachAvoid.step hj_lt (by simp [Ne.symm hj_ne_g]) hpath (by simp [hab_in])
              -- Disjointness of TopG a and TopG b
              have hdisj : Disjoint (TopG a) (TopG b) := by
                exact hdisj_S Top (some g) j a b hTop_sub_A hjA hab_in
                  (fun k hk hkj => hTop_fo1 k hk (by
                    have hj_le_out : 6 + j ≤ 6 + j_out := by
                      rw [← hj_out_eq]; exact reachAvoid_le hRB hpath
                    omega))
                  (fun m hm hbanm _ k hk hmk => by
                    rw [Finset.mem_sdiff]; refine ⟨hm, ?_⟩
                    intro hmSub
                    have hmg : ReachAvoid C none (6 + g) (6 + m) := (Finset.mem_filter.mp hmSub).2
                    have hmk_none : ReachAvoid C none (6 + m) (6 + k) := reachAvoid_weaken hmk
                    exact (Finset.mem_sdiff.mp hk).2
                      (Finset.mem_filter.mpr ⟨hTop_sub_A hk, reachAvoid_trans hmg hmk_none⟩))
              -- TopG (6 + j) = insert j (TopG a ∪ TopG b)
              have hTopG_eq : TopG (6 + j) = insert j (TopG a ∪ TopG b) := by
                ext k
                simp only [TopG, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
                constructor
                · rintro ⟨hkTop, hkj⟩
                  by_cases heq : k = j
                  · left; exact heq
                  · right
                    rcases reachAvoid_step_fst hkj (by omega) with ⟨i, hi, hik⟩
                    rw [hab_in] at hi
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                    rcases hi with rfl | rfl
                    · left; exact ⟨hkTop, hik⟩
                    · right; exact ⟨hkTop, hik⟩
                · rintro (rfl | ⟨hkTop, hka⟩ | ⟨hkTop, hkb⟩)
                  · exact ⟨hjTop, ReachAvoid.refl⟩
                  · exact ⟨hkTop, reachAvoid_trans
                      (ReachAvoid.step hj_lt (by simp [Ne.symm hj_ne_g]) ReachAvoid.refl (by simp [hab_in])) hka⟩
                  · exact ⟨hkTop, reachAvoid_trans
                      (ReachAvoid.step hj_lt (by simp [Ne.symm hj_ne_g]) ReachAvoid.refl (by simp [hab_in])) hkb⟩
              have hj_notin_ab : j ∉ TopG a ∪ TopG b := by
                simp only [TopG, Finset.mem_union, Finset.mem_filter, not_or, not_and]
                exact ⟨fun _ h => by have := reachAvoid_le hRB h; omega,
                       fun _ h => by have := reachAvoid_le hRB h; omega⟩
              have hcard_eq : (TopG (6 + j)).card = (TopG a).card + (TopG b).card + 1 := by
                rw [hTopG_eq, Finset.card_insert_of_notMem hj_notin_ab,
                    Finset.card_union_of_disjoint hdisj]
              have huses_eq : usesG (6 + j) = usesG a + usesG b := by
                have hne_j : 6 + j ≠ 6 + g := by omega
                simp only [usesG, hne_j, ite_false]
                rw [hTopG_eq, Finset.sum_insert hj_notin_ab, Finset.sum_union hdisj]
                have hcnt_j : (gateAt C j).inputs.count (6 + g) =
                    (if a = 6 + g then 1 else 0) + (if b = 6 + g then 1 else 0) := by
                  rw [hab_in]
                  by_cases ha : a = 6 + g <;> by_cases hb : b = 6 + g <;> simp [ha, hb]
                have hwa : (if a = 6 + g then 1 else 0) + ∑ k ∈ TopG a, (gateAt C k).inputs.count (6 + g) =
                    if a = 6 + g then 1 else ∑ k ∈ TopG a, (gateAt C k).inputs.count (6 + g) := by
                  split_ifs with h
                  · subst h; rw [hTopG_g]; simp
                  · simp
                have hwb : (if b = 6 + g then 1 else 0) + ∑ k ∈ TopG b, (gateAt C k).inputs.count (6 + g) =
                    if b = 6 + g then 1 else ∑ k ∈ TopG b, (gateAt C k).inputs.count (6 + g) := by
                  split_ifs with h
                  · subst h; rw [hTopG_g]; simp
                  · simp
                omega
              have iha := ih a ha_lt hpa
              have ihb := ih b hb_lt hpb
              refine ⟨?_, ?_, ?_⟩
              · intro hu0
                have ha0 : usesG a = 0 := by omega
                have hb0 : usesG b = 0 := by omega
                rcases hab_eq with heq | heq
                · rw [heq]; exact InF.and (by omega) (iha.1 ha0) (ihb.1 hb0)
                · rw [heq]; exact InF.or (by omega) (iha.1 ha0) (ihb.1 hb0)
              · intro hu1
                have hcases : (usesG a = 1 ∧ usesG b = 0) ∨ (usesG a = 0 ∧ usesG b = 1) := by omega
                rcases hcases with ⟨ha1, hb0⟩ | ⟨ha0, hb1⟩
                · rcases hab_eq with heq | heq
                  · rw [heq]; exact InR1.and (by omega) (iha.2.1 ha1) (ihb.1 hb0)
                  · rw [heq]; exact InR1.or (by omega) (iha.2.1 ha1) (ihb.1 hb0)
                · rcases hab_eq with heq | heq
                  · rw [heq, Nat.land_comm]; exact InR1.and (by omega) (ihb.2.1 hb1) (iha.1 ha0)
                  · rw [heq, Nat.lor_comm]; exact InR1.or (by omega) (ihb.2.1 hb1) (iha.1 ha0)
              · intro hu2
                have hcases : (usesG a = 2 ∧ usesG b = 0) ∨ (usesG a = 0 ∧ usesG b = 2) ∨
                    (usesG a = 1 ∧ usesG b = 1) := by omega
                rcases hcases with ⟨ha2, hb0⟩ | ⟨ha0, hb2⟩ | ⟨ha1, hb1⟩
                · rcases hab_eq with heq | heq
                  · rw [heq]; exact InR2.lift_and (by omega) (iha.2.2 ha2) (ihb.1 hb0)
                  · rw [heq]; exact InR2.lift_or (by omega) (iha.2.2 ha2) (ihb.1 hb0)
                · rcases hab_eq with heq | heq
                  · rw [heq, Nat.land_comm]; exact InR2.lift_and (by omega) (ihb.2.2 hb2) (iha.1 ha0)
                  · rw [heq, Nat.lor_comm]; exact InR2.lift_or (by omega) (ihb.2.2 hb2) (iha.1 ha0)
                · rcases hab_eq with heq | heq
                  · rw [heq]; exact InR2.join_and (by omega) (iha.2.1 ha1) (ihb.2.1 hb1)
                  · rw [heq]; exact InR2.join_or (by omega) (iha.2.1 ha1) (ihb.2.1 hb1)
    have hR2_out : InR2 v (6 - SubG.card) 171 := by
      have h := (hmain_top C.output ReachAvoid.refl).2.2 husesG_out
      rw [hTopG_out, hTop_card, truthVec_output hRep] at h
      exact h
    rcases InR2_split hR2_out 0 InB.target with ⟨a, b, c, x, y, h0, hbd, hx, hy, hop, hbc⟩
    exact ⟨SubG.card, v, a, b, c, x, y, h0, hs_pos, hs_le5, by omega, hInF_g, hx, hy, hop, hbc⟩

/-! ## Section 5: Part 3 — Kernel-Checked Bitmask Refutation of Case A & Case B -/

def FM0 : ℕ := 6703903964971298550513851223398529954289006718184201223215422082556157247100820273856062553167198770612814278308967135260809379208682332754568739492462721
def FM1 : ℕ := 6756278264645804627077973060856148259526718073466519407968896533989437490412491062901373979313941092812702659559342377725348607425508021385093378222391703
def FM2 : ℕ := 7921631297230241772906984398938386052666911482908424576136344571568679270985789678213565736727202570878354511211994035868789509926586328019719457729774591
def FM3 : ℕ := 13399154497784432748841825834742911990924266460374879854839024350494210104384184852709199414812403456550507056215915310383063509658357674159471296121378815

def BM0 : ℕ := 2993155353253689176481146537402947624255349848014848
def BM1 : ℕ := 2993155353253689176481146537402947624255349848014848
def BM2 : ℕ := 5249713881989501569641717892289879802633167084453888
def BM3 : ℕ := 6393341031047152095761434226623136170777259137481913786761982238486371543340204312783231502671339004132129141396967984406666091558978989597925572608
def BM4 : ℕ := 163067657274306170209498499473296400744664955407935706565743564195377641729293871906915638659728256339643369692546421450436496508893166053991664060416

def P256 : ℕ := 115792089237316195423570985008687907853269984665640564039457584007913129639936
def P511 : ℕ := 6703903964971298549787012499102923063739682910296196688861780721860882015036773488400937149083451713845015929093243025426876941405973284973216824503042048
def REL171 : ℕ := 7123006649579532511120367526191149401437418912453287718479472104679816351053856001455694084751312220159019442193464247983487312963041895255227104399200015
def D10 : ℕ := 52374299674506076564121837457618305237711355282318184753474451433280243311670789045311426146742322199888381250375242464539228216825688630524638729928982
def D21 : ℕ := 1165353032584437145829011338082237793140193409441905168167448037579241780573298615312191757413261478065651851652651658143440902501078306634626079507382888
def D32 : ℕ := 5477523200554190975934841435804525938257354977466455278702679778925530833398395174495633678085200885672152545003921274514273999731771346139751838391604224

def FL0 : List ℕ := [0, 7, 56, 73, 146, 292, 448, 511]
def BL2 : List ℕ := [43, 139, 163, 169, 170, 171]
def BL3 : List ℕ := [41, 43, 131, 139, 162, 163, 168, 169, 170, 171, 175, 235, 427, 431, 491]

def FM : ℕ → ℕ
  | 0 => FM0
  | 1 => FM1
  | 2 => FM2
  | _ => FM3

def BM : ℕ → ℕ
  | 0 => BM0
  | 1 => BM1
  | 2 => BM2
  | 3 => BM3
  | _ => BM4

def pow2 (k : ℕ) : ℕ :=
  if Nat.ble k 256 then 2 ^ k else P256 * (2 ^ (k - 256))

def bitAt (m k : ℕ) : Bool := Nat.beq ((m / pow2 k) % 2) 1

def allMaskAux : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, base, m, f => if Nat.beq m 0 then true else f base
  | d + 1, base, m, f =>
    if Nat.beq m 0 then true
    else
      let half := 2 ^ d
      let p := pow2 half
      allMaskAux d base (m % p) f && allMaskAux d (base + half) (m / p) f

def allMask (m : ℕ) (f : ℕ → Bool) : Bool := allMaskAux 9 0 m f

def orMaskAux : ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, base, m, f => if Nat.beq m 0 then 0 else f base
  | d + 1, base, m, f =>
    if Nat.beq m 0 then 0
    else
      let half := 2 ^ d
      let p := pow2 half
      orMaskAux d base (m % p) f ||| orMaskAux d (base + half) (m / p) f

def orMask (m : ℕ) (f : ℕ → ℕ) : ℕ := orMaskAux 9 0 m f

def forceNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (k 0) (fun m _ => k (m + 1)) n

def subMaskAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, mask => mask
  | b + 1, free, mask =>
    let m := subMaskAux b free mask
    if bitAt free b then m ||| (m * pow2 (2 ^ b)) else m

def subMask (z free : ℕ) : ℕ := subMaskAux 9 free (pow2 z)

def invStepOne (y z : ℕ) : ℕ :=
  let cy := 511 - y
  let cz := 511 - z
  let m1 := if Nat.beq (z &&& cy) 0 then subMask z cy else 0
  let m2 := if Nat.beq (y &&& cz) 0 then subMask (z &&& cy) y else 0
  m1 ||| m2

def subOf (a b : ℕ) : Bool := Nat.beq (a &&& b) a

def stepF0One (x : ℕ) : ℕ :=
  1 ||| P511 ||| pow2 x |||
  pow2 (x &&& 7) ||| pow2 (x ||| 7) |||
  pow2 (x &&& 56) ||| pow2 (x ||| 56) |||
  pow2 (x &&& 448) ||| pow2 (x ||| 448) |||
  pow2 (x &&& 73) ||| pow2 (x ||| 73) |||
  pow2 (x &&& 146) ||| pow2 (x ||| 146) |||
  pow2 (x &&& 292) ||| pow2 (x ||| 292)

def invMaskL (ly : List ℕ) (mz : ℕ) : ℕ :=
  orMask mz fun z => ly.foldl (fun acc y => acc ||| invStepOne y z) 0

def invMask (my mz : ℕ) : ℕ :=
  orMask mz fun z => orMask my fun y => invStepOne y z

def checkPairDisjL (mx : ℕ) (lz : List ℕ) (my : ℕ) : Bool :=
  allMask mx fun x => lz.all fun z => Nat.beq (invStepOne x z &&& my) 0

def checkOpMiss (mx my dst : ℕ) : Bool :=
  allMask mx fun x => allMask my fun y => !(bitAt dst (x &&& y)) && !(bitAt dst (x ||| y))

def r2Mask (v r1m : ℕ) : ℕ :=
  r1m ||| orMask r1m stepF0One ||| orMask FM1 (fun y => pow2 (v &&& y) ||| pow2 (v ||| y))

def checkS3v (v : ℕ) : Bool :=
  forceNat (stepF0One v) fun r1m =>
  forceNat (invStepOne v 171) fun p0 =>
  !(bitAt BM2 v) &&
  Nat.beq (p0 &&& r1m) 0 &&
  (allMask (r1m &&& REL171) fun x => Nat.beq (invStepOne x 171 &&& r1m) 0) &&
  (if Nat.beq p0 0 then true else
    forceNat (r2Mask v r1m) fun r2m =>
    Nat.beq (p0 &&& r2m) 0)

def checkS2v (v : ℕ) : Bool :=
  forceNat (stepF0One v) fun r1m =>
  forceNat (invStepOne v 171) fun p0 =>
  !(bitAt BM3 v) &&
  (BL2.all fun z => Nat.beq (invStepOne v z &&& r1m) 0) &&
  (allMask (r1m &&& REL171) fun x => Nat.beq (invStepOne x 171 &&& r1m) 0) &&
  forceNat (p0 ||| orMask (r1m &&& REL171) (fun x => invStepOne x 171)) fun needR2 =>
  if Nat.beq needR2 0 then true else
    forceNat (r2Mask v r1m) fun r2m =>
    Nat.beq (needR2 &&& r2m) 0 &&
    (if Nat.beq p0 0 then true else
      Nat.beq (r2m &&& invMaskL FL0 p0) 0 &&
      checkOpMiss r1m FM1 p0 &&
      allMask FM2 fun y => !(bitAt p0 (v &&& y)) && !(bitAt p0 (v ||| y)))

def checkS1v (v : ℕ) : Bool :=
  forceNat (stepF0One v) fun r1m =>
  forceNat (r2Mask v r1m) fun r2m =>
  forceNat (invStepOne v 171) fun p0 =>
  forceNat (orMask (r1m &&& REL171) (fun x => invStepOne x 171)) fun q0 =>
  !(bitAt BM4 v) &&
  (BL3.all fun z => Nat.beq (invStepOne v z &&& r1m) 0) &&
  (BL2.all fun z => Nat.beq (invStepOne v z &&& r2m) 0) &&
  checkPairDisjL r1m BL2 r1m &&
  (allMask (r1m &&& REL171) fun x => Nat.beq (invStepOne x 171 &&& r2m) 0) &&
  (allMask (r2m &&& REL171) fun x => Nat.beq (invStepOne x 171 &&& r2m) 0) &&
  (if Nat.beq q0 0 then true else
    Nat.beq (r2m &&& invMaskL FL0 q0) 0 &&
    checkOpMiss r1m FM1 q0 &&
    (allMask FM2 fun y => !(bitAt q0 (v &&& y)) && !(bitAt q0 (v ||| y)))) &&
  (if Nat.beq p0 0 then true else
    forceNat (invMaskL FL0 p0) fun p1 =>
    forceNat (invMaskL FL0 p1 ||| invMask FM1 p0) fun p2 =>
    Nat.beq (r2m &&& p2) 0 &&
    (allMask FM3 fun y => !(bitAt p0 (v &&& y)) && !(bitAt p0 (v ||| y))) &&
    (allMask FM2 fun y => !(bitAt p1 (v &&& y)) && !(bitAt p1 (v ||| y))) &&
    checkOpMiss r1m FM2 p0 &&
    checkOpMiss r1m FM1 p1)

def checkClosureF (ma mb dst : ℕ) : Bool :=
  allMask ma fun a => allMask mb fun b => bitAt dst (a &&& b) && bitAt dst (a ||| b)

def checkStepB (my mz dst : ℕ) : Bool :=
  allMask my fun y => allMask mz fun z => subOf (invStepOne y z) dst

def checkAllF : Bool :=
  subOf FM0 FM1 && subOf FM1 FM2 && subOf FM2 FM3 &&
  checkClosureF FM0 FM0 FM1 &&
  checkClosureF FM0 FM1 FM2 &&
  checkClosureF FM0 FM2 FM3 &&
  checkClosureF FM1 FM1 FM3

def checkAllB : Bool :=
  bitAt BM0 171 &&
  subOf BM0 BM1 && subOf BM1 BM2 && subOf BM2 BM3 && subOf BM3 BM4 &&
  checkStepB FM0 BM0 BM1 &&
  checkStepB FM0 BM1 BM2 && checkStepB FM1 BM0 BM2 &&
  checkStepB FM0 BM2 BM3 && checkStepB FM1 BM1 BM3 && checkStepB FM2 BM0 BM3 &&
  checkStepB FM0 BM3 BM4 && checkStepB FM1 BM2 BM4 && checkStepB FM2 BM1 BM4 && checkStepB FM3 BM0 BM4

def checkDisjA : Bool :=
  Nat.beq (FM3 &&& BM3) 0 && Nat.beq (FM2 &&& BM4) 0

private theorem ok_P256 : P256 = 2 ^ 256 := rfl
private theorem ok_P511 : P511 = P256 * (2 ^ 255) := rfl
private theorem ok_REL171 : REL171 = subMask 171 340 ||| subMask 0 171 := rfl
private theorem ok_D10 : D10 = FM1 ^^^ FM0 := rfl
private theorem ok_D21 : D21 = FM2 ^^^ FM1 := rfl
private theorem ok_D32 : D32 = FM3 ^^^ FM2 := rfl
private theorem ok_BM1 : BM1 = 2 ^ 171 := rfl
private theorem ok_FM0_mem : allMask FM0 (fun x => FL0.any (fun w => Nat.beq x w)) = true := rfl
private theorem ok_BL2_mem : allMask BM2 (fun z => BL2.any (fun w => Nat.beq z w)) = true := rfl
private theorem ok_BL3_mem : allMask BM3 (fun z => BL3.any (fun w => Nat.beq z w)) = true := rfl

private theorem ok_F : checkAllF = true := rfl
private theorem ok_B : checkAllB = true := rfl
private theorem ok_A : checkDisjA = true := rfl
private theorem ok_S3 : allMask D32 checkS3v = true := rfl
private theorem ok_S2 : allMask D21 checkS2v = true := rfl
private theorem ok_S1 : allMask D10 checkS1v = true := rfl

/-! ### Soundness of Bitmask Combinators -/

private theorem beq_zero_eq_false {m : ℕ} (h : m ≠ 0) : Nat.beq m 0 = false := by
  cases m with
  | zero => exact absurd rfl h
  | succ _ => rfl

private theorem testBit_eq_false_of_lt512 {x j : ℕ} (hx : x < 512) (hj : 9 ≤ j) :
    x.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (by change 2 ^ 9 ≤ 2 ^ j; exact Nat.pow_le_pow_right (by omega) hj))

private theorem pow2_eq {k : ℕ} (hk : k < 512) : pow2 k = 2 ^ k := by
  unfold pow2
  by_cases hle : k ≤ 256
  · have hb : Nat.ble k 256 = true := Nat.ble_eq.mpr hle
    simp only [hb, ite_true]
  · have hb : Nat.ble k 256 = false := by
      cases h : Nat.ble k 256
      · rfl
      · exact absurd (Nat.ble_eq.mp h) hle
    simp only [hb, Bool.false_eq_true, ite_false]
    rw [ok_P256, ← Nat.pow_add, show 256 + (k - 256) = k by omega]

private theorem testBit_pow2_self {k : ℕ} (hk : k < 512) : (pow2 k).testBit k = true := by
  rw [pow2_eq hk, Nat.testBit_two_pow_self]

private theorem testBit_mul_two_pow_add (m a b : ℕ) :
    (m * 2 ^ b).testBit (a + b) = m.testBit a := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_add,
    Nat.mul_div_mul_right _ _ (Nat.pow_pos (by omega : 0 < 2))]

private theorem testBit_P511 : P511.testBit 511 = true := by
  have h : P511 = 2 ^ 256 * 2 ^ 255 := by rw [ok_P511, ok_P256]
  rw [h, show (511 : ℕ) = 256 + 255 by rfl, testBit_mul_two_pow_add, Nat.testBit_two_pow_self]

private theorem bitAt_eq_testBit {m k : ℕ} (hk : k < 512) : bitAt m k = m.testBit k := by
  unfold bitAt
  rw [pow2_eq hk]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  cases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl

private theorem subOf_sound {a b : ℕ} (h : subOf a b = true) {k : ℕ}
    (ha : a.testBit k = true) : b.testBit k = true := by
  have heq : a &&& b = a := by simpa [subOf] using h
  have h1 : (a &&& b).testBit k = a.testBit k := congrArg (fun n => n.testBit k) heq
  rw [Nat.testBit_land, ha, Bool.true_and] at h1
  exact h1

private theorem disj_of_land_eq_zero {a b : ℕ} (h : Nat.beq (a &&& b) 0 = true) {k : ℕ}
    (ha : a.testBit k = true) (hb : b.testBit k = true) : False := by
  have h0 : a &&& b = 0 := by simpa using h
  have h1 := congrArg (fun n => n.testBit k) h0
  simp [ha, hb] at h1

private theorem forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by
  cases n <;> rfl

private theorem allMaskAux_sound : ∀ (d base m : ℕ) (f : ℕ → Bool),
    d ≤ 9 → allMaskAux d base m f = true →
    ∀ i < 2 ^ d, m.testBit i = true → f (base + i) = true
  | 0, base, m, f, _, h, i, hi, hm => by
    have hi0 : i = 0 := by omega
    subst hi0
    have hm0 : m ≠ 0 := by intro h0; subst h0; simp at hm
    simp only [allMaskAux, beq_zero_eq_false hm0, Bool.false_eq_true, ite_false] at h
    simpa using h
  | d + 1, base, m, f, hd, h, i, hi, hm => by
    have hm0 : m ≠ 0 := by intro h0; subst h0; simp at hm
    have hlt512 : 2 ^ d < 512 := by
      have : 2 ^ d ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    simp only [allMaskAux, beq_zero_eq_false hm0, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
    rw [pow2_eq hlt512] at h
    by_cases hlt : i < 2 ^ d
    · have hmod : (m % 2 ^ (2 ^ d)).testBit i = true := by
        rw [Nat.testBit_mod_two_pow]; simp [hlt, hm]
      exact allMaskAux_sound d base (m % 2 ^ (2 ^ d)) f (by omega) h.1 i hlt hmod
    · have hsub : i - 2 ^ d < 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
        omega
      have hdiv : (m / 2 ^ (2 ^ d)).testBit (i - 2 ^ d) = true := by
        rw [Nat.testBit_div_two_pow]
        have : i - 2 ^ d + 2 ^ d = i := by omega
        rw [this]; exact hm
      have hres := allMaskAux_sound d (base + 2 ^ d) (m / 2 ^ (2 ^ d)) f (by omega) h.2 (i - 2 ^ d) hsub hdiv
      have heq : base + 2 ^ d + (i - 2 ^ d) = base + i := by omega
      rwa [heq] at hres

private theorem allMask_sound {m : ℕ} {f : ℕ → Bool} (h : allMask m f = true)
    {i : ℕ} (hi : i < 512) (hm : m.testBit i = true) : f i = true := by
  simpa using allMaskAux_sound 9 0 m f (le_refl 9) h i hi hm

private theorem orMaskAux_sound : ∀ (d base m : ℕ) (f : ℕ → ℕ),
    d ≤ 9 → ∀ i < 2 ^ d, m.testBit i = true →
    ∀ k, (f (base + i)).testBit k = true → (orMaskAux d base m f).testBit k = true
  | 0, base, m, f, _, i, hi, hm, k, hk => by
    have hi0 : i = 0 := by omega
    subst hi0
    have hm0 : m ≠ 0 := by intro h0; subst h0; simp at hm
    simp only [orMaskAux, beq_zero_eq_false hm0, Bool.false_eq_true, ite_false]
    simpa using hk
  | d + 1, base, m, f, hd, i, hi, hm, k, hk => by
    have hm0 : m ≠ 0 := by intro h0; subst h0; simp at hm
    have hlt512 : 2 ^ d < 512 := by
      have : 2 ^ d ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    simp only [orMaskAux, beq_zero_eq_false hm0, Bool.false_eq_true, ite_false]
    rw [pow2_eq hlt512, Nat.testBit_lor, Bool.or_eq_true]
    by_cases hlt : i < 2 ^ d
    · left
      have hmod : (m % 2 ^ (2 ^ d)).testBit i = true := by
        rw [Nat.testBit_mod_two_pow]; simp [hlt, hm]
      exact orMaskAux_sound d base (m % 2 ^ (2 ^ d)) f (by omega) i hlt hmod k hk
    · right
      have hsub : i - 2 ^ d < 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
        omega
      have hdiv : (m / 2 ^ (2 ^ d)).testBit (i - 2 ^ d) = true := by
        rw [Nat.testBit_div_two_pow]
        have : i - 2 ^ d + 2 ^ d = i := by omega
        rw [this]; exact hm
      have heq : base + 2 ^ d + (i - 2 ^ d) = base + i := by omega
      exact orMaskAux_sound d (base + 2 ^ d) (m / 2 ^ (2 ^ d)) f (by omega) (i - 2 ^ d) hsub hdiv k (heq.symm ▸ hk)

private theorem orMask_sound {m : ℕ} {f : ℕ → ℕ} {i k : ℕ} (hi : i < 512) (hm : m.testBit i = true)
    (hk : (f i).testBit k = true) : (orMask m f).testBit k = true := by
  unfold orMask
  exact orMaskAux_sound 9 0 m f (le_refl 9) i hi hm k (by simpa using hk)

private theorem testBit_sub_two_pow_of_true {x b : ℕ} (hx : x.testBit b = true) :
    2 ^ b ≤ x ∧ ∀ j, (x - 2 ^ b).testBit j = if j = b then false else x.testBit j := by
  set q := x / 2 ^ b
  set r := x % 2 ^ b
  have hodd : q % 2 = 1 := by
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod] at hx
    change ((q % 2) != 0) = true at hx
    cases Nat.mod_two_eq_zero_or_one q with
    | inl h => rw [h] at hx; cases hx
    | inr h => exact h
  have hpos : 1 ≤ q :=
    Nat.pos_of_ne_zero (fun hq0 => by rw [hq0] at hodd; cases hodd)
  have hx_eq : x = r + 2 ^ b * q := by
    have hdm : 2 ^ b * q + r = x := Nat.div_add_mod x (2 ^ b)
    omega
  have hle : 2 ^ b ≤ x := by
    have : 2 ^ b * 1 ≤ 2 ^ b * q := Nat.mul_le_mul_left _ hpos
    omega
  refine ⟨hle, fun j => ?_⟩
  have hsub_eq : x - 2 ^ b = r + 2 ^ b * (q - 1) := by
    have h1 : 2 ^ b * q = 2 ^ b + 2 ^ b * (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by omega, Nat.mul_add, Nat.mul_one]
    omega
  have hr_lt : r < 2 ^ b := Nat.mod_lt x (Nat.pow_pos (by omega))
  by_cases hjb : j = b
  · subst hjb
    simp only [ite_true]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hsub_eq]
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hr_lt, Nat.zero_add]
    have : (q - 1) % 2 = 0 := by omega
    simp [this]
  · simp only [hjb, ite_false]
    by_cases hlt : j < b
    · have hsub_mod : (x - 2 ^ b) % 2 ^ b = r := by
        rw [hsub_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
      have h1 : (x - 2 ^ b).testBit j = ((x - 2 ^ b) % 2 ^ b).testBit j := by
        rw [Nat.testBit_mod_two_pow]; simp [hlt]
      have h2 : x.testBit j = (x % 2 ^ b).testBit j := by
        rw [Nat.testBit_mod_two_pow]; simp [hlt]
      rw [h1, h2, hsub_mod]
    · have hgt : b < j := by omega
      obtain ⟨d, rfl⟩ : ∃ d, j = b + 1 + d := ⟨j - b - 1, by omega⟩
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [show b + 1 + d = b + (1 + d) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
          ← Nat.div_div_eq_div_mul]
      have hdiv1 : (x - 2 ^ b) / 2 ^ b = q - 1 := by
        rw [hsub_eq, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hr_lt, Nat.zero_add]
      have hdiv2 : x / 2 ^ b = q := rfl
      rw [hdiv1, hdiv2, Nat.pow_add, Nat.pow_one, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have hhalf : (q - 1) / 2 = q / 2 := by omega
      rw [hhalf]

private theorem subMaskAux_sound : ∀ (b free z : ℕ), b ≤ 9 → z < 512 →
    ∀ x, (∀ j ≥ b, x.testBit j = z.testBit j) →
      (∀ j < b, z.testBit j = true → x.testBit j = true) →
      (∀ j < b, x.testBit j = true → z.testBit j = false → free.testBit j = true) →
      (subMaskAux b free (pow2 z)).testBit x = true
  | 0, free, z, _, hz, x, hge, _, _ => by
    have hxz : x = z := Nat.eq_of_testBit_eq fun j => hge j (Nat.zero_le _)
    subst hxz
    exact testBit_pow2_self hz
  | b + 1, free, z, hb, hz, x, hge, hsub, hfree => by
    simp only [subMaskAux]
    by_cases hxb : x.testBit b = z.testBit b
    · have hih : (subMaskAux b free (pow2 z)).testBit x = true := by
        apply subMaskAux_sound b free z (by omega) hz x _ (fun j hj => hsub j (by omega)) (fun j hj => hfree j (by omega))
        intro j hj
        by_cases heq : j = b
        · subst heq; exact hxb
        · exact hge j (by omega)
      split_ifs
      · rw [Nat.testBit_lor, hih, Bool.true_or]
      · exact hih
    · have hzb : z.testBit b = false := by
        cases h1 : z.testBit b
        · rfl
        · exact absurd (hsub b (by omega) h1) (by rwa [h1] at hxb)
      have hxb_t : x.testBit b = true := by
        cases h1 : x.testBit b
        · exact absurd (h1.trans hzb.symm) hxb
        · rfl
      have hfb : free.testBit b = true := hfree b (by omega) hxb_t hzb
      have hbit_f : bitAt free b = true := by rw [bitAt_eq_testBit (by omega)]; exact hfb
      simp only [hbit_f, ite_true, Nat.testBit_lor, Bool.or_eq_true]
      right
      rcases testBit_sub_two_pow_of_true hxb_t with ⟨hle, hbits⟩
      set x' := x - 2 ^ b
      have hih : (subMaskAux b free (pow2 z)).testBit x' = true := by
        apply subMaskAux_sound b free z (by omega) hz x'
        · intro j hj
          rw [hbits j]
          by_cases hjb : j = b
          · subst hjb; simp [hzb]
          · simp [hjb, hge j (by omega)]
        · intro j hj hzj
          rw [hbits j]; simp [Nat.ne_of_lt hj, hsub j (by omega) hzj]
        · intro j hj hx'j hzj
          rw [hbits j] at hx'j; simp [Nat.ne_of_lt hj] at hx'j
          exact hfree j (by omega) hx'j hzj
      have hpow_lt : 2 ^ b < 512 := by
        have : 2 ^ b ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [pow2_eq hpow_lt, show x = x' + 2 ^ b by omega, testBit_mul_two_pow_add]
      exact hih

private theorem subMask_sound {z free x : ℕ} (hz : z < 512) (hx : x < 512)
    (hsub : ∀ j < 9, z.testBit j = true → x.testBit j = true)
    (hfree : ∀ j < 9, x.testBit j = true → z.testBit j = false → free.testBit j = true) :
    (subMask z free).testBit x = true := by
  apply subMaskAux_sound 9 free z (le_refl 9) hz x _ hsub hfree
  intro j hj
  rw [testBit_eq_false_of_lt512 hx hj, testBit_eq_false_of_lt512 hz hj]

private theorem testBit_pow_sub_one_sub : ∀ (n a j : ℕ), a < 2 ^ n →
    (2 ^ n - 1 - a).testBit j = (decide (j < n) && !a.testBit j)
  | 0, a, j, ha => by
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | n + 1, a, j, ha => by
    have hhalf : a / 2 < 2 ^ n := by
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hsplit : 2 ^ (n + 1) - 1 - a = (1 - a % 2) + 2 * (2 ^ n - 1 - a / 2) := by
      have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ n := Nat.pow_pos (by omega)
      omega
    cases j with
    | zero =>
      rw [hsplit, Nat.testBit_zero, Nat.testBit_zero]
      cases Nat.mod_two_eq_zero_or_one a with
      | inl h => simp [h]
      | inr h => simp [h]
    | succ k =>
      rw [hsplit, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : ((1 - a % 2) + 2 * (2 ^ n - 1 - a / 2)) / 2 = 2 ^ n - 1 - a / 2 := by
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
        have : (1 - a % 2) / 2 = 0 := by omega
        omega
      rw [hdiv, testBit_pow_sub_one_sub n (a / 2) k hhalf]
      simp

private theorem testBit_511_sub {a j : ℕ} (ha : a < 512) (hj : j < 9) :
    (511 - a).testBit j = !a.testBit j := by
  have h := testBit_pow_sub_one_sub 9 a j ha
  simpa [hj] using h

private theorem invStepOne_sound {x y z : ℕ} (hx : x < 512) (hy : y < 512) (hz : z < 512)
    (hop : x &&& y = z ∨ x ||| y = z) : (invStepOne y z).testBit x = true := by
  unfold invStepOne
  rw [Nat.testBit_lor, Bool.or_eq_true]
  rcases hop with hand | hor
  · left
    have hzcy : z &&& (511 - y) = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_land, Nat.zero_testBit]
      by_cases hj : j < 9
      · rw [testBit_511_sub hy hj, ← hand, Nat.testBit_land]
        cases x.testBit j <;> cases y.testBit j <;> rfl
      · have hzj : z.testBit j = false := testBit_eq_false_of_lt512 hz (by omega)
        simp [hzj]
    simp only [hzcy, Nat.beq_refl, ite_true]
    apply subMask_sound hz hx
    · intro j _ hzj
      rw [← hand, Nat.testBit_land] at hzj
      cases h : x.testBit j <;> simp [h] at hzj ⊢
    · intro j hj hxj hzj
      rw [testBit_511_sub hy hj]
      rw [← hand, Nat.testBit_land, hxj, Bool.true_and] at hzj
      simp [hzj]
  · right
    have hycz : y &&& (511 - z) = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_land, Nat.zero_testBit]
      by_cases hj : j < 9
      · rw [testBit_511_sub hz hj, ← hor, Nat.testBit_lor]
        cases x.testBit j <;> cases y.testBit j <;> rfl
      · have hyj : y.testBit j = false := testBit_eq_false_of_lt512 hy (by omega)
        simp [hyj]
    simp only [hycz, Nat.beq_refl, ite_true]
    apply subMask_sound (land_lt_512 hz) hx
    · intro j hj hzj
      rw [Nat.testBit_land, testBit_511_sub hy hj, Bool.and_eq_true] at hzj
      have hyf : y.testBit j = false := by cases h : y.testBit j <;> simp [h] at hzj ⊢
      have := hzj.1
      rw [← hor, Nat.testBit_lor, hyf, Bool.or_false] at this
      exact this
    · intro j hj hxj hzj
      rw [Nat.testBit_land, testBit_511_sub hy hj] at hzj
      have hzt : z.testBit j = true := by rw [← hor, Nat.testBit_lor, hxj, Bool.true_or]
      rw [hzt, Bool.true_and] at hzj
      cases h : y.testBit j <;> simp [h] at hzj ⊢

private theorem rel171_sound {x y : ℕ} (hx : x < 512)
    (hop : x &&& y = 171 ∨ x ||| y = 171) : REL171.testBit x = true := by
  rw [ok_REL171, Nat.testBit_lor, Bool.or_eq_true]
  rcases hop with hand | hor
  · left
    apply subMask_sound (by omega) hx
    · intro j _ h171
      rw [← hand, Nat.testBit_land] at h171
      cases h : x.testBit j <;> simp [h] at h171 ⊢
    · intro j hj _ h171
      have h340 : (340 : ℕ) = 511 - 171 := rfl
      rw [h340, testBit_511_sub (by omega) hj, h171]; rfl
  · right
    apply subMask_sound (by omega) hx
    · intro j _ h0; simp at h0
    · intro j _ hxj _
      rw [← hor, Nat.testBit_lor, hxj, Bool.true_or]

private theorem stepF0One_self {x : ℕ} (hx : x < 512) : (stepF0One x).testBit x = true := by
  unfold stepF0One
  simp only [Nat.testBit_lor, testBit_pow2_self hx, Bool.true_or, Bool.or_true]

private theorem stepF0One_sound {x y : ℕ} (hx : x < 512) (hy : baseSet y) :
    (stepF0One x).testBit (x &&& y) = true ∧ (stepF0One x).testBit (x ||| y) = true := by
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · constructor
    · rw [Nat.and_zero]; unfold stepF0One
      have h10 : (1 : ℕ).testBit 0 = true := rfl
      simp only [Nat.testBit_lor, h10, Bool.true_or]
    · rw [Nat.or_zero]; exact stepF0One_self hx
  · constructor
    · unfold stepF0One
      simp only [Nat.testBit_lor, testBit_pow2_self (land_lt_512 (y := 7) hx), Bool.true_or, Bool.or_true]
    · unfold stepF0One
      simp only [Nat.testBit_lor, testBit_pow2_self (lor_lt_512 hx (by omega : 7 < 512)), Bool.true_or, Bool.or_true]
  · constructor
    · unfold stepF0One
      simp only [Nat.testBit_lor, testBit_pow2_self (land_lt_512 (y := 56) hx), Bool.true_or, Bool.or_true]
    · unfold stepF0One
      simp only [Nat.testBit_lor, testBit_pow2_self (lor_lt_512 hx (by omega : 56 < 512)), Bool.true_or, Bool.or_true]
  · constructor
    · unfold stepF0One
      simp only [Nat.testBit_lor, testBit_pow2_self (land_lt_512 (y := 73) hx), Bool.true_or, Bool.or_true]
    · unfold stepF0One
      simp only [Nat.testBit_lor, testBit_pow2_self (lor_lt_512 hx (by omega : 73 < 512)), Bool.true_or, Bool.or_true]
  · constructor
    · unfold stepF0One
      simp only [Nat.testBit_lor, testBit_pow2_self (land_lt_512 (y := 146) hx), Bool.true_or, Bool.or_true]
    · unfold stepF0One
      simp only [Nat.testBit_lor, testBit_pow2_self (lor_lt_512 hx (by omega : 146 < 512)), Bool.true_or, Bool.or_true]
  · constructor
    · unfold stepF0One
      simp only [Nat.testBit_lor, testBit_pow2_self (land_lt_512 (y := 292) hx), Bool.true_or, Bool.or_true]
    · unfold stepF0One
      simp only [Nat.testBit_lor, testBit_pow2_self (lor_lt_512 hx (by omega : 292 < 512)), Bool.or_true]
  · constructor
    · unfold stepF0One
      simp only [Nat.testBit_lor, testBit_pow2_self (land_lt_512 (y := 448) hx), Bool.true_or, Bool.or_true]
    · unfold stepF0One
      simp only [Nat.testBit_lor, testBit_pow2_self (lor_lt_512 hx (by omega : 448 < 512)), Bool.true_or, Bool.or_true]
  · constructor
    · have h511 : x &&& 511 = x := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_land]
        by_cases hj : j < 9
        · have : (511 : ℕ).testBit j = true := by
            have := testBit_511_sub (a := 0) (by omega) hj; simpa using this
          rw [this, Bool.and_true]
        · have hxj : x.testBit j = false := testBit_eq_false_of_lt512 hx (by omega)
          simp [hxj]
      rw [h511]; exact stepF0One_self hx
    · have h511 : x ||| 511 = 511 := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_lor]
        by_cases hj : j < 9
        · have : (511 : ℕ).testBit j = true := by
            have := testBit_511_sub (a := 0) (by omega) hj; simpa using this
          rw [this, Bool.or_true]
        · have hxj : x.testBit j = false := testBit_eq_false_of_lt512 hx (by omega)
          simp [hxj]
      rw [h511]; unfold stepF0One
      simp only [Nat.testBit_lor, testBit_P511, Bool.true_or, Bool.or_true]

private theorem foldl_lor_testBit : ∀ (ly : List ℕ) (acc : ℕ) (f : ℕ → ℕ) (k : ℕ),
    (acc.testBit k = true ∨ ∃ y ∈ ly, (f y).testBit k = true) →
    (ly.foldl (fun a y => a ||| f y) acc).testBit k = true
  | [], acc, _, k, h => by
    rcases h with h | ⟨_, h, _⟩
    · exact h
    · cases h
  | y0 :: ys, acc, f, k, h => by
    apply foldl_lor_testBit ys (acc ||| f y0) f k
    rcases h with h | ⟨y, hy, hfy⟩
    · left; rw [Nat.testBit_lor, h, Bool.true_or]
    · simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · left; rw [Nat.testBit_lor, hfy, Bool.or_true]
      · right; exact ⟨y, hy, hfy⟩

private theorem invMaskL_sound {ly : List ℕ} {mz x y z : ℕ}
    (hx : x < 512) (hy : y < 512) (hz : z < 512)
    (hyl : y ∈ ly) (hmz : mz.testBit z = true)
    (hop : x &&& y = z ∨ x ||| y = z) : (invMaskL ly mz).testBit x = true := by
  unfold invMaskL
  apply orMask_sound hz hmz
  apply foldl_lor_testBit ly 0 (fun y => invStepOne y z) x
  right; exact ⟨y, hyl, invStepOne_sound hx hy hz hop⟩

private theorem invMask_sound {my mz x y z : ℕ}
    (hx : x < 512) (hy : y < 512) (hz : z < 512)
    (hmy : my.testBit y = true) (hmz : mz.testBit z = true)
    (hop : x &&& y = z ∨ x ||| y = z) : (invMask my mz).testBit x = true := by
  unfold invMask
  apply orMask_sound hz hmz
  exact orMask_sound hy hmy (invStepOne_sound hx hy hz hop)

private theorem checkClosureF_sound {ma mb dst a b : ℕ}
    (hc : checkClosureF ma mb dst = true)
    (ha : a < 512) (hb : b < 512) (hma : ma.testBit a = true) (hmb : mb.testBit b = true) :
    dst.testBit (a &&& b) = true ∧ dst.testBit (a ||| b) = true := by
  have h1 := allMask_sound hc ha hma
  have h2 := allMask_sound h1 hb hmb
  simp only [Bool.and_eq_true] at h2
  rw [bitAt_eq_testBit (land_lt_512 ha), bitAt_eq_testBit (lor_lt_512 ha hb)] at h2
  exact h2

private theorem checkStepB_sound {my mz dst x y z : ℕ}
    (hc : checkStepB my mz dst = true)
    (hx : x < 512) (hy : y < 512) (hz : z < 512)
    (hmy : my.testBit y = true) (hmz : mz.testBit z = true)
    (hop : x &&& y = z ∨ x ||| y = z) : dst.testBit x = true := by
  have h1 := allMask_sound hc hy hmy
  have h2 := allMask_sound h1 hz hmz
  exact subOf_sound h2 (invStepOne_sound hx hy hz hop)

private theorem checkOpMiss_sound {mx my dst x y : ℕ}
    (hc : checkOpMiss mx my dst = true)
    (hx : x < 512) (hy : y < 512) (hmx : mx.testBit x = true) (hmy : my.testBit y = true) :
    dst.testBit (x &&& y) = false ∧ dst.testBit (x ||| y) = false := by
  have h1 := allMask_sound hc hx hmx
  have h2 := allMask_sound h1 hy hmy
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
  rw [bitAt_eq_testBit (land_lt_512 hx), bitAt_eq_testBit (lor_lt_512 hx hy)] at h2
  exact h2

/-! ### Soundness of FM and BM Layers -/

private theorem FM_mono {i j x : ℕ} (hij : i ≤ j) (hj : j ≤ 3) (h : (FM i).testBit x = true) :
    (FM j).testBit x = true := by
  have hf := ok_F
  simp only [checkAllF, Bool.and_eq_true] at hf
  have h01 : FM0.testBit x = true → FM1.testBit x = true := subOf_sound hf.1.1.1.1.1.1
  have h12 : FM1.testBit x = true → FM2.testBit x = true := subOf_sound hf.1.1.1.1.1.2
  have h23 : FM2.testBit x = true → FM3.testBit x = true := subOf_sound hf.1.1.1.1.2
  have hi : i ≤ 3 := by omega
  interval_cases i <;> interval_cases j
  · exact h
  · exact h01 h
  · exact h12 (h01 h)
  · exact h23 (h12 (h01 h))
  · exact h
  · exact h12 h
  · exact h23 (h12 h)
  · exact h
  · exact h23 h
  · exact h

private theorem BM_mono {i j x : ℕ} (hij : i ≤ j) (hj : j ≤ 4) (h : (BM i).testBit x = true) :
    (BM j).testBit x = true := by
  have hb := ok_B
  simp only [checkAllB, Bool.and_eq_true] at hb
  have h01 : BM0.testBit x = true → BM1.testBit x = true := subOf_sound hb.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h12 : BM1.testBit x = true → BM2.testBit x = true := subOf_sound hb.1.1.1.1.1.1.1.1.1.1.1.1.2
  have h23 : BM2.testBit x = true → BM3.testBit x = true := subOf_sound hb.1.1.1.1.1.1.1.1.1.1.1.2
  have h34 : BM3.testBit x = true → BM4.testBit x = true := subOf_sound hb.1.1.1.1.1.1.1.1.1.1.2
  have hi : i ≤ 4 := by omega
  interval_cases i <;> interval_cases j
  · exact h
  · exact h01 h
  · exact h12 (h01 h)
  · exact h23 (h12 (h01 h))
  · exact h34 (h23 (h12 (h01 h)))
  · exact h
  · exact h12 h
  · exact h23 (h12 h)
  · exact h34 (h23 (h12 h))
  · exact h
  · exact h23 h
  · exact h34 (h23 h)
  · exact h
  · exact h34 h
  · exact h

private theorem FM0_base {x : ℕ} (h : baseSet x) : FM0.testBit x = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [← bitAt_eq_testBit (by omega)]; rfl

private theorem FM0_complete {x : ℕ} (hx : x < 512) (h : FM0.testBit x = true) : baseSet x := by
  have h1 := allMask_sound ok_FM0_mem hx h
  simp only [FL0, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at h1
  unfold baseSet
  omega

private theorem FM_sound {k x : ℕ} (h : InF k x) (hk : k ≤ 3) : (FM k).testBit x = true := by
  have hf := ok_F
  simp only [checkAllF, Bool.and_eq_true] at hf
  have hc00 := hf.1.1.1.2
  have hc01 := hf.1.1.2
  have hc02 := hf.1.2
  have hc11 := hf.2
  induction h with
  | base hb => exact FM_mono (Nat.zero_le _) hk (FM0_base hb)
  | and hij hx hy ihx ihy =>
    rename_i k i j x y
    have hxi : (FM i).testBit x = true := ihx (by omega)
    have hyj : (FM j).testBit y = true := ihy (by omega)
    have hxl : x < 512 := InF_lt hx
    have hyl : y < 512 := InF_lt hy
    have hstep : (FM (i + j + 1)).testBit (x &&& y) = true := by
      match i, j with
      | 0, 0 => exact (checkClosureF_sound hc00 hxl hyl hxi hyj).1
      | 0, 1 => exact (checkClosureF_sound hc01 hxl hyl hxi hyj).1
      | 0, 2 => exact (checkClosureF_sound hc02 hxl hyl hxi hyj).1
      | 1, 0 => rw [Nat.land_comm]; exact (checkClosureF_sound hc01 hyl hxl hyj hxi).1
      | 1, 1 => exact (checkClosureF_sound hc11 hxl hyl hxi hyj).1
      | 2, 0 => rw [Nat.land_comm]; exact (checkClosureF_sound hc02 hyl hxl hyj hxi).1
      | _ + 3, _ | _, _ + 3 | _ + 2, _ + 1 | _ + 1, _ + 2 => omega
    exact FM_mono hij hk hstep
  | or hij hx hy ihx ihy =>
    rename_i k i j x y
    have hxi : (FM i).testBit x = true := ihx (by omega)
    have hyj : (FM j).testBit y = true := ihy (by omega)
    have hxl : x < 512 := InF_lt hx
    have hyl : y < 512 := InF_lt hy
    have hstep : (FM (i + j + 1)).testBit (x ||| y) = true := by
      match i, j with
      | 0, 0 => exact (checkClosureF_sound hc00 hxl hyl hxi hyj).2
      | 0, 1 => exact (checkClosureF_sound hc01 hxl hyl hxi hyj).2
      | 0, 2 => exact (checkClosureF_sound hc02 hxl hyl hxi hyj).2
      | 1, 0 => rw [Nat.lor_comm]; exact (checkClosureF_sound hc01 hyl hxl hyj hxi).2
      | 1, 1 => exact (checkClosureF_sound hc11 hxl hyl hxi hyj).2
      | 2, 0 => rw [Nat.lor_comm]; exact (checkClosureF_sound hc02 hyl hxl hyj hxi).2
      | _ + 3, _ | _, _ + 3 | _ + 2, _ + 1 | _ + 1, _ + 2 => omega
    exact FM_mono hij hk hstep

private theorem BM_sound {c x : ℕ} (h : InB c x) (hc : c ≤ 4) (hx : x < 512) :
    (BM c).testBit x = true := by
  have hb := ok_B
  simp only [checkAllB, Bool.and_eq_true] at hb
  have ht0 : BM0.testBit 171 = true := by
    rw [← bitAt_eq_testBit (by omega)]; exact hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hs00 := hb.1.1.1.1.1.1.1.1.1.2
  have hs01 := hb.1.1.1.1.1.1.1.1.2
  have hs10 := hb.1.1.1.1.1.1.1.2
  have hs02 := hb.1.1.1.1.1.1.2
  have hs11 := hb.1.1.1.1.1.2
  have hs20 := hb.1.1.1.1.2
  have hs03 := hb.1.1.1.2
  have hs12 := hb.1.1.2
  have hs21 := hb.1.2
  have hs30 := hb.2
  induction h with
  | target => exact BM_mono (Nat.zero_le _) hc ht0
  | and hij hy hz heq ihz =>
    rename_i c i j x y z
    have hyl : y < 512 := InF_lt hy
    have hzl : z < 512 := by rw [← heq]; exact land_lt_512 hx
    have hfi : (FM i).testBit y = true := FM_sound hy (by omega)
    have hbj : (BM j).testBit z = true := ihz (by omega) hzl
    have hstep : (BM (i + j + 1)).testBit x = true := by
      match i, j with
      | 0, 0 => exact checkStepB_sound hs00 hx hyl hzl hfi hbj (Or.inl heq)
      | 0, 1 => exact checkStepB_sound hs01 hx hyl hzl hfi hbj (Or.inl heq)
      | 0, 2 => exact checkStepB_sound hs02 hx hyl hzl hfi hbj (Or.inl heq)
      | 0, 3 => exact checkStepB_sound hs03 hx hyl hzl hfi hbj (Or.inl heq)
      | 1, 0 => exact checkStepB_sound hs10 hx hyl hzl hfi hbj (Or.inl heq)
      | 1, 1 => exact checkStepB_sound hs11 hx hyl hzl hfi hbj (Or.inl heq)
      | 1, 2 => exact checkStepB_sound hs12 hx hyl hzl hfi hbj (Or.inl heq)
      | 2, 0 => exact checkStepB_sound hs20 hx hyl hzl hfi hbj (Or.inl heq)
      | 2, 1 => exact checkStepB_sound hs21 hx hyl hzl hfi hbj (Or.inl heq)
      | 3, 0 => exact checkStepB_sound hs30 hx hyl hzl hfi hbj (Or.inl heq)
      | _ + 4, _ | _, _ + 4 | _ + 3, _ + 1 | _ + 2, _ + 2 | _ + 1, _ + 3 => omega
    exact BM_mono hij hc hstep
  | or hij hy hz heq ihz =>
    rename_i c i j x y z
    have hyl : y < 512 := InF_lt hy
    have hzl : z < 512 := by rw [← heq]; exact lor_lt_512 hx hyl
    have hfi : (FM i).testBit y = true := FM_sound hy (by omega)
    have hbj : (BM j).testBit z = true := ihz (by omega) hzl
    have hstep : (BM (i + j + 1)).testBit x = true := by
      match i, j with
      | 0, 0 => exact checkStepB_sound hs00 hx hyl hzl hfi hbj (Or.inr heq)
      | 0, 1 => exact checkStepB_sound hs01 hx hyl hzl hfi hbj (Or.inr heq)
      | 0, 2 => exact checkStepB_sound hs02 hx hyl hzl hfi hbj (Or.inr heq)
      | 0, 3 => exact checkStepB_sound hs03 hx hyl hzl hfi hbj (Or.inr heq)
      | 1, 0 => exact checkStepB_sound hs10 hx hyl hzl hfi hbj (Or.inr heq)
      | 1, 1 => exact checkStepB_sound hs11 hx hyl hzl hfi hbj (Or.inr heq)
      | 1, 2 => exact checkStepB_sound hs12 hx hyl hzl hfi hbj (Or.inr heq)
      | 2, 0 => exact checkStepB_sound hs20 hx hyl hzl hfi hbj (Or.inr heq)
      | 2, 1 => exact checkStepB_sound hs21 hx hyl hzl hfi hbj (Or.inr heq)
      | 3, 0 => exact checkStepB_sound hs30 hx hyl hzl hfi hbj (Or.inr heq)
      | _ + 4, _ | _, _ + 4 | _ + 3, _ + 1 | _ + 2, _ + 2 | _ + 1, _ + 3 => omega
    exact BM_mono hij hc hstep

private theorem BM1_only_171 {z : ℕ} (hz : z < 512) (h : InB 1 z) : z = 171 := by
  have hb := BM_sound h (by omega) hz
  change BM1.testBit z = true at hb
  rw [ok_BM1, Nat.testBit_two_pow] at hb
  exact (by simpa using hb : 171 = z).symm

private theorem BL2_complete {z : ℕ} (hz : z < 512) (h : InB 2 z) : z ∈ BL2 := by
  have hb := BM_sound h (by omega) hz
  have h1 := allMask_sound ok_BL2_mem hz hb
  simp only [List.any_eq_true, Nat.beq_eq] at h1
  rcases h1 with ⟨w, hw, rfl⟩; exact hw

private theorem BL3_complete {z : ℕ} (hz : z < 512) (h : InB 3 z) : z ∈ BL3 := by
  have hb := BM_sound h (by omega) hz
  have h1 := allMask_sound ok_BL3_mem hz hb
  simp only [List.any_eq_true, Nat.beq_eq] at h1
  rcases h1 with ⟨w, hw, rfl⟩; exact hw

private theorem FL0_complete {y : ℕ} (h : baseSet y) : y ∈ FL0 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [FL0]

/-! ### Case A Refutation via Centroid Lemma -/

private theorem centroid_F {k z : ℕ} (h : InF k z) :
    ∀ c, k + c ≤ 6 → 3 ≤ k → InB c z →
    (∃ x, InF 3 x ∧ InB 3 x) ∨ (∃ x, InF 2 x ∧ InB 4 x) := by
  induction h with
  | base hb =>
    intro c hkc hk3 hbc
    right; exact ⟨_, InF.base hb, InB_mono (by omega) hbc⟩
  | and hij hx hy ihx ihy =>
    rename_i k i j x y
    intro c hkc hk3 hbc
    by_cases hi3 : 3 ≤ i
    · exact ihx (c + j + 1) (by omega) hi3 (InB.and (by omega) hy hbc rfl)
    · by_cases hj3 : 3 ≤ j
      · exact ihy (c + i + 1) (by omega) hj3 (InB.and (by omega) hx hbc (Nat.land_comm _ _))
      · by_cases hi2 : i = 2
        · subst hi2
          right; exact ⟨x, hx, InB.and (by omega) hy hbc rfl⟩
        · by_cases hj2 : j = 2
          · subst hj2
            right; exact ⟨y, hy, InB.and (by omega) hx hbc (Nat.land_comm _ _)⟩
          · left; exact ⟨x &&& y, InF.and (by omega) hx hy, InB_mono (by omega) hbc⟩
  | or hij hx hy ihx ihy =>
    rename_i k i j x y
    intro c hkc hk3 hbc
    by_cases hi3 : 3 ≤ i
    · exact ihx (c + j + 1) (by omega) hi3 (InB.or (by omega) hy hbc rfl)
    · by_cases hj3 : 3 ≤ j
      · exact ihy (c + i + 1) (by omega) hj3 (InB.or (by omega) hx hbc (Nat.lor_comm _ _))
      · by_cases hi2 : i = 2
        · subst hi2
          right; exact ⟨x, hx, InB.or (by omega) hy hbc rfl⟩
        · by_cases hj2 : j = 2
          · subst hj2
            right; exact ⟨y, hy, InB.or (by omega) hx hbc (Nat.lor_comm _ _)⟩
          · left; exact ⟨x ||| y, InF.or (by omega) hx hy, InB_mono (by omega) hbc⟩

theorem not_InF6 : ¬ InF 6 171 := by
  intro h
  have ha := ok_A
  simp only [checkDisjA, Bool.and_eq_true] at ha
  rcases centroid_F h 0 (by omega) (by omega) InB.target with ⟨x, hF3, hB3⟩ | ⟨x, hF2, hB4⟩
  · exact disj_of_land_eq_zero ha.1 (FM_sound hF3 (by omega)) (BM_sound hB3 (by omega) (InF_lt hF3))
  · exact disj_of_land_eq_zero ha.2 (FM_sound hF2 (by omega)) (BM_sound hB4 (by omega) (InF_lt hF2))

/-! ### Case B Refutation -/

private theorem InR1_zero {v x : ℕ} (h : InR1 v 0 x) : x = v := by
  cases h with
  | var => rfl
  | and hij _ _ => omega
  | or hij _ _ => omega

private theorem InR1_to_InF {v k x : ℕ} (hv0 : InF 0 v) (h : InR1 v k x) : InF k x := by
  induction h with
  | var => exact InF_mono (Nat.zero_le _) hv0
  | and hij _ hy ih => exact InF.and hij ih hy
  | or hij _ hy ih => exact InF.or hij ih hy

private theorem InB_to_InF {c x : ℕ} (hB : InB c x) :
    ∀ {k : ℕ}, InF k x → InF (k + c) 171 := by
  induction hB with
  | target => intro k hF; exact InF_mono (by omega) hF
  | and hij hy hz heq ih =>
    rename_i c i j x y z
    intro k hF
    exact InF_mono (by omega) (ih (k := k + i + 1) (heq ▸ InF.and (by omega) hF hy))
  | or hij hy hz heq ih =>
    rename_i c i j x y z
    intro k hF
    exact InF_mono (by omega) (ih (k := k + i + 1) (heq ▸ InF.or (by omega) hF hy))

private theorem InR1_1_sound {v x : ℕ} (hv : v < 512) (h : InR1 v 1 x) :
    (stepF0One v).testBit x = true := by
  cases h with
  | var => exact stepF0One_self hv
  | and hij hx1 hy =>
    rename_i i j x1 y
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    rw [InR1_zero hx1]
    exact (stepF0One_sound hv (FM0_complete (InF_lt hy) (FM_sound hy (by omega)))).1
  | or hij hx1 hy =>
    rename_i i j x1 y
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    rw [InR1_zero hx1]
    exact (stepF0One_sound hv (FM0_complete (InF_lt hy) (FM_sound hy (by omega)))).2

private theorem InR1_2_sound {v x : ℕ} (hv : v < 512) (h : InR1 v 2 x) :
    (r2Mask v (stepF0One v)).testBit x = true := by
  unfold r2Mask
  cases h with
  | var =>
    rw [Nat.testBit_lor, Nat.testBit_lor, stepF0One_self hv]; simp
  | and hij hx1 hy =>
    rename_i i j x1 y
    by_cases hi0 : i = 0
    · subst hi0
      rw [InR1_zero hx1, Nat.testBit_lor, Bool.or_eq_true]
      right
      apply orMask_sound (InF_lt hy) (FM_mono (by omega : j ≤ 1) (by omega) (FM_sound hy (by omega)))
      rw [Nat.testBit_lor, testBit_pow2_self (land_lt_512 hv), Bool.true_or]
    · have hi1 : i = 1 := by omega
      have hj0 : j = 0 := by omega
      subst hi1; subst hj0
      rw [Nat.testBit_lor, Nat.testBit_lor, Bool.or_eq_true, Bool.or_eq_true]
      left; right
      have hx1_lt : x1 < 512 := InR1_lt hv hx1
      apply orMask_sound hx1_lt (InR1_1_sound hv hx1)
      exact (stepF0One_sound hx1_lt (FM0_complete (InF_lt hy) (FM_sound hy (by omega)))).1
  | or hij hx1 hy =>
    rename_i i j x1 y
    by_cases hi0 : i = 0
    · subst hi0
      rw [InR1_zero hx1, Nat.testBit_lor, Bool.or_eq_true]
      right
      apply orMask_sound (InF_lt hy) (FM_mono (by omega : j ≤ 1) (by omega) (FM_sound hy (by omega)))
      rw [Nat.testBit_lor, testBit_pow2_self (lor_lt_512 hv (InF_lt hy)), Bool.or_true]
    · have hi1 : i = 1 := by omega
      have hj0 : j = 0 := by omega
      subst hi1; subst hj0
      rw [Nat.testBit_lor, Nat.testBit_lor, Bool.or_eq_true, Bool.or_eq_true]
      left; right
      have hx1_lt : x1 < 512 := InR1_lt hv hx1
      apply orMask_sound hx1_lt (InR1_1_sound hv hx1)
      exact (stepF0One_sound hx1_lt (FM0_complete (InF_lt hy) (FM_sound hy (by omega)))).2

private theorem land_absorb_land (a b : ℕ) : a &&& (a &&& b) = a &&& b := by
  apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_land]
  cases a.testBit j <;> cases b.testBit j <;> rfl

private theorem land_absorb_lor (a b : ℕ) : a &&& (a ||| b) = a := by
  apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit j <;> cases b.testBit j <;> rfl

private theorem lor_absorb_land (a b : ℕ) : a ||| (a &&& b) = a := by
  apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit j <;> cases b.testBit j <;> rfl

private theorem lor_absorb_lor (a b : ℕ) : a ||| (a ||| b) = a ||| b := by
  apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_lor]
  cases a.testBit j <;> cases b.testBit j <;> rfl

private theorem land_self_eq (a : ℕ) : a &&& a = a := by
  apply Nat.eq_of_testBit_eq; intro j; simp

private theorem lor_self_eq (a : ℕ) : a ||| a = a := by
  apply Nat.eq_of_testBit_eq; intro j; simp

private theorem testBit_ne_zero {m k : ℕ} (h : m.testBit k = true) : m ≠ 0 := by
  intro h0; subst h0; simp at h

private theorem refute_S3 {v a b c x y h0 : ℕ} (hv : v < 512)
    (hchk : checkS3v v = true) (hab : a ≤ b) (hsum : a + b + c ≤ 2)
    (hx : InR1 v a x) (hy : InR1 v b y) (hop : h0 = x &&& y ∨ h0 = x ||| y) (hBc : InB c h0) :
    False := by
  simp only [checkS3v, forceNat_eq, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨⟨⟨hBM2, hp0r1⟩, hr1r1⟩, hp0r2⟩
  set r1m := stepF0One v
  set p0 := invStepOne v 171
  have hxl : x < 512 := InR1_lt hv hx
  have hyl : y < 512 := InR1_lt hv hy
  have hh0l : h0 < 512 := by rcases hop with rfl | rfl; exact land_lt_512 hxl; exact lor_lt_512 hxl hyl
  by_cases hb0 : b = 0
  · have ha0 : a = 0 := by omega
    subst ha0; subst hb0
    rw [InR1_zero hx, InR1_zero hy] at hop
    have hh0v : h0 = v := by rcases hop with rfl | rfl; exact land_self_eq v; exact lor_self_eq v
    rw [hh0v] at hBc
    have hbm := BM_sound (InB_mono (by omega : c ≤ 2) hBc) (by omega) hv
    rw [bitAt_eq_testBit hv] at hBM2
    change BM2.testBit v = true at hbm
    rw [hBM2] at hbm; cases hbm
  · by_cases ha0 : a = 0
    · subst ha0
      rw [InR1_zero hx] at hop
      have hh0_171 : h0 = 171 := BM1_only_171 hh0l (InB_mono (by omega : c ≤ 1) hBc)
      have hop' : y &&& v = 171 ∨ y ||| v = 171 := by
        rcases hop with h | h
        · left; rw [Nat.land_comm, ← h, hh0_171]
        · right; rw [Nat.lor_comm, ← h, hh0_171]
      have hyp0 : p0.testBit y = true := invStepOne_sound hyl hv (by omega) hop'
      by_cases hb1 : b = 1
      · subst hb1
        exact disj_of_land_eq_zero hp0r1 hyp0 (InR1_1_sound hv hy)
      · have hb2 : b = 2 := by omega
        subst hb2
        have hp0ne : p0 ≠ 0 := testBit_ne_zero hyp0
        simp only [beq_zero_eq_false hp0ne, Bool.false_eq_true, ite_false] at hp0r2
        exact disj_of_land_eq_zero hp0r2 hyp0 (InR1_2_sound hv hy)
    · have ha1 : a = 1 := by omega
      have hb1 : b = 1 := by omega
      subst ha1; subst hb1
      have hh0_171 : h0 = 171 := BM1_only_171 hh0l (InB_mono (by omega : c ≤ 1) hBc)
      have hop1 : x &&& y = 171 ∨ x ||| y = 171 := by rcases hop with h | h <;> simp [← h, hh0_171]
      have hxr1 : r1m.testBit x = true := InR1_1_sound hv hx
      have hxrel : (r1m &&& REL171).testBit x = true := by
        rw [Nat.testBit_land, hxr1, rel171_sound hxl hop1]; rfl
      have hdisj := allMask_sound hr1r1 hxl hxrel
      have hop' : y &&& x = 171 ∨ y ||| x = 171 := by
        rcases hop1 with h | h
        · left; rw [Nat.land_comm, h]
        · right; rw [Nat.lor_comm, h]
      exact disj_of_land_eq_zero hdisj (invStepOne_sound hyl hxl (by omega) hop') (InR1_1_sound hv hy)

private theorem refute_S2 {v a b c x y h0 : ℕ} (hv : v < 512)
    (hchk : checkS2v v = true) (hab : a ≤ b) (hsum : a + b + c ≤ 3)
    (hx : InR1 v a x) (hy : InR1 v b y) (hop : h0 = x &&& y ∨ h0 = x ||| y) (hBc : InB c h0) :
    False := by
  simp only [checkS2v, forceNat_eq, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨⟨⟨hBM3, hBL2⟩, hr1r1⟩, hneed⟩
  set r1m := stepF0One v
  set r2m := r2Mask v r1m
  set p0 := invStepOne v 171
  set needR2 := p0 ||| orMask (r1m &&& REL171) (fun x => invStepOne x 171)
  have hxl : x < 512 := InR1_lt hv hx
  have hyl : y < 512 := InR1_lt hv hy
  have hh0l : h0 < 512 := by rcases hop with rfl | rfl; exact land_lt_512 hxl; exact lor_lt_512 hxl hyl
  by_cases hb0 : b = 0
  · have ha0 : a = 0 := by omega
    subst ha0; subst hb0
    rw [InR1_zero hx, InR1_zero hy] at hop
    have hh0v : h0 = v := by rcases hop with rfl | rfl; exact land_self_eq v; exact lor_self_eq v
    rw [hh0v] at hBc
    have hbm := BM_sound (InB_mono (by omega : c ≤ 3) hBc) (by omega) hv
    rw [bitAt_eq_testBit hv] at hBM3
    change BM3.testBit v = true at hbm
    rw [hBM3] at hbm; cases hbm
  · by_cases ha0 : a = 0
    · subst ha0
      rw [InR1_zero hx] at hop
      by_cases hb1 : b = 1
      · subst hb1
        have hzmem : h0 ∈ BL2 := BL2_complete hh0l (InB_mono (by omega : c ≤ 2) hBc)
        have hdisj := List.all_eq_true.mp hBL2 h0 hzmem
        have hop' : y &&& v = h0 ∨ y ||| v = h0 := by
          rcases hop with rfl | rfl
          · left; exact Nat.land_comm _ _
          · right; exact Nat.lor_comm _ _
        exact disj_of_land_eq_zero hdisj (invStepOne_sound hyl hv hh0l hop') (InR1_1_sound hv hy)
      · have hh0_171 : h0 = 171 := BM1_only_171 hh0l (InB_mono (by omega : c ≤ 1) hBc)
        have hop' : y &&& v = 171 ∨ y ||| v = 171 := by
          rcases hop with h | h
          · left; rw [Nat.land_comm, ← h, hh0_171]
          · right; rw [Nat.lor_comm, ← h, hh0_171]
        have hyp0 : p0.testBit y = true := invStepOne_sound hyl hv (by omega) hop'
        have hyneed : needR2.testBit y = true := by rw [Nat.testBit_lor, hyp0, Bool.true_or]
        have hneed_ne : needR2 ≠ 0 := testBit_ne_zero hyneed
        simp only [beq_zero_eq_false hneed_ne, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hneed
        by_cases hb2 : b = 2
        · subst hb2
          exact disj_of_land_eq_zero hneed.1 hyneed (InR1_2_sound hv hy)
        · have hb3 : b = 3 := by omega
          subst hb3
          have hp0ne : p0 ≠ 0 := testBit_ne_zero hyp0
          have hp0chk := hneed.2
          simp only [beq_zero_eq_false hp0ne, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hp0chk
          cases hy with
          | var =>
            exact disj_of_land_eq_zero hneed.1 hyneed (InR1_2_sound hv InR1.var)
          | and hij hy1 hw =>
            rename_i i j y1 w
            have hy1l : y1 < 512 := InR1_lt hv hy1
            have hwl : w < 512 := InF_lt hw
            by_cases hi2 : i = 2
            · subst hi2
              have hj0 : j = 0 := by omega
              subst hj0
              have hwfl : w ∈ FL0 := FL0_complete (FM0_complete hwl (FM_sound hw (by omega)))
              have hy1p : (invMaskL FL0 p0).testBit y1 = true :=
                invMaskL_sound hy1l hwl hyl hwfl hyp0 (Or.inl rfl)
              exact disj_of_land_eq_zero hp0chk.1.1 (InR1_2_sound hv hy1) hy1p
            · by_cases hi1 : i = 1
              · subst hi1
                have hmiss := checkOpMiss_sound hp0chk.1.2 hy1l hwl (InR1_1_sound hv hy1) (FM_mono (by omega : j ≤ 1) (by omega) (FM_sound hw (by omega)))
                rw [hmiss.1] at hyp0; cases hyp0
              · have hi0 : i = 0 := by omega
                subst hi0
                rw [InR1_zero hy1] at hyp0
                have hmiss := allMask_sound hp0chk.2 hwl (FM_mono (by omega : j ≤ 2) (by omega) (FM_sound hw (by omega)))
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmiss
                rw [bitAt_eq_testBit (land_lt_512 hv)] at hmiss
                rw [hmiss.1] at hyp0; cases hyp0
          | or hij hy1 hw =>
            rename_i i j y1 w
            have hy1l : y1 < 512 := InR1_lt hv hy1
            have hwl : w < 512 := InF_lt hw
            by_cases hi2 : i = 2
            · subst hi2
              have hj0 : j = 0 := by omega
              subst hj0
              have hwfl : w ∈ FL0 := FL0_complete (FM0_complete hwl (FM_sound hw (by omega)))
              have hy1p : (invMaskL FL0 p0).testBit y1 = true :=
                invMaskL_sound hy1l hwl hyl hwfl hyp0 (Or.inr rfl)
              exact disj_of_land_eq_zero hp0chk.1.1 (InR1_2_sound hv hy1) hy1p
            · by_cases hi1 : i = 1
              · subst hi1
                have hmiss := checkOpMiss_sound hp0chk.1.2 hy1l hwl (InR1_1_sound hv hy1) (FM_mono (by omega : j ≤ 1) (by omega) (FM_sound hw (by omega)))
                rw [hmiss.2] at hyp0; cases hyp0
              · have hi0 : i = 0 := by omega
                subst hi0
                rw [InR1_zero hy1] at hyp0
                have hmiss := allMask_sound hp0chk.2 hwl (FM_mono (by omega : j ≤ 2) (by omega) (FM_sound hw (by omega)))
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmiss
                rw [bitAt_eq_testBit (lor_lt_512 hv hwl)] at hmiss
                rw [hmiss.2] at hyp0; cases hyp0
    · have ha1 : a = 1 := by omega
      subst ha1
      have hh0_171 : h0 = 171 := BM1_only_171 hh0l (InB_mono (by omega : c ≤ 1) hBc)
      have hop1 : x &&& y = 171 ∨ x ||| y = 171 := by rcases hop with h | h <;> simp [← h, hh0_171]
      have hxr1 : r1m.testBit x = true := InR1_1_sound hv hx
      have hxrel : (r1m &&& REL171).testBit x = true := by
        rw [Nat.testBit_land, hxr1, rel171_sound hxl hop1]; rfl
      have hop' : y &&& x = 171 ∨ y ||| x = 171 := by
        rcases hop1 with h | h
        · left; rw [Nat.land_comm, h]
        · right; rw [Nat.lor_comm, h]
      have hyinv : (invStepOne x 171).testBit y = true := invStepOne_sound hyl hxl (by omega) hop'
      by_cases hb1 : b = 1
      · subst hb1
        exact disj_of_land_eq_zero (allMask_sound hr1r1 hxl hxrel) hyinv (InR1_1_sound hv hy)
      · have hb2 : b = 2 := by omega
        subst hb2
        have hyneed : needR2.testBit y = true := by
          rw [Nat.testBit_lor, Bool.or_eq_true]
          right; exact orMask_sound hxl hxrel hyinv
        have hneed_ne : needR2 ≠ 0 := testBit_ne_zero hyneed
        simp only [beq_zero_eq_false hneed_ne, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hneed
        exact disj_of_land_eq_zero hneed.1 hyneed (InR1_2_sound hv hy)

private theorem refute_S1 {v a b c x y h0 : ℕ} (hv : v < 512)
    (hchk : checkS1v v = true) (hab : a ≤ b) (hsum : a + b + c ≤ 4)
    (hx : InR1 v a x) (hy : InR1 v b y) (hop : h0 = x &&& y ∨ h0 = x ||| y) (hBc : InB c h0) :
    False := by
  simp only [checkS1v, forceNat_eq, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hBM4, hBL3⟩, hBL2⟩, hr1BL2⟩, hr1r2⟩, hr2r2⟩, hq0chk⟩, hp0chk⟩
  set r1m := stepF0One v
  set r2m := r2Mask v r1m
  set p0 := invStepOne v 171
  set q0 := orMask (r1m &&& REL171) (fun x => invStepOne x 171)
  have hxl : x < 512 := InR1_lt hv hx
  have hyl : y < 512 := InR1_lt hv hy
  have hh0l : h0 < 512 := by rcases hop with rfl | rfl; exact land_lt_512 hxl; exact lor_lt_512 hxl hyl
  by_cases hb0 : b = 0
  · have ha0 : a = 0 := by omega
    subst ha0; subst hb0
    rw [InR1_zero hx, InR1_zero hy] at hop
    have hh0v : h0 = v := by rcases hop with rfl | rfl; exact land_self_eq v; exact lor_self_eq v
    rw [hh0v] at hBc
    have hbm := BM_sound (InB_mono (by omega : c ≤ 4) hBc) (by omega) hv
    rw [bitAt_eq_testBit hv] at hBM4
    change BM4.testBit v = true at hbm
    rw [hBM4] at hbm; cases hbm
  · by_cases hb1 : b = 1
    · subst hb1
      by_cases ha0 : a = 0
      · subst ha0
        rw [InR1_zero hx] at hop
        have hzmem : h0 ∈ BL3 := BL3_complete hh0l (InB_mono (by omega : c ≤ 3) hBc)
        have hdisj := List.all_eq_true.mp hBL3 h0 hzmem
        have hop' : y &&& v = h0 ∨ y ||| v = h0 := by
          rcases hop with rfl | rfl
          · left; exact Nat.land_comm _ _
          · right; exact Nat.lor_comm _ _
        exact disj_of_land_eq_zero hdisj (invStepOne_sound hyl hv hh0l hop') (InR1_1_sound hv hy)
      · have ha1 : a = 1 := by omega
        subst ha1
        have hzmem : h0 ∈ BL2 := BL2_complete hh0l (InB_mono (by omega : c ≤ 2) hBc)
        have h1 := allMask_sound hr1BL2 hxl (InR1_1_sound hv hx)
        have hdisj := List.all_eq_true.mp h1 h0 hzmem
        have hop' : y &&& x = h0 ∨ y ||| x = h0 := by
          rcases hop with rfl | rfl
          · left; exact Nat.land_comm _ _
          · right; exact Nat.lor_comm _ _
        exact disj_of_land_eq_zero hdisj (invStepOne_sound hyl hxl hh0l hop') (InR1_1_sound hv hy)
    · by_cases hb2 : b = 2
      · subst hb2
        by_cases ha0 : a = 0
        · subst ha0
          rw [InR1_zero hx] at hop
          have hzmem : h0 ∈ BL2 := BL2_complete hh0l (InB_mono (by omega : c ≤ 2) hBc)
          have hdisj := List.all_eq_true.mp hBL2 h0 hzmem
          have hop' : y &&& v = h0 ∨ y ||| v = h0 := by
            rcases hop with rfl | rfl
            · left; exact Nat.land_comm _ _
            · right; exact Nat.lor_comm _ _
          exact disj_of_land_eq_zero hdisj (invStepOne_sound hyl hv hh0l hop') (InR1_2_sound hv hy)
        · have hh0_171 : h0 = 171 := BM1_only_171 hh0l (InB_mono (by omega : c ≤ 1) hBc)
          have hop1 : x &&& y = 171 ∨ x ||| y = 171 := by rcases hop with h | h <;> simp [← h, hh0_171]
          have hop' : y &&& x = 171 ∨ y ||| x = 171 := by
            rcases hop1 with h | h
            · left; rw [Nat.land_comm, h]
            · right; rw [Nat.lor_comm, h]
          have hyinv : (invStepOne x 171).testBit y = true := invStepOne_sound hyl hxl (by omega) hop'
          by_cases ha1 : a = 1
          · subst ha1
            have hxrel : (r1m &&& REL171).testBit x = true := by
              rw [Nat.testBit_land, InR1_1_sound hv hx, rel171_sound hxl hop1]; rfl
            exact disj_of_land_eq_zero (allMask_sound hr1r2 hxl hxrel) hyinv (InR1_2_sound hv hy)
          · have ha2 : a = 2 := by omega
            subst ha2
            have hxrel : (r2m &&& REL171).testBit x = true := by
              rw [Nat.testBit_land, InR1_2_sound hv hx, rel171_sound hxl hop1]; rfl
            exact disj_of_land_eq_zero (allMask_sound hr2r2 hxl hxrel) hyinv (InR1_2_sound hv hy)
      · -- b = 3 or b = 4; in both cases c ≤ 1 so h0 = 171
        have hh0_171 : h0 = 171 := BM1_only_171 hh0l (InB_mono (by omega : c ≤ 1) hBc)
        have hop1 : x &&& y = 171 ∨ x ||| y = 171 := by rcases hop with h | h <;> simp [← h, hh0_171]
        have hop' : y &&& x = 171 ∨ y ||| x = 171 := by
          rcases hop1 with h | h
          · left; rw [Nat.land_comm, h]
          · right; rw [Nat.lor_comm, h]
        have hxr1 : r1m.testBit x = true := InR1_1_sound hv (InR1_mono (by omega : a ≤ 1) hx)
        have hxrel : (r1m &&& REL171).testBit x = true := by
          rw [Nat.testBit_land, hxr1, rel171_sound hxl hop1]; rfl
        have hyinv : (invStepOne x 171).testBit y = true := invStepOne_sound hyl hxl (by omega) hop'
        by_cases hb3 : b = 3
        · subst hb3
          have hyq0 : q0.testBit y = true := orMask_sound hxl hxrel hyinv
          have hq0ne : q0 ≠ 0 := testBit_ne_zero hyq0
          simp only [beq_zero_eq_false hq0ne, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hq0chk
          cases hy with
          | var =>
            exact disj_of_land_eq_zero (allMask_sound hr1r2 hxl hxrel) hyinv (InR1_2_sound hv InR1.var)
          | and hij hy1 hw =>
            rename_i i j y1 w
            have hy1l : y1 < 512 := InR1_lt hv hy1
            have hwl : w < 512 := InF_lt hw
            by_cases hi2 : i = 2
            · subst hi2
              have hj0 : j = 0 := by omega
              subst hj0
              have hwfl : w ∈ FL0 := FL0_complete (FM0_complete hwl (FM_sound hw (by omega)))
              exact disj_of_land_eq_zero hq0chk.1.1 (InR1_2_sound hv hy1)
                (invMaskL_sound hy1l hwl hyl hwfl hyq0 (Or.inl rfl))
            · by_cases hi1 : i = 1
              · subst hi1
                have hmiss := checkOpMiss_sound hq0chk.1.2 hy1l hwl (InR1_1_sound hv hy1) (FM_mono (by omega : j ≤ 1) (by omega) (FM_sound hw (by omega)))
                rw [hmiss.1] at hyq0; cases hyq0
              · have hi0 : i = 0 := by omega
                subst hi0
                rw [InR1_zero hy1] at hyq0
                have hmiss := allMask_sound hq0chk.2 hwl (FM_mono (by omega : j ≤ 2) (by omega) (FM_sound hw (by omega)))
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmiss
                rw [bitAt_eq_testBit (land_lt_512 hv)] at hmiss
                rw [hmiss.1] at hyq0; cases hyq0
          | or hij hy1 hw =>
            rename_i i j y1 w
            have hy1l : y1 < 512 := InR1_lt hv hy1
            have hwl : w < 512 := InF_lt hw
            by_cases hi2 : i = 2
            · subst hi2
              have hj0 : j = 0 := by omega
              subst hj0
              have hwfl : w ∈ FL0 := FL0_complete (FM0_complete hwl (FM_sound hw (by omega)))
              exact disj_of_land_eq_zero hq0chk.1.1 (InR1_2_sound hv hy1)
                (invMaskL_sound hy1l hwl hyl hwfl hyq0 (Or.inr rfl))
            · by_cases hi1 : i = 1
              · subst hi1
                have hmiss := checkOpMiss_sound hq0chk.1.2 hy1l hwl (InR1_1_sound hv hy1) (FM_mono (by omega : j ≤ 1) (by omega) (FM_sound hw (by omega)))
                rw [hmiss.2] at hyq0; cases hyq0
              · have hi0 : i = 0 := by omega
                subst hi0
                rw [InR1_zero hy1] at hyq0
                have hmiss := allMask_sound hq0chk.2 hwl (FM_mono (by omega : j ≤ 2) (by omega) (FM_sound hw (by omega)))
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmiss
                rw [bitAt_eq_testBit (lor_lt_512 hv hwl)] at hmiss
                rw [hmiss.2] at hyq0; cases hyq0
        · -- b = 4, a = 0, c = 0
          have hb4 : b = 4 := by omega
          have ha0 : a = 0 := by omega
          subst hb4; subst ha0
          have hxv : x = v := InR1_zero hx
          rw [hxv] at hyinv hxrel
          have hyp0 : p0.testBit y = true := hyinv
          have hp0ne : p0 ≠ 0 := testBit_ne_zero hyp0
          simp only [beq_zero_eq_false hp0ne, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hp0chk
          rcases hp0chk with ⟨⟨⟨⟨hr2p2, hFM3p0⟩, hFM2p1⟩, hr1FM2p0⟩, hr1FM1p1⟩
          set p1 := invMaskL FL0 p0
          set p2 := invMaskL FL0 p1 ||| invMask FM1 p0
          have h0fl : (0 : ℕ) ∈ FL0 := by simp [FL0]
          have hp1_sub_p2 : ∀ u < 512, p1.testBit u = true → p2.testBit u = true := by
            intro u hu hp1u
            rw [Nat.testBit_lor, Bool.or_eq_true]; left
            exact invMaskL_sound hu (by omega) hu h0fl hp1u (Or.inr (Nat.or_zero u))
          -- Helper to refute InR1 v 3 y1 with p1.testBit y1 = true
          have href_p1 : ∀ y1, InR1 v 3 y1 → p1.testBit y1 = true → False := by
            intro y1 hy1 hp1y1
            have hy1l : y1 < 512 := InR1_lt hv hy1
            cases hy1 with
            | var =>
              exact disj_of_land_eq_zero hr2p2 (InR1_2_sound hv InR1.var) (hp1_sub_p2 v hv hp1y1)
            | and hij hy2 hw2 =>
              rename_i i2 j2 y2 w2
              have hy2l : y2 < 512 := InR1_lt hv hy2
              have hw2l : w2 < 512 := InF_lt hw2
              by_cases hi2 : i2 = 2
              · subst hi2
                have hj2 : j2 = 0 := by omega
                subst hj2
                have hwfl : w2 ∈ FL0 := FL0_complete (FM0_complete hw2l (FM_sound hw2 (by omega)))
                have hp2y2 : p2.testBit y2 = true := by
                  rw [Nat.testBit_lor, Bool.or_eq_true]; left
                  exact invMaskL_sound hy2l hw2l hy1l hwfl hp1y1 (Or.inl rfl)
                exact disj_of_land_eq_zero hr2p2 (InR1_2_sound hv hy2) hp2y2
              · by_cases hi1 : i2 = 1
                · subst hi1
                  have hmiss := checkOpMiss_sound hr1FM1p1 hy2l hw2l (InR1_1_sound hv hy2) (FM_mono (by omega : j2 ≤ 1) (by omega) (FM_sound hw2 (by omega)))
                  rw [hmiss.1] at hp1y1; cases hp1y1
                · have hi0 : i2 = 0 := by omega
                  subst hi0
                  rw [InR1_zero hy2] at hp1y1
                  have hmiss := allMask_sound hFM2p1 hw2l (FM_mono (by omega : j2 ≤ 2) (by omega) (FM_sound hw2 (by omega)))
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmiss
                  rw [bitAt_eq_testBit (land_lt_512 hv)] at hmiss
                  rw [hmiss.1] at hp1y1; cases hp1y1
            | or hij hy2 hw2 =>
              rename_i i2 j2 y2 w2
              have hy2l : y2 < 512 := InR1_lt hv hy2
              have hw2l : w2 < 512 := InF_lt hw2
              by_cases hi2 : i2 = 2
              · subst hi2
                have hj2 : j2 = 0 := by omega
                subst hj2
                have hwfl : w2 ∈ FL0 := FL0_complete (FM0_complete hw2l (FM_sound hw2 (by omega)))
                have hp2y2 : p2.testBit y2 = true := by
                  rw [Nat.testBit_lor, Bool.or_eq_true]; left
                  exact invMaskL_sound hy2l hw2l hy1l hwfl hp1y1 (Or.inr rfl)
                exact disj_of_land_eq_zero hr2p2 (InR1_2_sound hv hy2) hp2y2
              · by_cases hi1 : i2 = 1
                · subst hi1
                  have hmiss := checkOpMiss_sound hr1FM1p1 hy2l hw2l (InR1_1_sound hv hy2) (FM_mono (by omega : j2 ≤ 1) (by omega) (FM_sound hw2 (by omega)))
                  rw [hmiss.2] at hp1y1; cases hp1y1
                · have hi0 : i2 = 0 := by omega
                  subst hi0
                  rw [InR1_zero hy2] at hp1y1
                  have hmiss := allMask_sound hFM2p1 hw2l (FM_mono (by omega : j2 ≤ 2) (by omega) (FM_sound hw2 (by omega)))
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmiss
                  rw [bitAt_eq_testBit (lor_lt_512 hv hw2l)] at hmiss
                  rw [hmiss.2] at hp1y1; cases hp1y1
          cases hy with
          | var =>
            exact disj_of_land_eq_zero (allMask_sound hr1r2 hv hxrel) hyp0 (InR1_2_sound hv InR1.var)
          | and hij hy1 hw =>
            rename_i i j y1 w
            have hy1l : y1 < 512 := InR1_lt hv hy1
            have hwl : w < 512 := InF_lt hw
            by_cases hi3 : i = 3
            · subst hi3
              have hj0 : j = 0 := by omega
              subst hj0
              have hwfl : w ∈ FL0 := FL0_complete (FM0_complete hwl (FM_sound hw (by omega)))
              exact href_p1 y1 hy1 (invMaskL_sound hy1l hwl hyl hwfl hyp0 (Or.inl rfl))
            · by_cases hi2 : i = 2
              · subst hi2
                have hp2y1 : p2.testBit y1 = true := by
                  rw [Nat.testBit_lor, Bool.or_eq_true]; right
                  exact invMask_sound hy1l hwl hyl (FM_mono (by omega : j ≤ 1) (by omega) (FM_sound hw (by omega))) hyp0 (Or.inl rfl)
                exact disj_of_land_eq_zero hr2p2 (InR1_2_sound hv hy1) hp2y1
              · by_cases hi1 : i = 1
                · subst hi1
                  have hmiss := checkOpMiss_sound hr1FM2p0 hy1l hwl (InR1_1_sound hv hy1) (FM_mono (by omega : j ≤ 2) (by omega) (FM_sound hw (by omega)))
                  rw [hmiss.1] at hyp0; cases hyp0
                · have hi0 : i = 0 := by omega
                  subst hi0
                  rw [InR1_zero hy1] at hyp0
                  have hmiss := allMask_sound hFM3p0 hwl (FM_mono (by omega : j ≤ 3) (by omega) (FM_sound hw (by omega)))
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmiss
                  rw [bitAt_eq_testBit (land_lt_512 hv)] at hmiss
                  rw [hmiss.1] at hyp0; cases hyp0
          | or hij hy1 hw =>
            rename_i i j y1 w
            have hy1l : y1 < 512 := InR1_lt hv hy1
            have hwl : w < 512 := InF_lt hw
            by_cases hi3 : i = 3
            · subst hi3
              have hj0 : j = 0 := by omega
              subst hj0
              have hwfl : w ∈ FL0 := FL0_complete (FM0_complete hwl (FM_sound hw (by omega)))
              exact href_p1 y1 hy1 (invMaskL_sound hy1l hwl hyl hwfl hyp0 (Or.inr rfl))
            · by_cases hi2 : i = 2
              · subst hi2
                have hp2y1 : p2.testBit y1 = true := by
                  rw [Nat.testBit_lor, Bool.or_eq_true]; right
                  exact invMask_sound hy1l hwl hyl (FM_mono (by omega : j ≤ 1) (by omega) (FM_sound hw (by omega))) hyp0 (Or.inr rfl)
                exact disj_of_land_eq_zero hr2p2 (InR1_2_sound hv hy1) hp2y1
              · by_cases hi1 : i = 1
                · subst hi1
                  have hmiss := checkOpMiss_sound hr1FM2p0 hy1l hwl (InR1_1_sound hv hy1) (FM_mono (by omega : j ≤ 2) (by omega) (FM_sound hw (by omega)))
                  rw [hmiss.2] at hyp0; cases hyp0
                · have hi0 : i = 0 := by omega
                  subst hi0
                  rw [InR1_zero hy1] at hyp0
                  have hmiss := allMask_sound hFM3p0 hwl (FM_mono (by omega : j ≤ 3) (by omega) (FM_sound hw (by omega)))
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmiss
                  rw [bitAt_eq_testBit (lor_lt_512 hv hwl)] at hmiss
                  rw [hmiss.2] at hyp0; cases hyp0

private theorem not_CaseB_ordered {s v a b c x y h0 : ℕ}
    (hs1 : 1 ≤ s) (hs5 : s ≤ 5) (hsum : s + a + b + c ≤ 5) (hab : a ≤ b)
    (hFv : InF s v) (hx : InR1 v a x) (hy : InR1 v b y)
    (hop : h0 = x &&& y ∨ h0 = x ||| y) (hBc : InB c h0) : False := by
  have hv : v < 512 := InF_lt hFv
  by_cases hs5eq : s = 5
  · subst hs5eq
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    rw [InR1_zero hx, InR1_zero hy] at hop
    have hh0v : h0 = v := by rcases hop with rfl | rfl; exact land_self_eq v; exact lor_self_eq v
    subst hh0v
    exact not_InF6 (InF_mono (by omega) (InB_to_InF hBc hFv))
  · by_cases hs4eq : s = 4
    · subst hs4eq
      have ha0 : a = 0 := by omega
      subst ha0
      rw [InR1_zero hx] at hop
      have hInF5 : InF 5 h0 := by
        cases hy with
        | var =>
          rcases hop with rfl | rfl
          · rw [land_self_eq]; exact InF_mono (by omega) hFv
          · rw [lor_self_eq]; exact InF_mono (by omega) hFv
        | and hij hy1 hw =>
          rename_i i j y1 w
          have hi0 : i = 0 := by omega
          subst hi0; rw [InR1_zero hy1] at hop
          rcases hop with rfl | rfl
          · rw [land_absorb_land]; exact InF.and (by omega) hFv hw
          · rw [lor_absorb_land]; exact InF_mono (by omega) hFv
        | or hij hy1 hw =>
          rename_i i j y1 w
          have hi0 : i = 0 := by omega
          subst hi0; rw [InR1_zero hy1] at hop
          rcases hop with rfl | rfl
          · rw [land_absorb_lor]; exact InF_mono (by omega) hFv
          · rw [lor_absorb_lor]; exact InF.or (by omega) hFv hw
      exact not_InF6 (InF_mono (by omega) (InB_to_InF hBc hInF5))
    · -- s ∈ {1, 2, 3}
      have hs3 : s ≤ 3 := by omega
      have hFMs : (FM s).testBit v = true := FM_sound hFv hs3
      by_cases hFM0v : FM0.testBit v = true
      · have hFv0 : InF 0 v := InF.base (FM0_complete hv hFM0v)
        have hFx := InR1_to_InF hFv0 hx
        have hFy := InR1_to_InF hFv0 hy
        have hFh0 : InF (a + b + 1) h0 := by
          rcases hop with rfl | rfl
          · exact InF.and (le_refl _) hFx hFy
          · exact InF.or (le_refl _) hFx hFy
        exact not_InF6 (InF_mono (by omega) (InB_to_InF hBc hFh0))
      · have h0f : FM0.testBit v = false := by cases h : FM0.testBit v <;> simp_all
        by_cases h1 : FM1.testBit v = true
        · have hd10 : D10.testBit v = true := by
            rw [ok_D10, Nat.testBit_xor, h1, h0f]; rfl
          exact refute_S1 hv (allMask_sound ok_S1 hv hd10) hab (by omega) hx hy hop hBc
        · have h1f : FM1.testBit v = false := by cases h : FM1.testBit v <;> simp_all
          have hs_ge2 : 2 ≤ s := by
            by_contra hlt; have hs1' : s = 1 := by omega
            subst hs1'; exact h1 hFMs
          by_cases h2 : FM2.testBit v = true
          · have hd21 : D21.testBit v = true := by
              rw [ok_D21, Nat.testBit_xor, h2, h1f]; rfl
            exact refute_S2 hv (allMask_sound ok_S2 hv hd21) hab (by omega) hx hy hop hBc
          · have h2f : FM2.testBit v = false := by cases h : FM2.testBit v <;> simp_all
            have hs3' : s = 3 := by
              by_contra hne; have hs2' : s = 2 := by omega
              subst hs2'; exact h2 hFMs
            subst hs3'
            change FM3.testBit v = true at hFMs
            have hd32 : D32.testBit v = true := by
              rw [ok_D32, Nat.testBit_xor, hFMs, h2f]; rfl
            exact refute_S3 hv (allMask_sound ok_S3 hv hd32) hab (by omega) hx hy hop hBc

theorem not_CaseB {s v a b c x y h0 : ℕ}
    (hs1 : 1 ≤ s) (hs5 : s ≤ 5) (hsum : s + a + b + c ≤ 5)
    (hFv : InF s v) (hx : InR1 v a x) (hy : InR1 v b y)
    (hop : h0 = x &&& y ∨ h0 = x ||| y) (hBc : InB c h0) : False := by
  by_cases hab : a ≤ b
  · exact not_CaseB_ordered hs1 hs5 hsum hab hFv hx hy hop hBc
  · have hop' : h0 = y &&& x ∨ h0 = y ||| x := by
      rcases hop with rfl | rfl
      · left; exact Nat.land_comm _ _
      · right; exact Nat.lor_comm _ _
    exact not_CaseB_ordered hs1 hs5 (by omega) (by omega) hFv hy hx hop' hBc

theorem main_refutation :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 12 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28250334614 (6 * i.val + j.val)) C) := by
  rintro ⟨C, hM, hRB, hSz, hRep⟩
  rcases reduce_M6_to_M3 hM hRB hSz hRep with ⟨C', hM', hRB', hSz', hRep'⟩
  rcases decompose_M3 hM' hRB' hSz' hRep' with hA | ⟨s, v, a, b, c, x, y, h0, hs1, hs5, hsum, hFv, hx, hy, hop, hBc⟩
  · exact not_InF6 hA
  · exact not_CaseB hs1 hs5 hsum hFv hx hy hop hBc

end PEqualNP.Outside.L_meta_67347

theorem PEqualNP.Outside.L_meta_67347 :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 12 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28250334614 (6 * i.val + j.val)) C) :=
  PEqualNP.Outside.L_meta_67347.main_refutation


