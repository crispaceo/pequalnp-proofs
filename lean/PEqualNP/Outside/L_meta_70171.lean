import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70171

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [18, 17]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768928 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_70171

theorem PEqualNP.Outside.L_meta_70171 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768928 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70171.C0, PEqualNP.Outside.L_meta_70171.m0, PEqualNP.Outside.L_meta_70171.r0, by decide, PEqualNP.Outside.L_meta_70171.e0⟩
