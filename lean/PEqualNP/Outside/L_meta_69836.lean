import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69836

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.not, [11]⟩], 12⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7576800 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_69836

theorem PEqualNP.Outside.L_meta_69836 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 5 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7576800 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69836.C0, PEqualNP.Outside.L_meta_69836.m0, PEqualNP.Outside.L_meta_69836.r0, by decide, PEqualNP.Outside.L_meta_69836.e0⟩
