import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72867_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.and, [2, 8]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.and, [13, 13]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.and, [19, 19]⟩,
    ⟨.and, [20, 21]⟩,
    ⟨.and, [14, 18]⟩,
    ⟨.or, [10, 22]⟩,
    ⟨.or, [23, 24]⟩], 25⟩

end PEqualNP.Outside.L_meta_72867_aux

open PEqualNP.Outside.L_meta_72867_aux in
theorem PEqualNP.Outside.L_meta_72867 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609697 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
