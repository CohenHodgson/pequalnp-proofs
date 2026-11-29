import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72695_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [1, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 16]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.or, [9, 19]⟩,
    ⟨.and, [14, 21]⟩,
    ⟨.or, [20, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_72695_aux

open PEqualNP.Outside.L_meta_72695_aux in
theorem PEqualNP.Outside.L_meta_72695 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20560293 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
