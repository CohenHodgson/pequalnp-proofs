import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71090_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [7, 11]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.and, [1, 16]⟩,
    ⟨.and, [4, 17]⟩,
    ⟨.or, [13, 18]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [11, 22]⟩,
    ⟨.or, [21, 22]⟩,
    ⟨.or, [15, 23]⟩,
    ⟨.or, [9, 25]⟩,
    ⟨.and, [24, 26]⟩], 27⟩

end PEqualNP.Outside.L_meta_71090_aux

open PEqualNP.Outside.L_meta_71090_aux in
theorem PEqualNP.Outside.L_meta_71090 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47874707372 (6 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
