import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73863_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [2, 9]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [5, 17]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [10, 19]⟩,
    ⟨.and, [15, 15]⟩,
    ⟨.or, [20, 21]⟩,
    ⟨.or, [18, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_73863_aux

open PEqualNP.Outside.L_meta_73863_aux in
theorem PEqualNP.Outside.L_meta_73863 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690027 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
