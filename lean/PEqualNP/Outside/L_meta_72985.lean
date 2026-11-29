import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72985_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [5, 6]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [2, 14]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.or, [0, 15]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [18, 20]⟩,
    ⟨.and, [19, 22]⟩,
    ⟨.or, [21, 23]⟩,
    ⟨.or, [24, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_72985_aux

open PEqualNP.Outside.L_meta_72985_aux in
theorem PEqualNP.Outside.L_meta_72985 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22656358 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
