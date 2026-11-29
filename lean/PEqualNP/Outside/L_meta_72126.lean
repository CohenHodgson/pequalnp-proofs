import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72126_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [14, 14]⟩,
    ⟨.and, [3, 15]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [12, 19]⟩,
    ⟨.not, [18]⟩,
    ⟨.or, [17, 20]⟩,
    ⟨.or, [21, 22]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [10, 24]⟩,
    ⟨.or, [23, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_72126_aux

open PEqualNP.Outside.L_meta_72126_aux in
theorem PEqualNP.Outside.L_meta_72126 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21612007 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
