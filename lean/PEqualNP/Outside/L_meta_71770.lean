import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71770_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [3, 7]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [0, 15]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.or, [5, 18]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_71770_aux

open PEqualNP.Outside.L_meta_71770_aux in
theorem PEqualNP.Outside.L_meta_71770 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495655 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
