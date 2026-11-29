import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70346_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.not, [7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.or, [17, 18]⟩,
    ⟨.and, [15, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_70346_aux

open PEqualNP.Outside.L_meta_70346_aux in
theorem PEqualNP.Outside.L_meta_70346 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15862817 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
