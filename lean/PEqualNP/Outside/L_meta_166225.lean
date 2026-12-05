import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166225_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [11, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_166225_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166225 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073705684940 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166225_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166225_aux.witness], by decide, ?_⟩
  decide +kernel
