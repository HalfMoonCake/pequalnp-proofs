import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145394_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [8, 4]⟩], 9⟩

end PEqualNP.Outside.L_meta_145394_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145394 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641734770262016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145394_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145394_aux.witness], by decide, ?_⟩
  decide +kernel
