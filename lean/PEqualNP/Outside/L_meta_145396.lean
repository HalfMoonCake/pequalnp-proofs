import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145396_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 6]⟩], 9⟩

end PEqualNP.Outside.L_meta_145396_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145396 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2947526575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145396_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145396_aux.witness], by decide, ?_⟩
  decide +kernel
