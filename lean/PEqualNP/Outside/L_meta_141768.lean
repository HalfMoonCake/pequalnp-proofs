import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141768_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [8, 6]⟩], 9⟩

end PEqualNP.Outside.L_meta_141768_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141768 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818331574275850 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141768_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141768_aux.witness], by decide, ?_⟩
  decide +kernel
