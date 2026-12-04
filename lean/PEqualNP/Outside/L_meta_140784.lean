import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140784_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [8, 3]⟩], 9⟩

end PEqualNP.Outside.L_meta_140784_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140784 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17654379919641149440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140784_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140784_aux.witness], by decide, ?_⟩
  decide +kernel
