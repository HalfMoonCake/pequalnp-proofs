import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147820_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.and, [10, 6]⟩], 11⟩

end PEqualNP.Outside.L_meta_147820_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147820 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16140901068253954048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147820_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147820_aux.witness], by decide, ?_⟩
  decide +kernel
