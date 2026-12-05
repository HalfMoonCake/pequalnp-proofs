import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166682_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_166682_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166682 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18360329937250745548 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166682_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166682_aux.witness], by decide, ?_⟩
  decide +kernel
