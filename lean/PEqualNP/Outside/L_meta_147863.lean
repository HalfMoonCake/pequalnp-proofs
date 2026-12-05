import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147863_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_147863_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147863 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149085781258793200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147863_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147863_aux.witness], by decide, ?_⟩
  decide +kernel
