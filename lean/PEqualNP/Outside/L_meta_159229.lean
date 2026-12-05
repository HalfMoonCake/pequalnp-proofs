import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159229_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_159229_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_159229 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (210827059707839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159229_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_159229_aux.witness], by decide, ?_⟩
  decide +kernel
