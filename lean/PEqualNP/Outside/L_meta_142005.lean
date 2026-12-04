import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142005_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_142005_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142005 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72057591185801215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142005_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142005_aux.witness], by decide, ?_⟩
  decide +kernel
