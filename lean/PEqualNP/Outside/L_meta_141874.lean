import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141874_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [8, 4]⟩], 9⟩

end PEqualNP.Outside.L_meta_141874_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141874 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422537229749452800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141874_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141874_aux.witness], by decide, ?_⟩
  decide +kernel
