import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150851_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.and, [11, 6]⟩], 12⟩

end PEqualNP.Outside.L_meta_150851_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150851 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5836683810128793856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_150851_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150851_aux.witness], by decide, ?_⟩
  decide +kernel
