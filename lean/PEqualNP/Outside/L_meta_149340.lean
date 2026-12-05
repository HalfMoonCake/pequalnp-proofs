import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149340_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [9, 6]⟩], 10⟩

end PEqualNP.Outside.L_meta_149340_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149340 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4126539775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149340_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149340_aux.witness], by decide, ?_⟩
  decide +kernel
