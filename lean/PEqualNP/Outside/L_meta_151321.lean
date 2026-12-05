import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151321_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_151321_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151321 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422537595073986645 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151321_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151321_aux.witness], by decide, ?_⟩
  decide +kernel
