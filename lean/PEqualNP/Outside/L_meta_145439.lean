import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145439_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_145439_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145439 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17651014314363256831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145439_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145439_aux.witness], by decide, ?_⟩
  decide +kernel
