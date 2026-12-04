import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145448_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_145448_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145448 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3976739150266105856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_145448_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145448_aux.witness], by decide, ?_⟩
  decide +kernel
