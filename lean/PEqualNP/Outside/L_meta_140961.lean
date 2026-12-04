import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140961_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_140961_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140961 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700864459871509 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140961_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140961_aux.witness], by decide, ?_⟩
  decide +kernel
