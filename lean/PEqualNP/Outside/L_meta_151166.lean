import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151166_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151166_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151166 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1610612735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151166_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151166_aux.witness], by decide, ?_⟩
  decide +kernel
