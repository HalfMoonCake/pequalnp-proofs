import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147866_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 1]⟩], 10⟩

end PEqualNP.Outside.L_meta_147866_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147866 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14762743365130767583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147866_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147866_aux.witness], by decide, ?_⟩
  decide +kernel
