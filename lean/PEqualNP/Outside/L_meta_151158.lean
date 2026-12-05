import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151158_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.not, [10]⟩], 12⟩

end PEqualNP.Outside.L_meta_151158_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151158 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1407379178520575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151158_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151158_aux.witness], by decide, ?_⟩
  decide +kernel
