import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140833_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [8, 5]⟩], 9⟩

end PEqualNP.Outside.L_meta_140833_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140833 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070223048752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140833_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140833_aux.witness], by decide, ?_⟩
  decide +kernel
