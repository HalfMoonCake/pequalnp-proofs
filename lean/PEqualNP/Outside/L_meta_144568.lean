import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144568_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [8, 2]⟩], 9⟩

end PEqualNP.Outside.L_meta_144568_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144568 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641274979971264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144568_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144568_aux.witness], by decide, ?_⟩
  decide +kernel
