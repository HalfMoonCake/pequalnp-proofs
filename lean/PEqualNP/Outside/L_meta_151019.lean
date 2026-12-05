import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151019_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [9, 0]⟩], 10⟩

end PEqualNP.Outside.L_meta_151019_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151019 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12316969680889359018 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151019_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151019_aux.witness], by decide, ?_⟩
  decide +kernel
