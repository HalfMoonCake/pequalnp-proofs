import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16454_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [11, 1]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 3]⟩,
    ⟨.or, [15, 9]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_lib_16454_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_16454 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4552857671977464288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16454_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_lib_16454_aux.witness], by decide, ?_⟩
  decide +kernel
