import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150066_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_150066_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150066 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216454252845924351 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150066_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150066_aux.witness], by decide, ?_⟩
  decide +kernel
