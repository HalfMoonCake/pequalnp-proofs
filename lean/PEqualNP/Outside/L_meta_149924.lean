import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149924_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [9, 6]⟩], 10⟩

end PEqualNP.Outside.L_meta_149924_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149924 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978492890960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149924_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149924_aux.witness], by decide, ?_⟩
  decide +kernel
