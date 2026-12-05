import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148392_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [9, 3]⟩], 10⟩

end PEqualNP.Outside.L_meta_148392_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148392 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422255377073569791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148392_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148392_aux.witness], by decide, ?_⟩
  decide +kernel
