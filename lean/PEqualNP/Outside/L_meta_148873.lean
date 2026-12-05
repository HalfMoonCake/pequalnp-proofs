import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148873_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_148873_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148873 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56294136349491 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148873_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148873_aux.witness], by decide, ?_⟩
  decide +kernel
