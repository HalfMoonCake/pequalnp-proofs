import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140977_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [8, 7]⟩], 9⟩

end PEqualNP.Outside.L_meta_140977_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140977 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070857381375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140977_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140977_aux.witness], by decide, ?_⟩
  decide +kernel
