import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151049_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151049_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151049 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355442858917951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151049_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151049_aux.witness], by decide, ?_⟩
  decide +kernel
