import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116138

def circ : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [15, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 19] }], output := 20 }

theorem circ_ops : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

theorem circ_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circ := by
  decide

theorem circ_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079523 (5 * i.val + j.val)) circ := by
  decide

end PEqualNP.Outside.L_meta_116138

theorem PEqualNP.Outside.L_meta_116138 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079523 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_116138.circ, PEqualNP.Outside.L_meta_116138.circ_ops,
    PEqualNP.Outside.L_meta_116138.circ_reads, by decide, PEqualNP.Outside.L_meta_116138.circ_rep⟩
