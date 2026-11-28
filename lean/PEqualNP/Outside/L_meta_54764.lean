import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_54764 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270700219 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [14, 13]⟩
  ], 15⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
