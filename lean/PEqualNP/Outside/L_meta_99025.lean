import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99025_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [9, 15]⟩, ⟨.not, [15]⟩], 17⟩

theorem fan : FanInTwo C_ := by
  intro g hg
  simp only [C_, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem wired : ∀ (k : ℕ) (g : Gate), C_.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k := by
  intro k g h a ha
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp [C_] at h
  all_goals (subst h; simp at ha; omega)

theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (6158485020835536767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (12288259052840460416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨C_, fan, by decide, wired, 17, 16, by decide, by decide, ?_, ?_⟩
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.L_meta_99025_aux

theorem PEqualNP.Outside.L_meta_99025 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (6158485020835536767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (12288259052840460416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
  PEqualNP.Outside.L_meta_99025_aux.main
