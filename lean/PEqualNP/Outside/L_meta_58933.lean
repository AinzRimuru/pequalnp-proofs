import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58933 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311201 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [13, 15]⟩, ⟨.not, [17]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [18, 19]⟩], 20⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
