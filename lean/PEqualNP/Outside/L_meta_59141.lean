import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59141 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375858 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [14]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [15, 17]⟩, ⟨.not, [16]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [18, 20]⟩], 21⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
