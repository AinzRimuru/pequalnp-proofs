import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80024 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58111465362 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [13, 6]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [16, 8]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [18, 9]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [1, 19]⟩, ⟨.and, [2, 16]⟩, ⟨.and, [3, 17]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [5, 20]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [27, 28]⟩, ⟨.or, [29, 30]⟩], 31⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
