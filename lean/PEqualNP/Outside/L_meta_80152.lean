import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80152 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24542076067 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [13, 1]⟩, ⟨.or, [14, 0]⟩, ⟨.or, [14, 3]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [17, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [19, 0]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [20, 21]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [7, 15]⟩, ⟨.and, [8, 18]⟩, ⟨.and, [10, 16]⟩, ⟨.and, [11, 22]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [27, 28]⟩, ⟨.or, [29, 30]⟩], 31⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
