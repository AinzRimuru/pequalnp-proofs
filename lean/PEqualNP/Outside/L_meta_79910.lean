import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_79910 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51738182499 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [10, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [16, 9]⟩, ⟨.or, [16, 12]⟩, ⟨.and, [0, 15]⟩, ⟨.and, [1, 17]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [3, 18]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [27, 28]⟩], 29⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
