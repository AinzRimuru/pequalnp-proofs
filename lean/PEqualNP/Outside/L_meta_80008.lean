import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80008 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39283717846 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [8, 11]⟩, ⟨.or, [12, 6]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [17, 8]⟩, ⟨.and, [0, 15]⟩, ⟨.and, [1, 17]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [21, 18]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [24, 25]⟩, ⟨.or, [26, 27]⟩], 28⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
