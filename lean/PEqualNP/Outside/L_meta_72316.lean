import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72316 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22660583 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [12]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [7, 13]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [20, 21]⟩], 22⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
