import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120146 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19445158 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [5, 9]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [12]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [15, 13]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
