import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_123365 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620395 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [4, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
