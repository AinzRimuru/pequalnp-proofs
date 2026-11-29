import Mathlib
import PEqualNP.Defs

/-!
# Side-five table 19448291 in 13 AND/OR gates
A monotone fan-in-two AND/OR circuit of 13 gates, reading only earlier wires, that is right on
every one-row-one-column input for the 5×5 table with bit `5 * i + j` of `19448291`.
Columns are grouped by their row sets (columns 2 and 3 share the row set `{1}`); the row OR
`x0 ∨ x1` is shared by columns 0 and 1.
-/

theorem PEqualNP.Outside.L_meta_65332 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19448291 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [1, 15]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [20, 21]⟩], 22⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
