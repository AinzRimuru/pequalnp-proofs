import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_20837_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

theorem length_wiresFrom (gs : List Gate) : ∀ w : List Bool, (wiresFrom gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wiresFrom]
  | cons g gs ih =>
    intro w
    rw [wiresFrom_cons, ih, List.length_append, List.length_singleton, List.length_cons]; omega

theorem eval_eq (C : Circuit) (x : List Bool) :
    C.eval x = (wiresFrom C.gates x).getD C.output false := rfl

theorem getD_snoc (L : List Bool) (S : Bool) (j : ℕ) :
    (L ++ [S]).getD j false = if j = L.length then S else L.getD j false := by
  by_cases h : j = L.length
  · subst h; simp
  · by_cases hlt : j < L.length
    · rw [List.getD_append _ _ _ _ hlt]; simp [h]
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]
      rw [List.getD_eq_default _ _ (by omega)]; simp [h]

theorem gate_mono {op : GateOp} (hop : op = GateOp.and ∨ op = GateOp.or) (ins : List ℕ)
    (f g : ℕ → Bool) (hfg : ∀ a ∈ ins, f a = true → g a = true) :
    op.eval (ins.map f) = true → op.eval (ins.map g) = true := by
  rcases hop with rfl | rfl
  · intro h
    simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at h ⊢
    intro b hb
    obtain ⟨a, ha, rfl⟩ := hb
    have ha' : f a = true := h (f a) ⟨a, ha, rfl⟩
    rw [hfg a ha ha']
  · intro h
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at h ⊢
    obtain ⟨b, ⟨a, ha, rfl⟩, hbx⟩ := h
    exact ⟨g a, ⟨a, ha, rfl⟩, hfg a ha hbx⟩

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_single (g : Gate) (w : List Bool) :
    wiresFrom [g] w = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl

theorem wiresFrom_getD_prefix (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wiresFrom gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    have h2 : (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).getD i false = w.getD i false := by
      rw [getD_snoc, if_neg (by omega)]
    rw [wiresFrom_cons, ih _ i (by rw [List.length_append, List.length_singleton]; omega), h2]

theorem wire_formula (gs : List Gate) : ∀ (n : ℕ) (x : List Bool) (hx : x.length = n) (j : ℕ) (hj : j < gs.length),
    (wiresFrom gs x).getD (n + j) false =
      (gs[j]).op.eval (((gs[j]).inputs).map fun i => (wiresFrom (gs.take j) x).getD i false) := by
  induction gs with
  | nil => intro n x hx j hj; simp at hj
  | cons g gs ih =>
    intro n x hx j hj
    cases j with
    | zero =>
      have h1 : (wiresFrom (g :: gs) x).getD n false =
          (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]).getD n false :=
        wiresFrom_getD_prefix gs _ n (by rw [List.length_append, List.length_singleton, hx]; omega)
      rw [Nat.add_zero, h1, getD_snoc, if_pos hx.symm]
      simp [wiresFrom]
    | succ j =>
      have hj' : j < gs.length := by simp at hj; omega
      have h1 : (wiresFrom (g :: gs) x).getD (n + (j + 1)) false =
          (wiresFrom gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])).getD (n + 1 + j) false := by
        rw [wiresFrom_cons]; congr 1; omega
      rw [h1, ih (n + 1) _ (by rw [List.length_append, List.length_singleton, hx]) j hj']
      simp [wiresFrom_cons]

theorem eval_mono (gs : List Gate) (hop : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    ∀ x y : List Bool, x.length = y.length → (∀ i, x.getD i false = true → y.getD i false = true) →
      ∀ i, (wiresFrom gs x).getD i false = true → (wiresFrom gs y).getD i false = true := by
  induction gs with
  | nil => intro x y _ h i hix; exact h i hix
  | cons g gs ih =>
    obtain ⟨op, ins⟩ := g
    intro x y hl hxy i hix
    have hop' : op = GateOp.and ∨ op = GateOp.or := by simpa using (hop _ List.mem_cons_self)
    have hb : op.eval (ins.map fun i => x.getD i false) = true →
        op.eval (ins.map fun i => y.getD i false) = true :=
      gate_mono hop' ins _ _ (fun a _ => hxy a)
    have hxy' : ∀ i, (x ++ [op.eval (ins.map fun i => x.getD i false)]).getD i false = true →
        (y ++ [op.eval (ins.map fun i => y.getD i false)]).getD i false = true := by
      intro i hi
      simp only [getD_snoc] at hi ⊢
      rw [hl] at hi
      by_cases hiy : i = y.length
      · rw [if_pos hiy] at hi ⊢; exact hb hi
      · rw [if_neg hiy] at hi ⊢; exact hxy i hi
    simp only [wiresFrom_cons]
    exact ih (fun g' hg' => hop g' (List.mem_cons_of_mem _ hg')) _ _ (by simp [hl]) hxy' i hix

theorem eval_indep (gs : List Gate) (p : ℕ) (hp : ∀ g ∈ gs, p ∉ g.inputs) :
    ∀ x y : List Bool, x.length = y.length → p < x.length →
      (∀ i, i ≠ p → x.getD i false = y.getD i false) →
      ∀ i, i ≠ p → (wiresFrom gs x).getD i false = (wiresFrom gs y).getD i false := by
  induction gs with
  | nil => intro x y _ _ hxy i hi; exact hxy i hi
  | cons g gs ih =>
    obtain ⟨op, ins⟩ := g
    intro x y hl hp' hxy i hne
    have hmap : ins.map (fun i => x.getD i false) = ins.map (fun i => y.getD i false) := by
      apply List.map_congr_left
      intro a ha
      apply hxy
      intro hpa; subst hpa
      exact hp _ List.mem_cons_self ha
    simp only [wiresFrom_cons, hmap]
    refine ih (fun g' hg' => hp g' (List.mem_cons_of_mem _ hg')) _ _ (by simp [hl]) (by simp; omega) ?_ i hne
    intro j hj
    simp only [getD_snoc]
    rw [hl]
    by_cases hjy : j = y.length
    · rw [if_pos hjy, if_pos hjy]
    · rw [if_neg hjy, if_neg hjy]; exact hxy j hj

section LowerBound

inductive Live (n : ℕ) (gs : List Gate) (o : ℕ) : ℕ → Prop
  | out (ho : o < gs.length) : Live n gs o o
  | read (k j : ℕ) (hk : k < gs.length) (hj : j < gs.length) :
      Live n gs o k → n + j ∈ (gs.get ⟨k, hk⟩).inputs → Live n gs o j

theorem Live.lt {n : ℕ} {gs : List Gate} {o j : ℕ} (h : Live n gs o j) : j < gs.length := by
  cases h with
  | out ho => exact ho
  | read k j hk hj _ _ => exact hj

theorem Live.read_by {n : ℕ} {gs : List Gate} {o j : ℕ} (h : Live n gs o j) (hjo : j ≠ o) :
    ∃ k hk, Live n gs o k ∧ n + j ∈ (gs.get ⟨k, hk⟩).inputs := by
  cases h with
  | out => exact absurd rfl hjo
  | read k _ hk hj hL hr => exact ⟨k, hk, hL, hr⟩

theorem Live.reads_live {n : ℕ} {gs : List Gate} {o k j : ℕ} (hk : Live n gs o k) (hj : j < gs.length)
    (hr : n + j ∈ (gs.get ⟨k, Live.lt hk⟩).inputs) : Live n gs o j := Live.read k j (Live.lt hk) hj hk hr

theorem wiresFrom_getD_take (gs : List Gate) (j : ℕ) (x : List Bool) (i : ℕ)
    (hi : i < (wiresFrom (gs.take j) x).length) :
    (wiresFrom gs x).getD i false = (wiresFrom (gs.take j) x).getD i false := by
  have h : wiresFrom gs x = wiresFrom (gs.drop j) (wiresFrom (gs.take j) x) := by
    conv_lhs => rw [show gs = gs.take j ++ gs.drop j from (List.take_append_drop j gs).symm, wiresFrom_append]
  rw [h]
  exact wiresFrom_getD_prefix _ _ i hi

theorem live_values {n : ℕ} (gs : List Gate) (o p : ℕ) (x y : List Bool) (hx : x.length = n) (hy : y.length = n)
    (hxy : ∀ i, i ≠ p → x.getD i false = y.getD i false)
    (hp : ∀ k hk, Live n gs o k → p ∉ (gs.get ⟨k, hk⟩).inputs) :
    ∀ j, j < gs.length → Live n gs o j →
      (wiresFrom gs x).getD (n + j) false = (wiresFrom gs y).getD (n + j) false := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j IH =>
    intro hj hL
    rw [wire_formula gs n x hx j hj, wire_formula gs n y hy j hj]
    have hmap : (gs[j]).inputs.map (fun i => (wiresFrom (gs.take j) x).getD i false)
        = (gs[j]).inputs.map (fun i => (wiresFrom (gs.take j) y).getD i false) := by
      apply List.map_congr_left
      intro i hi
      by_cases hilt : i < n
      · by_cases hip : i = p
        · subst hip; exact absurd hi (hp j hj hL)
        · rw [wiresFrom_getD_prefix _ x i (by rw [hx]; omega), wiresFrom_getD_prefix _ y i (by rw [hy]; omega)]
          exact hxy i hip
      · obtain ⟨j', rfl⟩ : ∃ j', i = n + j' := ⟨i - n, by omega⟩
        have hlenx : (wiresFrom (gs.take j) x).length = n + j := by
          rw [length_wiresFrom, List.length_take, min_eq_left (by omega), hx]
        have hleny : (wiresFrom (gs.take j) y).length = n + j := by
          rw [length_wiresFrom, List.length_take, min_eq_left (by omega), hy]
        by_cases hj' : j' < j
        · have hLj' : Live n gs o j' := Live.reads_live hL (by omega) hi
          rw [← wiresFrom_getD_take gs j x _ (by rw [hlenx]; omega),
            ← wiresFrom_getD_take gs j y _ (by rw [hleny]; omega)]
          exact IH j' hj' (by omega) hLj'
        · rw [List.getD_eq_default _ _ (by rw [hlenx]; omega), List.getD_eq_default _ _ (by rw [hleny]; omega)]
    rw [hmap]

theorem counting (gs : List Gate)
    (hM : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (o : ℕ) (ho : o < gs.length)
    (hess : ∀ p, p < 10 → ∃ k hk, Live 10 gs o k ∧ p ∈ (gs.get ⟨k, hk⟩).inputs) :
    9 ≤ gs.length := by
  classical
  obtain ⟨L, hLmem⟩ : ∃ L : Finset ℕ, ∀ j, j ∈ L ↔ Live 10 gs o j :=
    ⟨(Finset.range gs.length).filter (fun j => decide (Live 10 gs o j)), fun j => by
      rw [Finset.mem_filter, Finset.mem_range, decide_eq_true_iff]
      exact ⟨fun h => h.2, fun h => ⟨Live.lt h, h⟩⟩⟩
  have hlt : ∀ k ∈ L, k < gs.length := fun k hk => Live.lt ((hLmem k).1 hk)
  have hoL : o ∈ L := (hLmem o).2 (Live.out ho)
  obtain ⟨R, hRdef⟩ : ∃ R : Finset ℕ,
      R = L.attach.biUnion (fun k => ((gs.get ⟨k.val, hlt k.val k.property⟩).inputs).toFinset) :=
    ⟨L.attach.biUnion (fun k => ((gs.get ⟨k.val, hlt k.val k.property⟩).inputs).toFinset), rfl⟩
  have hRle : R.card ≤ 2 * L.card := by
    rw [hRdef]
    calc (L.attach.biUnion (fun k => ((gs.get ⟨k.val, hlt k.val k.property⟩).inputs).toFinset)).card
        ≤ ∑ k ∈ L.attach, ((gs.get ⟨k.val, hlt k.val k.property⟩).inputs).toFinset.card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ L.attach, 2 := Finset.sum_le_sum (fun k _ =>
          le_trans (List.toFinset_card_le _) (hM _ (List.get_mem _ _)).2)
      _ = 2 * L.card := by rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, Nat.mul_comm]
  obtain ⟨E, hEdef⟩ : ∃ E : Finset ℕ, E = Finset.range 10 ∪ (L.erase o).image (fun j => 10 + j) :=
    ⟨Finset.range 10 ∪ (L.erase o).image (fun j => 10 + j), rfl⟩
  have hdisj : Disjoint (Finset.range 10) ((L.erase o).image (fun j => 10 + j)) := by
    rw [Finset.disjoint_right]
    intro a ha hb
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    have := Finset.mem_range.mp hb; omega
  have hEcard : E.card = 10 + (L.card - 1) := by
    rw [hEdef, Finset.card_union_of_disjoint hdisj, Finset.card_range,
      Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_erase_of_mem hoL]
  have hER : E ⊆ R := by
    rw [hEdef]
    intro a ha
    rw [Finset.mem_union] at ha
    rcases ha with ha | ha
    · rw [Finset.mem_range] at ha
      obtain ⟨k, hk, hLk, hmem⟩ := hess a ha
      rw [hRdef]
      exact Finset.mem_biUnion.mpr ⟨⟨k, (hLmem k).2 hLk⟩, Finset.mem_attach _ _, List.mem_toFinset.mpr hmem⟩
    · rw [Finset.mem_image] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      rw [Finset.mem_erase] at hj
      obtain ⟨k, hk, hLk, hmem⟩ := ((hLmem j).1 hj.2).read_by hj.1
      rw [hRdef]
      exact Finset.mem_biUnion.mpr ⟨⟨k, (hLmem k).2 hLk⟩, Finset.mem_attach _ _, List.mem_toFinset.mpr hmem⟩
  have hcard := Finset.card_le_card hER
  have hLle : L.card ≤ gs.length := by
    have hsub : L ⊆ Finset.range gs.length := fun k hk => Finset.mem_range.mpr (hlt k hk)
    calc L.card ≤ (Finset.range gs.length).card := Finset.card_le_card hsub
      _ = gs.length := Finset.card_range _
  have hpos : 1 ≤ L.card := Finset.card_pos.mpr ⟨o, hoL⟩
  omega

theorem ten_len_oneEach (u v : Fin 5) : (oneEach u v).length = 10 := by simp [oneEach]

theorem output_is_input {C : Circuit}
    (hR : Represents (fun u v : Fin 5 => (31491105 : ℕ).testBit (5 * u.val + v.val)) C) (h : C.output < 10) : False := by
  have hev : ∀ u v : Fin 5, (oneEach u v).getD C.output false = (31491105 : ℕ).testBit (5 * u.val + v.val) := by
    intro u v
    rw [← wiresFrom_getD_prefix C.gates (oneEach u v) C.output (by rw [ten_len_oneEach]; omega), ← eval_eq]
    exact hR u v
  have hcon : ∀ k : ℕ, k < 10 → ∃ p q : Fin 5 × Fin 5,
      (oneEach p.1 p.2).getD k false = (oneEach q.1 q.2).getD k false ∧
      (31491105 : ℕ).testBit (5 * p.1.val + p.2.val) = true ∧
      (31491105 : ℕ).testBit (5 * q.1.val + q.2.val) = false := by
    intro k hk; interval_cases k <;> decide
  obtain ⟨p, q, hbit, hp, hq⟩ := hcon C.output h
  have hEq : (31491105 : ℕ).testBit (5 * p.1.val + p.2.val) = (31491105 : ℕ).testBit (5 * q.1.val + q.2.val) := by
    rw [← hev p.1 p.2, ← hev q.1 q.2, hbit]
  rw [hp, hq] at hEq
  exact Bool.noConfusion hEq

theorem essential {gs : List Gate} (hop : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    {o p : ℕ} (ho : o < gs.length) (x y z : List Bool) (h10 : x.length = 10 ∧ y.length = 10 ∧ z.length = 10)
    (hxz : ∀ i, i ≠ p → x.getD i false = z.getD i false)
    (hzy : ∀ i, z.getD i false = true → y.getD i false = true)
    (hval : (wiresFrom gs x).getD (10 + o) false = true ∧ (wiresFrom gs y).getD (10 + o) false = false) :
    ∃ k hk, Live 10 gs o k ∧ p ∈ (gs.get ⟨k, hk⟩).inputs := by
  by_contra hcon
  have hno : ∀ k hk, Live 10 gs o k → p ∉ (gs.get ⟨k, hk⟩).inputs := fun k hk hL hmem => hcon ⟨k, hk, hL, hmem⟩
  have h1 := live_values gs o p x z h10.1 h10.2.2 hxz hno o ho (Live.out ho)
  have h3 := eval_mono gs hop z y (by rw [h10.2.1, h10.2.2]) hzy (10 + o) (by rw [← h1]; exact hval.1)
  rw [h3] at hval
  exact Bool.noConfusion hval.2

theorem off_ten {p : ℕ} {x z : List Bool} (hx : x.length = 10) (hz : z.length = 10)
    (h : ∀ i : Fin 10, i.val ≠ p → x.getD i.val false = z.getD i.val false) :
    ∀ i, i ≠ p → x.getD i false = z.getD i false := by
  intro i hi
  by_cases hilt : i < 10
  · exact h ⟨i, hilt⟩ hi
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

theorem le_ten {z y : List Bool} (hz : z.length = 10) (hy : y.length = 10)
    (h : ∀ i : Fin 10, z.getD i.val false = true → y.getD i.val false = true) :
    ∀ i, z.getD i false = true → y.getD i false = true := by
  intro i hi
  by_cases hilt : i < 10
  · exact h ⟨i, hilt⟩ hi
  · rw [List.getD_eq_default _ _ (by omega)] at hi; exact absurd hi (by simp)

theorem essential_oh {C : Circuit} {o : ℕ} (ho : o < C.gates.length) (hM : Monotone2 C) (p : ℕ)
    (u v u' v' : Fin 5) (z : List Bool) (hz : z.length = 10)
    (hxz : ∀ i : Fin 10, i.val ≠ p → (oneEach u v).getD i.val false = z.getD i.val false)
    (hzy : ∀ i : Fin 10, z.getD i.val false = true → (oneEach u' v').getD i.val false = true)
    (hR : Represents (fun u v : Fin 5 => (31491105 : ℕ).testBit (5 * u.val + v.val)) C)
    (hAp : (31491105 : ℕ).testBit (5 * u.val + v.val) = true)
    (hAq : (31491105 : ℕ).testBit (5 * u'.val + v'.val) = false) (hCo : C.output = 10 + o) :
    ∃ k hk, Live 10 C.gates o k ∧ p ∈ (C.gates.get ⟨k, hk⟩).inputs :=
  essential (fun g hg => (hM g hg).1) ho (oneEach u v) (oneEach u' v') z
    ⟨ten_len_oneEach u v, ten_len_oneEach u' v', hz⟩
    (off_ten (ten_len_oneEach u v) hz hxz) (le_ten hz (ten_len_oneEach u' v') hzy)
    ⟨(by rw [← hCo, ← eval_eq, hR u v]; exact hAp), (by rw [← hCo, ← eval_eq, hR u' v']; exact hAq)⟩

def zRow (v : Fin 5) : List Bool := List.ofFn (fun _ : Fin 5 => false) ++ List.ofFn (fun j : Fin 5 => decide (j = v))
def zCol (u : Fin 5) : List Bool := List.ofFn (fun i : Fin 5 => decide (i = u)) ++ List.ofFn (fun _ : Fin 5 => false)
theorem zRow_len (v : Fin 5) : (zRow v).length = 10 := by simp [zRow]
theorem zCol_len (u : Fin 5) : (zCol u).length = 10 := by simp [zCol]

end LowerBound

end PEqualNP.Outside.L_meta_20837_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents PEqualNP.Outside.L_meta_20837_aux in
theorem PEqualNP.Outside.L_meta_20837 : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 5 => (31491105 : ℕ).testBit (5 * u.val + v.val)) 9 ∧ ¬ PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 5 => (31491105 : ℕ).testBit (5 * u.val + v.val)) 8 := by
  refine ⟨⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [6, 7]⟩,
      ⟨.or, [14, 8]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [4, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩, ?_, by decide, by decide⟩, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro ⟨C, hM, hS, hR⟩
    by_cases h1 : C.output < 10
    · exact output_is_input hR h1
    · by_cases h2 : C.output < 10 + C.gates.length
      · have hCo : C.output = 10 + (C.output - 10) := by omega
        have hess : ∀ p, p < 10 → ∃ k hk, Live 10 C.gates (C.output - 10) k ∧ p ∈ (C.gates.get ⟨k, hk⟩).inputs := by
          intro p hp
          obtain ⟨q, rfl⟩ : ∃ q : Fin 10, q.val = p := ⟨⟨p, hp⟩, rfl⟩
          fin_cases q
          · exact essential_oh (by omega) hM 0 (0 : Fin 5) 0 (4 : Fin 5) 0 (zRow 0) (zRow_len 0) (by decide) (by decide) hR (by decide) (by decide) hCo
          · exact essential_oh (by omega) hM 1 (1 : Fin 5) 0 (4 : Fin 5) 0 (zRow 0) (zRow_len 0) (by decide) (by decide) hR (by decide) (by decide) hCo
          · exact essential_oh (by omega) hM 2 (2 : Fin 5) 0 (4 : Fin 5) 0 (zRow 0) (zRow_len 0) (by decide) (by decide) hR (by decide) (by decide) hCo
          · exact essential_oh (by omega) hM 3 (3 : Fin 5) 0 (4 : Fin 5) 0 (zRow 0) (zRow_len 0) (by decide) (by decide) hR (by decide) (by decide) hCo
          · exact essential_oh (by omega) hM 4 (4 : Fin 5) (1 : Fin 5) (0 : Fin 5) (1 : Fin 5) (zRow 1) (zRow_len 1) (by decide) (by decide) hR (by decide) (by decide) hCo
          · exact essential_oh (by omega) hM 5 (0 : Fin 5) 0 (0 : Fin 5) (1 : Fin 5) (zCol 0) (zCol_len 0) (by decide) (by decide) hR (by decide) (by decide) hCo
          · exact essential_oh (by omega) hM 6 (4 : Fin 5) (1 : Fin 5) (4 : Fin 5) 0 (zCol 4) (zCol_len 4) (by decide) (by decide) hR (by decide) (by decide) hCo
          · exact essential_oh (by omega) hM 7 (4 : Fin 5) (2 : Fin 5) (4 : Fin 5) 0 (zCol 4) (zCol_len 4) (by decide) (by decide) hR (by decide) (by decide) hCo
          · exact essential_oh (by omega) hM 8 (4 : Fin 5) (3 : Fin 5) (4 : Fin 5) 0 (zCol 4) (zCol_len 4) (by decide) (by decide) hR (by decide) (by decide) hCo
          · exact essential_oh (by omega) hM 9 (4 : Fin 5) (4 : Fin 5) (4 : Fin 5) 0 (zCol 4) (zCol_len 4) (by decide) (by decide) hR (by decide) (by decide) hCo
        have hcount := counting C.gates hM (C.output - 10) (by omega) hess
        simp only [Circuit.size] at hS
        omega
      · have hfalse : C.eval (oneEach (0 : Fin 5) (0 : Fin 5)) = false := by
          rw [eval_eq]
          exact List.getD_eq_default _ _ (by rw [length_wiresFrom, ten_len_oneEach]; omega)
        have htrue := hR 0 0
        rw [hfalse] at htrue
        norm_num at htrue
