import OMAStatements.S_mo_472465
import Mathlib

/-!
Forward: each element of transversal `c` at position `d` gives the cell (row index, column index);
the elements landing in a cell `p` inject into `A p.1 ∩ B p.2`. Backward: embed each cell's fibre
into the corresponding intersection; disjointness of the families forces equal images to come from
the same cell, so the combined map is injective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_472465.main := by
  intro I S _ _ _ _ A B m k hA hB
  constructor
  · rintro ⟨x, h⟩
    choose i j hi hj using h
    refine ⟨fun v => (i v.1 v.2, j v.1 v.2), fun c => (hi c).1, fun c => (hj c).1, ?_⟩
    intro p
    have key : ∀ v : {v : (c : Fin m) × Fin (k c) // (i v.1 v.2, j v.1 v.2) = p},
        x v.1 ∈ A p.1 ∩ B p.2 := by
      rintro ⟨⟨c, d⟩, hv⟩
      subst hv
      exact Finset.mem_inter.mpr ⟨(hi c).2 d, (hj c).2 d⟩
    have hle := Fintype.card_le_of_injective
      (fun v => (⟨x v.1, key v⟩ : ↥(A p.1 ∩ B p.2))) (by
        intro v w hvw
        exact Subtype.ext (x.injective (congrArg Subtype.val hvw)))
    exact hle.trans_eq (Fintype.card_coe _)
  · rintro ⟨cell, h1, h2, hcap⟩
    have hemb : ∀ p, Nonempty ({v // cell v = p} ↪ ↥(A p.1 ∩ B p.2)) := fun p =>
      Function.Embedding.nonempty_of_card_le ((hcap p).trans_eq (Fintype.card_coe _).symm)
    have e : ∀ p, {v // cell v = p} ↪ ↥(A p.1 ∩ B p.2) := fun p => Classical.choice (hemb p)
    let xf : ((c : Fin m) × Fin (k c)) → S := fun v => (e (cell v) ⟨v, rfl⟩ : S)
    have hmem : ∀ v, xf v ∈ A (cell v).1 ∧ xf v ∈ B (cell v).2 := fun v =>
      Finset.mem_inter.mp (e (cell v) ⟨v, rfl⟩).2
    have hgen : ∀ p v (hv : cell v = p), xf v = (e p ⟨v, hv⟩ : S) := by
      intro p v hv
      subst hv
      rfl
    have hinj : Function.Injective xf := by
      intro v w hvw
      have hc1 : (cell w).1 = (cell v).1 := by
        by_contra hne
        have hw : xf w ∈ A (cell v).1 := by
          rw [← hvw]
          exact (hmem v).1
        exact Finset.disjoint_left.mp (hA hne) (hmem w).1 hw
      have hc2 : (cell w).2 = (cell v).2 := by
        by_contra hne
        have hw : xf w ∈ B (cell v).2 := by
          rw [← hvw]
          exact (hmem v).2
        exact Finset.disjoint_left.mp (hB hne) (hmem w).2 hw
      have hcw : cell w = cell v := Prod.ext hc1 hc2
      have h3 : e (cell v) ⟨v, rfl⟩ = e (cell v) ⟨w, hcw⟩ :=
        Subtype.ext (by rw [← hgen (cell v) w hcw]; exact hvw)
      exact congrArg Subtype.val ((e (cell v)).injective h3)
    exact ⟨⟨xf, hinj⟩, fun c => ⟨fun d => (cell ⟨c, d⟩).1, fun d => (cell ⟨c, d⟩).2,
      ⟨h1 c, fun d => (hmem ⟨c, d⟩).1⟩, ⟨h2 c, fun d => (hmem ⟨c, d⟩).2⟩⟩⟩
