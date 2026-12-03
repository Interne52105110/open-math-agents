import OMAStatements.S_mo_434417
import Mathlib

/-!
(→) Sort the vertices by left endpoint; for each row take as cutoff the largest later index
whose left endpoint is at most the right endpoint of the row vertex.
(←) Use the position of a vertex as left endpoint and the cutoff of its row as right endpoint.
-/

theorem OMA.solution : type_of% @OMA.S_mo_434417.main := by
  intro n G
  constructor
  · rintro ⟨l, r, hlr, hadj⟩
    classical
    obtain ⟨e, he⟩ : ∃ e : Equiv.Perm (Fin n), Monotone (l ∘ e) := ⟨_, Tuple.monotone_sort l⟩
    have key : ∀ i : Fin n, ∃ m : Fin n, i ≤ m ∧ ∀ j, i < j → (j ≤ m ↔ l (e j) ≤ r (e i)) := by
      intro i
      have hi : i ∈ Finset.univ.filter (fun j : Fin n => i ≤ j ∧ l (e j) ≤ r (e i)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlr _⟩
      have hne : (Finset.univ.filter (fun j : Fin n => i ≤ j ∧ l (e j) ≤ r (e i))).Nonempty :=
        ⟨i, hi⟩
      refine ⟨Finset.max' _ hne, Finset.le_max' _ _ hi, fun j hj => ⟨fun hjm => ?_,
        fun hl => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.le, hl⟩)⟩⟩
      have hm := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2.2
      exact (he hjm).trans hm
    choose rr hrr1 hrr2 using key
    refine ⟨e, rr, hrr1, fun i j hij => ?_⟩
    rw [hadj (e i) (e j) (e.injective.ne (ne_of_lt hij)), hrr2 i j hij]
    exact ⟨fun h => h.2, fun h => ⟨(he hij.le).trans (hlr _), h⟩⟩
  · rintro ⟨e, r, hr, hadj⟩
    refine ⟨fun v => ((e.symm v : ℕ) : ℝ), fun v => ((r (e.symm v) : ℕ) : ℝ),
      fun v => Nat.cast_le.mpr (hr _), ?_⟩
    intro v w hvw
    obtain ⟨i, rfl⟩ := e.surjective v
    obtain ⟨j, rfl⟩ := e.surjective w
    simp only [Equiv.symm_apply_apply, Nat.cast_le, Fin.val_fin_le]
    have hij : i ≠ j := fun h => hvw (h ▸ rfl)
    rcases lt_or_gt_of_ne hij with h | h
    · rw [hadj i j h]
      exact ⟨fun hj => ⟨h.le.trans (hr j), hj⟩, fun hh => hh.2⟩
    · rw [G.adj_comm, hadj j i h]
      exact ⟨fun hj => ⟨hj, h.le.trans (hr i)⟩, fun hh => hh.1⟩
