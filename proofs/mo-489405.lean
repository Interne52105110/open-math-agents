import OMAStatements.S_mo_489405
import Mathlib

/-!
Enumerate the directed set and recursively take common lower bounds. Conversely use the sequence range.
-/

theorem OMA.solution : type_of% @OMA.S_mo_489405.main := by
  intro P _
  constructor
  · intro h D hD hc hd
    obtain ⟨f, hf⟩ := hc.exists_surjective hD
    have aux (x y : D) : ∃ z : D, z.val ≤ x.val ∧ z.val ≤ y.val := by
      obtain ⟨z, hz, hx, hy⟩ := hd x.val x.property y.val y.property
      exact ⟨⟨z, hz⟩, hx, hy⟩
    choose meet hm using aux
    let g : ℕ → D := Nat.rec (f 0) (fun n x => meet x (f n))
    obtain ⟨q, hq⟩ := h (fun n => (g n).val)
      (antitone_nat_of_succ_le fun n => (hm (g n) (f n)).1)
    refine ⟨q, fun d hd' => ?_⟩
    obtain ⟨n, hn⟩ := hf ⟨d, hd'⟩
    exact (hq (n + 1)).trans ((hm (g n) (f n)).2.trans (le_of_eq (congrArg Subtype.val hn)))
  · intro h f hf
    have hd : DirectedOn (· ≥ ·) (Set.range f) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ⟨_, Set.mem_range_self (max i j), hf (le_max_left _ _), hf (le_max_right _ _)⟩
    obtain ⟨q, hq⟩ := h _ (Set.range_nonempty f) (Set.countable_range f) hd
    exact ⟨q, fun n => hq _ (Set.mem_range_self n)⟩
