import OMAStatements.S_mo_139549
import Mathlib

/-!
The two sums of `law vs` are 1 and `vs.length + 1` (induction on the list).
A plan from a nonempty set `s` adds exactly the vertices outside `s` (a walk from
`s` to a missing vertex has a boundary dart, which is a frontier edge), so its
length plus the size of `s` is the number of vertices. Plans exist by induction
on the number of missing vertices.
-/

open OMA.S_mo_139549 in
theorem OMA.solution : type_of% @OMA.S_mo_139549.main := by
  intro V _ _ G hG start
  have H1 : ∀ l : List (ℚ × ℕ),
      ((l.map (fun x : ℚ × ℕ => (x.1 / 2, 1 + 2 * x.2))).map Prod.fst).sum
        = (l.map Prod.fst).sum / 2 := by
    intro l
    induction l with
    | nil => simp
    | cons x t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  have H2 : ∀ l : List (ℚ × ℕ),
      ((l.map (fun x : ℚ × ℕ => (x.1 / 2, 1 + 2 * x.2))).map
        (fun x => x.1 * (x.2 : ℚ))).sum
        = (l.map Prod.fst).sum / 2 + (l.map (fun x => x.1 * (x.2 : ℚ))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      push_cast
      ring
  have hA : ∀ vs : List V, ((law vs).map Prod.fst).sum = 1 ∧
      ((law vs).map (fun x => x.1 * (x.2 : ℚ))).sum = (vs.length : ℚ) + 1 := by
    intro vs
    induction vs with
    | nil => simp [law]
    | cons v t ih =>
      have e : law (v :: t) = ((1 / 2 : ℚ), 1) ::
          (law t).map (fun x : ℚ × ℕ => (x.1 / 2, 1 + 2 * x.2)) := rfl
      rw [e]
      simp only [List.map_cons, List.sum_cons, H1, H2, ih.1, ih.2, List.length_cons]
      refine ⟨by norm_num, ?_⟩
      push_cast
      ring
  have hB : ∀ (vs : List V) (s : Finset V), s.Nonempty → Plan G s vs →
      vs.length + s.card = Fintype.card V := by
    intro vs
    induction vs with
    | nil =>
      intro s hs h
      have h' : ∀ v, ¬ Frontier G s v := h
      have hu : s = Finset.univ := by
        rw [Finset.eq_univ_iff_forall]
        intro v
        by_contra hv
        obtain ⟨u, hu⟩ := hs
        obtain ⟨w⟩ := hG.preconnected u v
        obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart (s : Set V) hu hv
        exact h' d.snd ⟨hd2, d.fst, hd1, d.adj⟩
      rw [hu, Finset.card_univ, List.length_nil, zero_add]
    | cons v vs ih =>
      intro s _ h
      have h' : Frontier G s v ∧ Plan G (insert v s) vs := h
      have := ih (insert v s) (Finset.insert_nonempty _ _) h'.2
      rw [Finset.card_insert_of_notMem h'.1.1] at this
      rw [List.length_cons]
      omega
  have hC : ∀ (k : ℕ) (s : Finset V), Fintype.card V - s.card = k → ∃ vs, Plan G s vs := by
    intro k
    induction k with
    | zero =>
      intro s hk
      by_cases h : ∃ v, Frontier G s v
      · obtain ⟨v, hv⟩ := h
        have hc := Finset.card_insert_of_notMem hv.1
        have hle := Finset.card_le_univ (insert v s)
        omega
      · exact ⟨[], (fun v hv => h ⟨v, hv⟩ : ∀ v, ¬ Frontier G s v)⟩
    | succ k ih =>
      intro s hk
      by_cases h : ∃ v, Frontier G s v
      · obtain ⟨v, hv⟩ := h
        have hc := Finset.card_insert_of_notMem hv.1
        have hle := Finset.card_le_univ (insert v s)
        obtain ⟨vs, hvs⟩ := ih (insert v s) (by omega)
        exact ⟨v :: vs, (⟨hv, hvs⟩ : Frontier G s v ∧ Plan G (insert v s) vs)⟩
      · exact ⟨[], (fun v hv => h ⟨v, hv⟩ : ∀ v, ¬ Frontier G s v)⟩
  refine ⟨hC _ {start} rfl, fun vs hvs => ?_⟩
  have hb := hB vs {start} (Finset.singleton_nonempty _) hvs
  rw [Finset.card_singleton] at hb
  obtain ⟨h1, h2⟩ := hA vs
  refine ⟨h1, ?_⟩
  rw [h2, ← hb, Nat.cast_add, Nat.cast_one]
