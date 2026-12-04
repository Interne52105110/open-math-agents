import OMAStatements.S_mo_324117
import Mathlib

/-!
Induction on words. `run w i` has positive entries summing to `i + w.length`; its first entry is
at least `i`, which makes `run · i` injective (compare head letters). Surjectivity: a composition
`x :: rest` is reached from `replicate (x - i) true ++ false :: w'` where `w'` reaches `rest` from 1.
-/

open OMA.S_mo_324117 in
theorem OMA.solution : type_of% @OMA.S_mo_324117.main := by
  have r0 : ∀ i, run [] i = [i] := fun i => by simp [run]
  have rt : ∀ w i, run (true :: w) i = run w (i + 1) := fun w i => by simp [run]
  have rf : ∀ w i, run (false :: w) i = i :: run w 1 := fun w i => by simp [run]
  have hM : ∀ (w : List Bool) (i : ℕ), 0 < i →
      (∀ x ∈ run w i, 0 < x) ∧ (run w i).sum = i + w.length := by
    intro w
    induction w with
    | nil =>
      intro i hi
      rw [r0]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [List.mem_singleton] at hx
        omega
      · rw [List.sum_cons, List.sum_nil, List.length_nil]
    | cons l w ih =>
      intro i hi
      cases l with
      | false =>
        rw [rf]
        obtain ⟨h1, h2⟩ := ih 1 one_pos
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [List.mem_cons] at hx
          rcases hx with hx | hx
          · omega
          · exact h1 x hx
        · rw [List.sum_cons, h2, List.length_cons]
          omega
      | true =>
        rw [rt]
        obtain ⟨h1, h2⟩ := ih (i + 1) (by omega)
        refine ⟨h1, ?_⟩
        rw [h2, List.length_cons]
        omega
  have hH : ∀ (w : List Bool) (i : ℕ), ∃ x rest, run w i = x :: rest ∧ i ≤ x := by
    intro w
    induction w with
    | nil => intro i; exact ⟨i, [], r0 i, le_rfl⟩
    | cons l w ih =>
      intro i
      cases l with
      | false => exact ⟨i, run w 1, rf w i, le_rfl⟩
      | true =>
        obtain ⟨x, rest, h, hx⟩ := ih (i + 1)
        exact ⟨x, rest, by rw [rt]; exact h, by omega⟩
  have hJ : ∀ (w w' : List Bool) (i : ℕ), run w i = run w' i → w = w' := by
    intro w
    induction w with
    | nil =>
      intro w' i h
      cases w' with
      | nil => rfl
      | cons l v =>
        exfalso
        cases l with
        | false =>
          obtain ⟨x, rest, hx, _⟩ := hH v 1
          rw [r0, rf, hx] at h
          simp at h
        | true =>
          obtain ⟨x, rest, hx, hle⟩ := hH v (i + 1)
          rw [r0, rt, hx] at h
          have := (List.cons.inj h).1
          omega
    | cons l v ih =>
      intro w' i h
      cases w' with
      | nil =>
        exfalso
        cases l with
        | false =>
          obtain ⟨x, rest, hx, _⟩ := hH v 1
          rw [r0, rf, hx] at h
          simp at h
        | true =>
          obtain ⟨x, rest, hx, hle⟩ := hH v (i + 1)
          rw [r0, rt, hx] at h
          have := (List.cons.inj h).1
          omega
      | cons l' v' =>
        cases l <;> cases l'
        · rw [rf, rf] at h
          rw [ih v' 1 (List.cons.inj h).2]
        · exfalso
          obtain ⟨x, rest, hx, hle⟩ := hH v' (i + 1)
          rw [rf, rt, hx] at h
          have := (List.cons.inj h).1
          omega
        · exfalso
          obtain ⟨x, rest, hx, hle⟩ := hH v (i + 1)
          rw [rt, rf, hx] at h
          have := (List.cons.inj h).1
          omega
        · rw [rt, rt] at h
          rw [ih v' (i + 1) h]
  have hT : ∀ (k : ℕ) (w : List Bool) (i : ℕ),
      run (List.replicate k true ++ w) i = run w (i + k) := by
    intro k
    induction k with
    | zero => intro w i; simp
    | succ k ih =>
      intro w i
      rw [List.replicate_succ, List.cons_append, rt, ih]
      congr 1
      omega
  have hS : ∀ (c : List ℕ) (x : ℕ), (∀ y ∈ c, 0 < y) → ∀ i, i ≤ x →
      ∃ w : List Bool, run w i = x :: c ∧ w.length + i = (x :: c).sum := by
    intro c
    induction c with
    | nil =>
      intro x _ i hix
      refine ⟨List.replicate (x - i) true, ?_, ?_⟩
      · have := hT (x - i) [] i
        rw [List.append_nil] at this
        rw [this, r0]
        congr 1
        omega
      · rw [List.length_replicate, List.sum_cons, List.sum_nil]
        omega
    | cons y rest ih =>
      intro x hpos i hix
      obtain ⟨w', hw', hlen⟩ := ih y (fun z hz => hpos z (List.mem_cons_of_mem _ hz)) 1
        (by have := hpos y (by simp); omega)
      refine ⟨List.replicate (x - i) true ++ false :: w', ?_, ?_⟩
      · rw [hT, rf, hw']
        congr 1
        omega
      · rw [List.length_append, List.length_replicate, List.length_cons, List.sum_cons]
        omega
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have hw' : w.length = n := hw
    obtain ⟨h1, h2⟩ := hM w 1 one_pos
    show (∀ x ∈ run w 1, 0 < x) ∧ (run w 1).sum = n + 1
    exact ⟨h1, by rw [h2]; omega⟩
  · intro w _ w' _ h
    exact hJ w w' 1 h
  · intro c hc
    obtain ⟨hpos, hsum⟩ := hc
    cases c with
    | nil => simp at hsum
    | cons x rest =>
      obtain ⟨w, hw, hlen⟩ := hS rest x (fun z hz => hpos z (List.mem_cons_of_mem _ hz)) 1
        (by have := hpos x (by simp); omega)
      exact ⟨w, by show w.length = n; omega, hw⟩
