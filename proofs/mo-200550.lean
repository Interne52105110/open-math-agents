import OMAStatements.S_mo_200550
import Mathlib

/-!
Soundness is immediate from the filter in `search`. For completeness, choose a word for each data
vector and take a bound exceeding every entry of the given candidate and every chosen word length;
words shorter than the bound are padded with `none`, which `reduceOption` removes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_200550.main := by
  intro data ⟨c0, hc0⟩
  refine ⟨?_, ?_⟩
  · intro b c hc x hx
    rw [OMA.S_mo_200550.search, Finset.mem_filter] at hc
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (hc.2 hx)
    exact ⟨_, hw⟩
  · have hpad : ∀ (W : List Bool) (b : ℕ), W.length ≤ b →
        ∃ w : Fin b → Option Bool, (List.ofFn w).reduceOption = W := by
      intro W
      induction W with
      | nil =>
        intro b _
        exact ⟨fun _ => none, by rw [List.ofFn_const, List.reduceOption_replicate_none]⟩
      | cons a W ih =>
        intro b hb
        rw [List.length_cons] at hb
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        obtain ⟨w, hw⟩ := ih b' (by omega)
        refine ⟨Fin.cons (some a) w, ?_⟩
        rw [List.ofFn_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        rw [List.reduceOption_cons_of_some, hw]
    have h' : ∀ x, ∃ w : List Bool, x ∈ data → OMA.S_mo_200550.recover c0 w = x := by
      intro x
      by_cases hx : x ∈ data
      · obtain ⟨w, hw⟩ := hc0 x hx
        exact ⟨w, fun _ => hw⟩
      · exact ⟨[], fun h => absurd h hx⟩
    choose W hW using h'
    obtain ⟨b, hb⟩ : ∃ b, b = (∑ i, ∑ j, (c0 i j).natAbs) + ∑ x ∈ data, (W x).length := ⟨_, rfl⟩
    have hentry : ∀ i j, (c0 i j).natAbs ≤ b := by
      intro i j
      have h1 : (c0 i j).natAbs ≤ ∑ j', (c0 i j').natAbs :=
        Finset.single_le_sum (f := fun j' => (c0 i j').natAbs) (fun _ _ => by positivity)
          (Finset.mem_univ j)
      have h2 : ∑ j', (c0 i j').natAbs ≤ ∑ i', ∑ j', (c0 i' j').natAbs :=
        Finset.single_le_sum (f := fun i' => ∑ j', (c0 i' j').natAbs) (fun _ _ => by positivity)
          (Finset.mem_univ i)
      omega
    have hlen : ∀ x ∈ data, (W x).length ≤ b := by
      intro x hx
      have h1 : (W x).length ≤ ∑ y ∈ data, (W y).length :=
        Finset.single_le_sum (f := fun y => (W y).length) (fun _ _ => by positivity) hx
      omega
    refine ⟨b, c0, ?_⟩
    rw [OMA.S_mo_200550.search, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_image]
      have h := hentry i j
      refine ⟨(c0 i j + b).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · omega
    · intro x hx
      rw [Finset.mem_image]
      obtain ⟨w, hw⟩ := hpad (W x) b (hlen x hx)
      exact ⟨w, Finset.mem_univ _, by rw [hw]; exact hW x hx⟩
