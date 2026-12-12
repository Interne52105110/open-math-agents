import OMAStatements.S_mo_378139
import Mathlib

/-!
Remove one point from each set outside all earlier sets. Each set loses only finitely many points.
-/

theorem OMA.solution : type_of% @OMA.S_mo_378139.main := by
  intro A hi hf
  have pick (n : ℕ) : ∃ x ∈ A n, ∀ i < n, x ∉ A i := by
    have h := (Set.finite_Iio n).biUnion (t := fun i => A n ∩ A i)
      (fun i hi' => hf n i (ne_of_gt hi'))
    obtain ⟨x, hx, hn⟩ := ((hi n).sdiff h).nonempty
    exact ⟨x, hx, fun i hlt hxi => hn (Set.mem_iUnion₂.mpr ⟨i, hlt, hx, hxi⟩)⟩
  choose f hmem havoid using pick
  refine ⟨(Set.range f)ᶜ, ?_, fun n h => h (hmem n) ⟨n, rfl⟩⟩
  intro n
  apply ((hi n).sdiff ((Set.finite_Iic n).image f)).mono
  rintro x ⟨hx, hn⟩
  refine ⟨hx, ?_⟩
  rintro ⟨i, rfl⟩
  exact hn ⟨i, le_of_not_gt (fun h => havoid i n h hx), rfl⟩
