import OMAStatements.S_mo_364575
import Mathlib

/-!
Take `f = 0`, `G n = {n}` (strong) and `H 0 = univ`, `H m = ∅` for `m ≠ 0`. `H` is lax, contains
every `G n` at `f n = 0`, and lies below every lax `K` with all `G n ⊆ K 0`, so it is the lax left
Kan extension; it is not strong since `H 0 ≠ {0}`. A strong `K` would have `K 0 = {0}` while
`G 1 = {1} ⊆ K 0`, which is impossible.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364575.main := by
  let G : OMA.S_mo_364575.Fam := fun n => {n}
  let H : OMA.S_mo_364575.Fam := fun m => if m = 0 then Set.univ else ∅
  refine ⟨0, G, H, ⟨rfl, fun a b => Set.singleton_add_singleton⟩,
    ⟨⟨by simp [H], fun a b => ?_⟩, fun n => by simp [H], fun K _ hK m => ?_⟩,
    fun hS => ?_, fun ⟨K, hK⟩ => ?_⟩
  · by_cases ha : a = 0
    · by_cases hb : b = 0
      · simp [H, ha, hb]
      · simp [H, hb]
    · simp [H, ha]
  · by_cases hm : m = 0
    · subst hm
      intro x _
      have := hK x (Set.mem_singleton x)
      rw [AddMonoidHom.zero_apply] at this
      exact this
    · simp [H, hm]
  · have h1 : (1 : ℤ) ∈ H 0 := by simp [H]
    rw [hS.1] at h1
    simp at h1
  · have h1 := hK.2.1 1 (Set.mem_singleton 1)
    rw [AddMonoidHom.zero_apply, hK.1.1] at h1
    simp at h1
