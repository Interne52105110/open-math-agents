import OMAStatements.S_mo_194606

/-!
The statement fails for `n = 13`: the thirteenth prime is `41`, and
`41# = 2 · 3 · 5 · 7 · 11 · 13 · 17 · 19 · 23 · 29 · 31 · 37 · 41 = 304250263527210`
is larger than `13 ^ 13 = 302875106592253`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194606.main) := by
  intro h
  have h13 := h 13 (by norm_num)
  have hc : Nat.count Nat.Prime 41 = 12 := by
    norm_num [Nat.count_succ]
  have hn : Nat.nth Nat.Prime 12 = 41 := by
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  have hp : primorial 41 = 304250263527210 := by
    unfold primorial
    rw [Finset.prod_filter]
    norm_num [Finset.prod_range_succ]
  rw [show 13 - 1 = 12 from rfl, hn, hp] at h13
  norm_num at h13
