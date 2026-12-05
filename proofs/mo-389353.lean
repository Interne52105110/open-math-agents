import OMAStatements.S_mo_389353
import Mathlib

/-!
Write x = f^N z, b = V x, a = V (f x) and m for the bound min (min (r a) (r b)) ((b - a)/2).
Taking u = v = x gives 0 < m. The value a = V (f^(N+1) z) is not in V(Fix f), so
V p < a + r a implies V (f p) < a. Along a pseudoorbit starting at x, induction gives
V (y (i+1)) < a + m for all i: each step moves V by less than m from V (f (y i)) < a.
At the end y (n+1) = x gives b < a + m, while m ≤ (b - a)/2 and m > 0: contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_389353.main := by
  intro X _ _ f V _ _ _ z _ N hint r hr ε hε hδ
  rintro ⟨n, y, hy0, hyn, hy⟩
  obtain ⟨m, hm⟩ : ∃ m, m = min (min (r (V (f (f^[N] z)))) (r (V (f^[N] z))))
      ((V (f^[N] z) - V (f (f^[N] z))) / 2) := ⟨_, rfl⟩
  rw [← hm] at hδ
  have hm0 := hδ (f^[N] z) (f^[N] z) (by rw [dist_self]; exact hε)
  rw [sub_self, abs_zero] at hm0
  have h1 : m ≤ r (V (f (f^[N] z))) := by
    rw [hm]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have h2 : m ≤ (V (f^[N] z) - V (f (f^[N] z))) / 2 := by
    rw [hm]
    exact min_le_right _ _
  have ha : V (f (f^[N] z)) ∉ V '' {p | f p = p} := by
    intro hc
    apply hint (N + 1) (Nat.le_succ N) _ hc
    rw [Function.iterate_succ_apply']
    exact Set.right_mem_uIcc
  have hra := (hr _ ha).2
  have key : ∀ i, i ≤ n → V (y (i + 1)) < V (f (f^[N] z)) + m := by
    intro i
    induction i with
    | zero =>
      intro _
      have h := hδ _ _ (hy 0 (Nat.zero_le _))
      rw [hy0, abs_lt] at h
      linarith [h.1]
    | succ i ih =>
      intro hi
      have h3 := hra (y (i + 1)) (by linarith [ih (by omega)])
      have h := hδ _ _ (hy (i + 1) hi)
      rw [abs_lt] at h
      linarith [h.1]
  have h4 := key n le_rfl
  rw [hyn] at h4
  linarith
