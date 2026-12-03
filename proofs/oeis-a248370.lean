import OMAStatements.S_oeis_a248370
import Mathlib

/-!
For n = 0 the claims follow from a 0 = 1 and a 1 = 3. For n ≥ 1, every a n is an odd prime ≥ 3
(induction). If a n + 2 is prime it belongs to the defining set (its residue is 2), so it bounds
a (n+1) from above, and parity excludes a n + 1. Otherwise, if a (n+1) ≤ 2 a n, its residue is
a (n+1) - a n, an even prime, hence 2, and a (n+1) = a n + 2 would be prime.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a248370.main := by
  intro a ha n
  obtain ⟨h0, h1, hl⟩ := ha
  have key : ∀ m : ℕ, 1 ≤ m → (a m).Prime ∧ 3 ≤ a m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        rw [h1]
        exact ⟨Nat.prime_three, le_refl 3⟩
      · obtain ⟨_, ih3⟩ := ih hk
        obtain ⟨hp, hlt, _⟩ := (hl k hk).1
        exact ⟨hp, by omega⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [h0, h1]
    exact ⟨fun _ => rfl, fun h => absurd Nat.prime_three h⟩
  · obtain ⟨hq, hq3⟩ := key n hn
    have hmin := (hl n hn).2
    obtain ⟨hp, hlt, hmod⟩ := (hl n hn).1
    have hqodd : a n % 2 = 1 := by
      rcases hq.eq_two_or_odd with h | h
      · omega
      · exact h
    have hpodd : a (n + 1) % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    constructor
    · intro h2
      have hr : (a n + 2) % a n = 2 := by
        rw [Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      have hm : a n + 2 ∈ {p : ℕ | p.Prime ∧ a n < p ∧ (p % a n).Prime} := by
        refine ⟨h2, by omega, ?_⟩
        rw [hr]
        exact Nat.prime_two
      have hle : a (n + 1) ≤ a n + 2 := hmin hm
      omega
    · intro h2
      by_contra hcon
      rw [not_lt] at hcon
      have hmodeq : a (n + 1) % a n = a (n + 1) - a n := by
        rw [Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmodeq] at hmod
      rcases hmod.eq_two_or_odd with h | h
      · have he : a (n + 1) = a n + 2 := by omega
        rw [he] at hp
        exact h2 hp
      · omega
