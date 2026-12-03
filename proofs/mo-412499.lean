import OMAStatements.S_mo_412499
import Mathlib

/-!
The four example counts are evaluated by the kernel. Upper bound: when the number of rows equals
the number `a` of available columns, `checks + n ≤ 2 n a!` by induction on the rows (each row costs at
most `n` and branches into at most `a` subproblems with `a - 1` columns). Lower bound: with every row
full, each of the `a` branches is explored, giving at least `n a!`. Singleton rows on distinct columns
cost exactly one check each.
-/

open OMA.S_mo_412499 in
theorem OMA.solution : type_of% @OMA.S_mo_412499.main := by
  refine ⟨fun n hn => ⟨?_, ?_, ?_⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  · intro rows hrows
    have key : ∀ (rows : List (Finset (Fin n))) (av : Finset (Fin n)),
        rows.length = av.card → checks rows av + n ≤ 2 * n * av.card.factorial := by
      intro rows
      induction rows with
      | nil =>
        intro av hav
        rw [checks, ← hav, List.length_nil, Nat.factorial_zero]
        omega
      | cons r rs ih =>
        intro av hav
        rw [List.length_cons] at hav
        have hr : r.card ≤ n := by
          have := r.card_le_univ
          rwa [Fintype.card_fin] at this
        have h1 : n ≤ 2 * n * rs.length.factorial := by
          have := rs.length.factorial_pos
          nlinarith
        obtain ⟨D, hD⟩ : ∃ D, D + n = 2 * n * rs.length.factorial := ⟨_, Nat.sub_add_cancel h1⟩
        have hX : ∀ c ∈ r ∩ av, checks rs (av.erase c) ≤ D := by
          intro c hc
          have := ih (av.erase c)
            (by rw [Finset.card_erase_of_mem (Finset.mem_inter.1 hc).2]; omega)
          rw [Finset.card_erase_of_mem (Finset.mem_inter.1 hc).2, ← hav, Nat.add_sub_cancel] at this
          omega
        have hS := Finset.sum_le_card_nsmul (r ∩ av) (fun c => checks rs (av.erase c)) D hX
        rw [smul_eq_mul] at hS
        have hk : (r ∩ av).card ≤ rs.length + 1 := by
          have : (r ∩ av).card ≤ av.card := Finset.card_le_card Finset.inter_subset_right
          omega
        have hkD := Nat.mul_le_mul_right D hk
        rw [checks, ← hav, Nat.factorial_succ]
        rcases Nat.eq_zero_or_pos rs.length with h0 | h0
        · have hS0 : ∑ c ∈ r ∩ av, checks rs (av.erase c) = 0 :=
            Finset.sum_eq_zero fun c _ => by rw [List.eq_nil_of_length_eq_zero h0, checks]
          rw [hS0, h0, Nat.factorial_zero]
          omega
        · have h2 : 2 * n * ((rs.length + 1) * rs.length.factorial) = (rs.length + 1) * (D + n) := by
            rw [hD]
            ring
          rw [h2]
          have hmn : n ≤ rs.length * n := Nat.le_mul_of_pos_left n h0
          nlinarith
    have := key rows Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]; exact hrows)
    rw [Finset.card_univ, Fintype.card_fin] at this
    show checks rows Finset.univ ≤ _
    omega
  · have low : ∀ (m : ℕ) (av : Finset (Fin n)), av.card = m + 1 →
        n * (m + 1).factorial ≤ checks (List.replicate (m + 1) Finset.univ) av := by
      intro m
      induction m with
      | zero =>
        intro av _
        show n * Nat.factorial 1 ≤ checks [Finset.univ] av
        simp [checks]
      | succ m ih =>
        intro av hav
        show n * (m + 1 + 1).factorial ≤
          checks (Finset.univ :: List.replicate (m + 1) Finset.univ) av
        rw [checks, Finset.univ_inter, Finset.card_univ, Fintype.card_fin]
        have h := Finset.card_nsmul_le_sum av
          (fun c => checks (List.replicate (m + 1) Finset.univ) (av.erase c))
          (n * (m + 1).factorial)
          (fun c hc => ih _ (by rw [Finset.card_erase_of_mem hc]; omega))
        rw [smul_eq_mul, hav] at h
        rw [Nat.factorial_succ]
        nlinarith
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have := low k Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]; exact hk)
    rw [← hk] at this
    exact this
  · have key : ∀ l : List (Fin n), l.Nodup → ∀ av : Finset (Fin n), (∀ x ∈ l, x ∈ av) →
        checks (l.map fun i => {i}) av = l.length := by
      intro l
      induction l with
      | nil =>
        intro _ _ _
        rfl
      | cons i l ih =>
        intro hnd av hsub
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, checks, Finset.card_singleton,
          Finset.singleton_inter_of_mem (hsub i (List.mem_cons.2 (Or.inl rfl))),
          Finset.sum_singleton,
          ih hnd.2 _ (fun x hx => Finset.mem_erase.2
            ⟨fun h => hnd.1 (by rw [← h]; exact hx), hsub x (List.mem_cons.2 (Or.inr hx))⟩),
          List.length_cons]
        omega
    show checks _ Finset.univ = n
    rw [key _ (List.nodup_finRange n) _ (fun x _ => Finset.mem_univ x), List.length_finRange]
