import OMAStatements.S_mo_288210
import Mathlib

/-!
Write `N M` for the Calkin-Wilf node with binary index `M`, so `cw n = N (n+1)`,
`N (2m) = step false (N m)` and `N (2m+1) = step true (N m)`.  Each row is mapped onto itself by the
mirror symmetry: for every `m ≥ 1` there is `a` in the same row with `N a = swap (N m)`.
If `N m = (c,d)`, explicit collinear triples ending at `N M`, according to the last bits of `M`:
`00`: `N m, N 2m, N 4m`; `11`: `N m, N (2m+1), N (4m+3)`; `001`: `N (2m+1), N (4m+1), N (8m+1)`;
`110`: `N 2m, N (4m+2), N (8m+6)`; `101`: `N a, N (4a+1), N (8m+5)`; `010`: `N a, N (4a+2), N (8m+2)`.
The remaining indices `n = 0, 1, 2, 4, 5` are checked by computation.
-/

open OMA.S_mo_288210 in
theorem OMA.solution : type_of% @OMA.S_mo_288210.main := by
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ → ℤ × ℤ, ∀ M, N M = applyWord (bits M).tail (1, 1) :=
    ⟨_, fun _ => rfl⟩
  have hcw' : ∀ i M, i + 1 = M → cw i = N M := by
    intro i M h
    rw [hNdef, ← h]
    rfl
  have hrec : ∀ k, bits (k + 1) = bits ((k + 1) / 2) ++ [((k + 1) % 2 == 1)] := by
    intro k
    rw [bits]
  have hb0 : bits 0 = [] := by rw [bits]
  have hb1 : bits 1 = [true] := by
    have h : bits 1 = bits 0 ++ [true] := hrec 0
    rw [h, hb0, List.nil_append]
  have hN1 : N 1 = (1, 1) := by
    rw [hNdef, hb1]
    rfl
  have happ : ∀ (w : List Bool) (b : Bool) (p : ℤ × ℤ),
      applyWord (w ++ [b]) p = step b (applyWord w p) := by
    intro w b
    induction w with
    | nil => intro p; rfl
    | cons a w ih => intro p; exact ih (step a p)
  have hNrec : ∀ M, 2 ≤ M → N M = step (M % 2 == 1) (N (M / 2)) := by
    intro M hM
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, (k + 1) / 2 = j + 1 := ⟨(k + 1) / 2 - 1, by omega⟩
    have hne : bits ((k + 1) / 2) ≠ [] := by
      rw [hj, hrec j]
      simp
    rw [hNdef, hNdef, hrec k, List.tail_append_singleton_of_ne_nil hne, happ]
  have hE : ∀ m, 1 ≤ m → N (2 * m) = step false (N m) := by
    intro m hm
    have h1 : 2 * m / 2 = m := by omega
    have h2 : 2 * m % 2 = 0 := by omega
    rw [hNrec (2 * m) (by omega)]
    simp only [h1, h2]
    rfl
  have hO : ∀ m, 1 ≤ m → N (2 * m + 1) = step true (N m) := by
    intro m hm
    have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    rw [hNrec (2 * m + 1) (by omega)]
    simp only [h1, h2]
    rfl
  have hsw : ∀ (b : Bool) (p : ℤ × ℤ), step (!b) p.swap = (step b p).swap := by
    intro b p
    cases b
    · exact Prod.ext (add_comm _ _) rfl
    · exact Prod.ext rfl (add_comm _ _)
  have hmir : ∀ m, 1 ≤ m → ∃ a, N a = (N m).swap ∧ m < 2 * a ∧ a < 2 * m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
      · obtain ⟨a, ha, h1, h2⟩ := ih k (by omega) (by omega)
        refine ⟨2 * a + 1, ?_, by omega, by omega⟩
        rw [hk, hO a (by omega), hE k (by omega), ha]
        exact hsw false (N k)
      · rcases Nat.eq_zero_or_pos k with h0 | hpos
        · have hm1 : m = 1 := by omega
          subst hm1
          exact ⟨1, by rw [hN1, Prod.swap_prod_mk], by omega, by omega⟩
        · obtain ⟨a, ha, h1, h2⟩ := ih k (by omega) (by omega)
          refine ⟨2 * a, ?_, by omega, by omega⟩
          rw [hk, hE a (by omega), hO k hpos, ha]
          exact hsw true (N k)
  have hsF : ∀ c d : ℤ, step false (c, d) = (c, c + d) := fun _ _ => rfl
  have hsT : ∀ c d : ℤ, step true (c, d) = (c + d, d) := fun _ _ => rfl
  obtain ⟨L, hL⟩ : ∃ L : List (ℤ × ℤ), L = [(1, 1), (1, 2), (2, 1), (1, 3), (3, 2), (2, 3)] :=
    ⟨_, rfl⟩
  have hcwL : ∀ k < 6, cw k = L.getD k (0, 0) := by
    intro k hk
    interval_cases k
    · rw [hcw' 0 1 rfl, hN1, hL]
      rfl
    · rw [hcw' 1 (2 * 1) rfl, hE 1 le_rfl, hN1, hL]
      rfl
    · rw [hcw' 2 (2 * 1 + 1) rfl, hO 1 le_rfl, hN1, hL]
      rfl
    · rw [hcw' 3 (2 * 2) rfl, hE 2 (by norm_num), hE 1 le_rfl, hN1, hL]
      rfl
    · rw [hcw' 4 (2 * 2 + 1) rfl, hO 2 (by norm_num), hE 1 le_rfl, hN1, hL]
      rfl
    · rw [hcw' 5 (2 * 3) rfl, hE 3 (by norm_num), hO 1 le_rfl, hN1, hL]
      rfl
  have key : ∀ n i j : Fin 6, (n : ℕ) ≠ 3 → (i : ℕ) < j → (j : ℕ) < n →
      ¬ (((L.getD j (0, 0)).1 - (L.getD i (0, 0)).1) * ((L.getD n (0, 0)).2 - (L.getD i (0, 0)).2) =
        ((L.getD j (0, 0)).2 - (L.getD i (0, 0)).2) * ((L.getD n (0, 0)).1 - (L.getD i (0, 0)).1)) := by
    subst hL
    decide
  intro n
  constructor
  · rintro ⟨i, j, hij, hjn, hcol⟩ hn
    have hn6 : n < 6 ∧ n ≠ 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      omega
    unfold Col at hcol
    rw [hcwL i (by omega), hcwL j (by omega), hcwL n hn6.1] at hcol
    exact key ⟨n, hn6.1⟩ ⟨i, by omega⟩ ⟨j, by omega⟩ hn6.2 hij hjn hcol
  · intro hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    obtain ⟨h0, h1, h2, h4, h5⟩ := hn
    have hr : (n + 1) % 4 = 0 ∨ (n + 1) % 4 = 3 ∨ (n + 1) % 8 = 1 ∨ (n + 1) % 8 = 5 ∨
        (n + 1) % 8 = 2 ∨ (n + 1) % 8 = 6 := by omega
    rcases hr with hr | hr | hr | hr | hr | hr
    · -- suffix 00
      obtain ⟨m, hm1, hM⟩ : ∃ m, 1 ≤ m ∧ n + 1 = 2 * (2 * m) := ⟨(n + 1) / 4, by omega, by omega⟩
      refine ⟨m - 1, 2 * m - 1, by omega, by omega, ?_⟩
      rw [hcw' (m - 1) m (by omega), hcw' (2 * m - 1) (2 * m) (by omega), hcw' n _ hM,
        hE (2 * m) (by omega), hE m hm1]
      generalize N m = p
      obtain ⟨c, d⟩ := p
      simp only [hsF, Col]
      ring
    · -- suffix 11
      obtain ⟨m, hm1, hM⟩ : ∃ m, 1 ≤ m ∧ n + 1 = 2 * (2 * m + 1) + 1 :=
        ⟨(n + 1) / 4, by omega, by omega⟩
      refine ⟨m - 1, 2 * m, by omega, by omega, ?_⟩
      rw [hcw' (m - 1) m (by omega), hcw' (2 * m) (2 * m + 1) (by omega), hcw' n _ hM,
        hO (2 * m + 1) (by omega), hO m hm1]
      generalize N m = p
      obtain ⟨c, d⟩ := p
      simp only [hsT, Col]
      ring
    · -- suffix 001
      obtain ⟨m, hm1, hM⟩ : ∃ m, 1 ≤ m ∧ n + 1 = 2 * (2 * (2 * m)) + 1 :=
        ⟨(n + 1) / 8, by omega, by omega⟩
      refine ⟨2 * m, 4 * m, by omega, by omega, ?_⟩
      rw [hcw' (2 * m) (2 * m + 1) (by omega), hcw' (4 * m) (2 * (2 * m) + 1) (by omega),
        hcw' n _ hM, hO (2 * (2 * m)) (by omega), hE (2 * m) (by omega), hO (2 * m) (by omega),
        hE m hm1, hO m hm1]
      generalize N m = p
      obtain ⟨c, d⟩ := p
      simp only [hsF, hsT, Col]
      ring
    · -- suffix 101
      obtain ⟨m, hm1, hM⟩ : ∃ m, 1 ≤ m ∧ n + 1 = 2 * (2 * (2 * m + 1)) + 1 :=
        ⟨(n + 1) / 8, by omega, by omega⟩
      obtain ⟨a, ha, hma, ham⟩ := hmir m hm1
      refine ⟨a - 1, 4 * a, by omega, by omega, ?_⟩
      rw [hcw' (a - 1) a (by omega), hcw' (4 * a) (2 * (2 * a) + 1) (by omega), hcw' n _ hM,
        hO (2 * (2 * m + 1)) (by omega), hE (2 * m + 1) (by omega), hO m hm1,
        hO (2 * a) (by omega), hE a (by omega), ha]
      generalize N m = p
      obtain ⟨c, d⟩ := p
      simp only [Prod.swap_prod_mk, hsF, hsT, Col]
      ring
    · -- suffix 010
      obtain ⟨m, hm1, hM⟩ : ∃ m, 1 ≤ m ∧ n + 1 = 2 * (2 * (2 * m) + 1) :=
        ⟨(n + 1) / 8, by omega, by omega⟩
      obtain ⟨a, ha, hma, ham⟩ := hmir m hm1
      refine ⟨a - 1, 4 * a + 1, by omega, by omega, ?_⟩
      rw [hcw' (a - 1) a (by omega), hcw' (4 * a + 1) (2 * (2 * a + 1)) (by omega), hcw' n _ hM,
        hE (2 * (2 * m) + 1) (by omega), hO (2 * m) (by omega), hE m hm1,
        hE (2 * a + 1) (by omega), hO a (by omega), ha]
      generalize N m = p
      obtain ⟨c, d⟩ := p
      simp only [Prod.swap_prod_mk, hsF, hsT, Col]
      ring
    · -- suffix 110
      obtain ⟨m, hm1, hM⟩ : ∃ m, 1 ≤ m ∧ n + 1 = 2 * (2 * (2 * m + 1) + 1) :=
        ⟨(n + 1) / 8, by omega, by omega⟩
      refine ⟨2 * m - 1, 4 * m + 1, by omega, by omega, ?_⟩
      rw [hcw' (2 * m - 1) (2 * m) (by omega), hcw' (4 * m + 1) (2 * (2 * m + 1)) (by omega),
        hcw' n _ hM, hE (2 * (2 * m + 1) + 1) (by omega), hO (2 * m + 1) (by omega),
        hE (2 * m + 1) (by omega), hO m hm1, hE m hm1]
      generalize N m = p
      obtain ⟨c, d⟩ := p
      simp only [hsF, hsT, Col]
      ring
