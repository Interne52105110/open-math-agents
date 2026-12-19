import OMAStatements.S_mo_199110
import Mathlib

/-!
Let t m be the image of the natural number m in K. Iterated addition satisfies
rep (f y) m = f (t m * y). If a = f x is torsion of order n, then t n * x is in the kernel,
hence so are all t m * (t n * x). The kernel is not everything (a is not e), so it is a finite
list, and two of these multiples coincide: t N * (t n * x) = 0 for some N > 0. As x is not 0,
some positive M has t M = 0, and then rep b M = e for every b = f z, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_199110.main := by
  intro K E _ add e f hf0 hadd hid hker htor hkill hsurj
  obtain ⟨t, ht0, htS⟩ : ∃ t : ℕ → K, t 0 = 0 ∧ ∀ m, t (m + 1) = t m + 1 :=
    ⟨fun m => Nat.rec (motive := fun _ => K) 0 (fun _ r => r + 1) m, rfl, fun _ => rfl⟩
  have hadd_t : ∀ a k : ℕ, t (a + k) = t a + t k := by
    intro a k
    induction k with
    | zero =>
      rw [Nat.add_zero, ht0]
      grind
    | succ k ih =>
      rw [← Nat.add_assoc, htS, htS, ih]
      grind
  have hrepf : ∀ (y : K) (m : ℕ), OMA.S_mo_199110.rep add e (f y) m = f (t m * y) := by
    intro y m
    induction m with
    | zero =>
      show e = f (t 0 * y)
      rw [ht0, show (0 : K) * y = 0 by grind, hf0]
    | succ m ih =>
      show add (OMA.S_mo_199110.rep add e (f y) m) (f y) = f (t (m + 1) * y)
      rw [ih, ← hadd, htS]
      congr 1
      grind
  have hrepe : ∀ m : ℕ, OMA.S_mo_199110.rep add e e m = e := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      show add (OMA.S_mo_199110.rep add e e m) e = e
      rw [ih, hid]
  have hkmul : ∀ y, f y = e → ∀ m : ℕ, f (t m * y) = e := by
    intro y hy m
    rw [← hrepf, hy, hrepe]
  have hfinal : ∀ M : ℕ, 0 < M → t M = 0 → False := by
    intro M hM htM
    obtain ⟨b, hb⟩ := hkill M hM
    obtain ⟨z, rfl⟩ := hsurj b
    apply hb
    rw [hrepf, htM, show (0 : K) * z = 0 by grind, hf0]
  obtain ⟨a, n, ha, hn, hrep⟩ := htor
  obtain ⟨x, rfl⟩ := hsurj a
  have hx : f (t n * x) = e := by
    rw [← hrepf]
    exact hrep
  rcases hker with hall | ⟨l, hl⟩
  · exact ha (hall x)
  · obtain ⟨m1, m2, hlt, heq⟩ := (List.finite_toSet l).exists_lt_map_eq_of_forall_mem
      (f := fun m : ℕ => t m * (t n * x))
      (fun m => by
        show t m * (t n * x) ∈ l
        exact hl _ (hkmul _ hx m))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have heq' : t m1 * (t n * x) = t (m1 + (d + 1)) * (t n * x) := heq
    rw [hadd_t] at heq'
    have hz : t (d + 1) * (t n * x) = 0 := by grind
    by_cases hN : t (d + 1) = 0
    · exact hfinal (d + 1) (Nat.succ_pos d) hN
    · by_cases hn' : t n = 0
      · exact hfinal n hn hn'
      · have hx0 : x = 0 := by grind
        exact ha (by rw [hx0, hf0])
