import OMAStatements.S_mo_199085
import Mathlib

/-!
Diagonalisation. For each `k` and bound `N` pick a word `W₁ k N` of length `≥ N` on which `A₁` and
`C₁ k` disagree (similarly `W₂` for `A₂`, `C₂ k`). Define `n` recursively by
`n (m + 1) = step (n m) + n m + 1 + |W (m / 2) (n m)|` (with `W₁` for even `m`, `W₂` for odd `m`),
and let `L` agree with `A₁` on the even intervals `[n (2k), n (2k+1))` and with `A₂` on the odd
ones. The interval `[n (2k), n (2k+1))` contains `W₁ k (n (2k))`, where `L` agrees with `A₁` but
not with `C₁ k`; similarly for `C₂ k`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_199085.main := by
  intro C₁ C₂ A₁ A₂ step h₁ h₂
  have e₁ : ∀ (k N : ℕ), ∃ w : List Bool, N ≤ w.length ∧ ¬(w ∈ A₁ ↔ w ∈ C₁ k) := by
    intro k N
    by_contra h
    exact h₁ k ⟨N, fun w hw => by
      by_contra h'
      exact h ⟨w, hw, h'⟩⟩
  have e₂ : ∀ (k N : ℕ), ∃ w : List Bool, N ≤ w.length ∧ ¬(w ∈ A₂ ↔ w ∈ C₂ k) := by
    intro k N
    by_contra h
    exact h₂ k ⟨N, fun w hw => by
      by_contra h'
      exact h ⟨w, hw, h'⟩⟩
  choose W₁ hW₁ using e₁
  choose W₂ hW₂ using e₂
  obtain ⟨n, hn0, hsucc⟩ : ∃ n : ℕ → ℕ, n 0 = 0 ∧ ∀ m, n (m + 1) = step (n m) + n m + 1 +
      (if Even m then (W₁ (m / 2) (n m)).length else (W₂ (m / 2) (n m)).length) :=
    ⟨fun m => Nat.rec (motive := fun _ => ℕ) 0 (fun m a => step a + a + 1 +
      (if Even m then (W₁ (m / 2) a).length else (W₂ (m / 2) a).length)) m, rfl, fun _ => rfl⟩
  have hmono : StrictMono n := strictMono_nat_of_lt_succ fun m => by
    rw [hsucc]
    omega
  have huniq : ∀ (m m' x : ℕ), n m ≤ x → x < n (m + 1) → n m' ≤ x → x < n (m' + 1) → m = m' := by
    intro m m' x h1 h2 h3 h4
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hmono.monotone (show m + 1 ≤ m' by omega)
      omega
    · have := hmono.monotone (show m' + 1 ≤ m by omega)
      omega
  have hL : ∀ (m : ℕ) (w : List Bool), n m ≤ w.length → w.length < n (m + 1) →
      (w ∈ {v : List Bool | ∀ m', n m' ≤ v.length → v.length < n (m' + 1) →
        (if Even m' then v ∈ A₁ else v ∈ A₂)} ↔ (if Even m then w ∈ A₁ else w ∈ A₂)) := by
    intro m w h1 h2
    constructor
    · intro h
      exact h m h1 h2
    · intro h m' h1' h2'
      obtain rfl := huniq m m' _ h1 h2 h1' h2'
      exact h
  have hEven : ∀ (k : ℕ) (w : List Bool), n (2 * k) ≤ w.length → w.length < n (2 * k + 1) →
      (w ∈ {v : List Bool | ∀ m', n m' ≤ v.length → v.length < n (m' + 1) →
        (if Even m' then v ∈ A₁ else v ∈ A₂)} ↔ w ∈ A₁) := fun k w h1 h2 =>
    (hL (2 * k) w h1 h2).trans (by rw [if_pos (even_two_mul k)])
  have hOdd : ∀ (k : ℕ) (w : List Bool), n (2 * k + 1) ≤ w.length → w.length < n (2 * k + 2) →
      (w ∈ {v : List Bool | ∀ m', n m' ≤ v.length → v.length < n (m' + 1) →
        (if Even m' then v ∈ A₁ else v ∈ A₂)} ↔ w ∈ A₂) := fun k w h1 h2 =>
    (hL (2 * k + 1) w h1 h2).trans (by rw [if_neg (Nat.not_even_two_mul_add_one k)])
  have hlt₁ : ∀ k, (W₁ k (n (2 * k))).length < n (2 * k + 1) := by
    intro k
    rw [hsucc, if_pos (even_two_mul k), show 2 * k / 2 = k by omega]
    omega
  have hlt₂ : ∀ k, (W₂ k (n (2 * k + 1))).length < n (2 * k + 2) := by
    intro k
    rw [show 2 * k + 2 = 2 * k + 1 + 1 by omega, hsucc (2 * k + 1),
      if_neg (Nat.not_even_two_mul_add_one k), show (2 * k + 1) / 2 = k by omega]
    omega
  refine ⟨n, {v : List Bool | ∀ m', n m' ≤ v.length → v.length < n (m' + 1) →
    (if Even m' then v ∈ A₁ else v ∈ A₂)}, hn0, hmono, fun k => ?_, hEven, hOdd,
    fun k h => ?_, fun k h => ?_⟩
  · rw [hsucc]
    omega
  · have hm := hEven k _ (hW₁ k (n (2 * k))).1 (hlt₁ k)
    rw [h] at hm
    exact (hW₁ k (n (2 * k))).2 hm.symm
  · have hm := hOdd k _ (hW₂ k (n (2 * k + 1))).1 (hlt₂ k)
    rw [h] at hm
    exact (hW₂ k (n (2 * k + 1))).2 hm.symm
