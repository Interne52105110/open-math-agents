import OMAStatements.S_mo_27763
import Mathlib

/-!
Closed form of `dispatch`: k chips starting with direction b send k/2 to each side, the odd
remainder going to the side chosen by b, and the rotor flips iff k is odd. With it, one step of
`routed` is literally one step of `split`, and induction on time concludes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_27763.main := by
  have hd : ∀ (k : ℕ) (b : Bool), OMA.S_mo_27763.dispatch k b =
      (k / 2 + (if b then 0 else k % 2), k / 2 + (if b then k % 2 else 0),
        if k % 2 = 0 then b else !b) := by
    intro k
    induction k with
    | zero => intro b; cases b <;> rfl
    | succ k ih =>
      intro b
      rw [OMA.S_mo_27763.dispatch, ih]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · have h1 : (k + 1) / 2 = k / 2 := by omega
        have h2 : (k + 1) % 2 = 1 := by omega
        cases b <;> simp [h, h1, h2]
      · have h1 : (k + 1) / 2 = k / 2 + 1 := by omega
        have h2 : (k + 1) % 2 = 0 := by omega
        cases b <;> simp [h, h1, h2]
  intro fresh coin c d t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [OMA.S_mo_27763.routed, OMA.S_mo_27763.split, ih]
    generalize OMA.S_mo_27763.split fresh coin c d t = pq
    obtain ⟨p, q⟩ := pq
    simp only [hd]
