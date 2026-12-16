import OMAStatements.S_mo_152127
import Mathlib

/-!
Use primality to locate a divisible factor by list induction.
Only split multiplicative fibers can have a factor at least five.
-/

open OMA.S_mo_152127 in
theorem OMA.solution : type_of% @OMA.S_mo_152127.main := by
  intro p fs hp h5
  have small (n : ℕ) (hn : 1 ≤ n) (hlt : n < p) : ¬ p ∣ n :=
    fun h => hlt.not_ge (Nat.le_of_dvd hn h)
  have crit : ¬ p ∣ tamagawaProd fs ↔
      ∀ n hn, InList (.multSplit n hn) fs → ¬ p ∣ n := by
    induction fs with
    | nil => simp [tamagawaProd, InList, small 1 le_rfl (by omega)]
    | cons f fs ih =>
      rw [tamagawaProd]
      constructor
      · intro h n hn hm
        rw [InList] at hm
        rcases hm with he | ht
        · subst f
          exact fun hd => h (dvd_mul_of_dvd_left hd _)
        · exact ih.mp (fun hd => h (dvd_mul_of_dvd_right hd _)) n hn ht
      · intro h hd
        rcases hp.2 _ _ hd with hf | ht
        · cases f with
          | multSplit n hn => exact h n hn (Or.inl rfl) hf
          | _ =>
            apply small _ _ _ hf <;> simp only [tamagawaOf] <;> (try split) <;> omega
        · exact ih.mpr (fun n hn hm => h n hn (Or.inr hm)) ht
  exact ⟨crit, fun h => crit.mpr (fun n hn hm => small n hn (h n hn hm)),
    fun h => crit.mpr (fun n hn hm => False.elim (h _ hm trivial))⟩
