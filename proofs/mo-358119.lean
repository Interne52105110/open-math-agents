import OMAStatements.S_mo_358119
import Mathlib

/-!
Residues modulo two and three force every admissible set containing zero
in this range into one of two maximal sets. Explicit shifts suffice for
each small prime, leaving a finite count.
-/

open OMA.S_mo_358119 Classical in
theorem OMA.solution : type_of% @OMA.S_mo_358119.main := by
  have classify (S : Finset ℕ) (hb : ∀ x ∈ S, x < 9) (hz : 0 ∈ S) :
      Adm S ↔ S ⊆ {0, 2, 6, 8} ∨ S ⊆ {0, 4, 6} := by
    constructor
    · intro h
      obtain ⟨a, ha⟩ := h 2 (by decide)
      obtain ⟨b, hb'⟩ := h 3 (by decide)
      have ha0 := ha 0 hz
      have hb0 := hb' 0 hz
      by_cases h4 : 4 ∈ S
      · right
        have hb4 := hb' 4 h4
        intro x hx
        have := hb x hx
        have := ha x hx
        have := hb' x hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · left
        intro x hx
        have := hb x hx
        have := ha x hx
        have hn : x ≠ 4 := fun e => h4 (e ▸ hx)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
    · intro h q hq
      by_cases hbig : 10 ≤ q
      · exact ⟨1, fun x hx => Nat.not_dvd_of_pos_of_lt (by omega) (by have := hb x hx; omega)⟩
      have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
        interval_cases q <;> norm_num at *
      rcases h with h | h
      · refine ⟨if q = 3 then 2 else if q = 7 then 3 else 1, ?_⟩
        intro x hx
        have hm := h hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hq' with rfl | rfl | rfl | rfl <;>
          rcases hm with rfl | rfl | rfl | rfl <;> decide
      · refine ⟨if q = 2 ∨ q = 3 then 1 else 2, ?_⟩
        intro x hx
        have hm := h hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hq' with rfl | rfl | rfl | rfl <;>
          rcases hm with rfl | rfl | rfl <;> decide
  have reduce (n : ℕ) (hn : n ≤ 8) :
      ((Finset.range (n + 1)).powerset.filter (fun S =>
        0 ∈ S ∧ n ∈ S ∧ Adm S)) =
      ((Finset.range (n + 1)).powerset.filter (fun S =>
        0 ∈ S ∧ n ∈ S ∧ (S ⊆ {0, 2, 6, 8} ∨ S ⊆ {0, 4, 6}))) := by
    apply Finset.filter_congr
    intro S hS
    have hb : ∀ x ∈ S, x < 9 := by
      intro x hx
      have := Finset.mem_range.mp (Finset.mem_powerset.mp hS hx)
      omega
    by_cases hz : 0 ∈ S
    · rw [classify S hb hz]
    · simp [hz]
  rw [show 7 = 6 + 1 from rfl, show 9 = 8 + 1 from rfl, reduce 6 (by decide),
    reduce 8 (by decide)]
  decide +kernel
