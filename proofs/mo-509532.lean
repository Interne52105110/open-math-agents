import OMAStatements.S_mo_509532
import Mathlib

/-!
Choose a point in each set with gaps of at least two. The successors of the chosen points avoid them all.
-/

theorem OMA.solution : type_of% @OMA.S_mo_509532.main := by
  intro W h
  choose g hg hgt using fun n k => (h n).exists_gt (k + 1)
  let f : ℕ → ℕ := Nat.rec 0 (fun n x => g n x)
  have gap (n : ℕ) : f n + 1 < f (n + 1) := hgt n (f n)
  have hf : StrictMono f := strictMono_nat_of_lt_succ fun n => by
    have := gap n
    omega
  refine ⟨Set.range (fun n => f n + 1), Set.infinite_range_of_injective
    (fun i j e => hf.injective (Nat.add_right_cancel e)), ?_⟩
  intro n hn
  obtain ⟨m, hm⟩ := hn (show f (n + 1) ∈ W n from hg n (f n))
  change f m + 1 = f (n + 1) at hm
  rcases le_or_gt (n + 1) m with hle | hlt
  · have := hf.monotone hle
    omega
  · have := hf.monotone (show m ≤ n by omega)
    have := gap n
    omega
