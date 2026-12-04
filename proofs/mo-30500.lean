import OMAStatements.S_mo_30500
import Mathlib

/-!
Cover the line by `U = (-∞, 1)` and `V = (0, ∞)`. Let `c` take the value `1` on the paths that
start at a point `≤ 0` and end at a point `≥ 1`, and `0` on all other paths, and let `d = 0`. A
path inside `U` ends below `1` and a path inside `V` starts above `0`, so `c` and `d` agree on
both. They differ on the path `t ↦ t`.
-/

open OMA.S_mo_30500 in
theorem OMA.solution : type_of% @OMA.S_mo_30500.main := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨Set.Iio 1, Set.Ioi 0,
    fun f => if f ⟨0, h0⟩ ≤ 0 ∧ 1 ≤ f ⟨1, h1⟩ then 1 else 0, fun _ => 0,
    isOpen_Iio, isOpen_Ioi, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge x 1 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · intro hcd
    have h2 := congrFun hcd ⟨fun t => t.val, continuous_subtype_val⟩
    simp at h2
  · funext f
    have hf : (f ⟨1, h1⟩).val < 1 := (f ⟨1, h1⟩).property
    show (if (f ⟨0, h0⟩).val ≤ 0 ∧ 1 ≤ (f ⟨1, h1⟩).val then (1 : ℤ) else 0) = 0
    rw [if_neg]
    rintro ⟨-, h⟩
    linarith
  · funext f
    have hf : 0 < (f ⟨0, h0⟩).val := (f ⟨0, h0⟩).property
    show (if (f ⟨0, h0⟩).val ≤ 0 ∧ 1 ≤ (f ⟨1, h1⟩).val then (1 : ℤ) else 0) = 0
    rw [if_neg]
    rintro ⟨h, -⟩
    linarith
