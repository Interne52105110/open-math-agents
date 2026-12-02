import OMAStatements.S_arxiv_2110_14008
import Mathlib

/-!
Write `t ξ`, `f ξ` for the two columns of the joint law. Since `t ξ = q * π ξ` and `f ξ ≥ 0`, each term
`max (π ξ - (t ξ + f ξ)) 0` is at most `(1 - q) * π ξ` (note `q ≤ 1` because the total mass is `1`). Summing
gives `1 - q`, which is the total mass of the column `f`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14008.main := by
  intro V _ joint π q hq
  obtain ⟨hj0, hj1⟩ := joint.2
  obtain ⟨hp0, hp1⟩ := π.2
  have hqdef : q = ∑ ξ, joint.val (ξ, true) := rfl
  have hsplit : (∑ ξ, joint.val (ξ, true)) + ∑ ξ, joint.val (ξ, false) = 1 := by
    rw [← hj1, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Fintype.sum_bool]
  have hf0 : 0 ≤ ∑ ξ, joint.val (ξ, false) := Finset.sum_nonneg fun ξ _ => hj0 _
  have hq1 : q ≤ 1 := by
    rw [hqdef]
    linarith
  calc (∑ ξ, max (π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false))) 0)
      ≤ ∑ ξ, (1 - q) * π.val ξ := by
        refine Finset.sum_le_sum fun ξ _ => max_le ?_ (mul_nonneg (by linarith) (hp0 ξ))
        have h1 := hj0 (ξ, false)
        have h2 : (1 - q) * π.val ξ = π.val ξ - q * π.val ξ := by ring
        rw [hq ξ, h2]
        linarith
    _ = 1 - q := by rw [← Finset.mul_sum, hp1, mul_one]
    _ = ∑ ξ, joint.val (ξ, false) := by
        rw [hqdef]
        linarith
