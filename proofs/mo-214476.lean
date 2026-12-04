import OMAStatements.S_mo_214476
import Mathlib

/-!
Compute the trace of `R`: the diagonal Kronecker term gives `n * δ`, the crossed term gives `δ`,
and the Yukawa term gives the double sum. Linearity of `D` then reduces the goal to a ring identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_214476.main := by
  intro n i j χ V _ _ D K L H E C B R hK hH hE hL hR
  have h1 : ∑ k : Fin n, (if i = j then (1 : ℂ) else 0) * (if k = k then 1 else 0)
      = (n : ℂ) * (if i = j then 1 else 0) := by
    simp
  have h2 : ∑ k : Fin n, (if i = k then (1 : ℂ) else 0) * (if k = j then 1 else 0)
      = (if i = j then 1 else 0) := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum : ∑ k, R k k = (n : ℂ) * (if i = j then 1 else 0) + (if i = j then 1 else 0)
      - ∑ k, ∑ m, C k m * B k m := by
    rw [Finset.sum_congr rfl (fun k _ => hR k k), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, h1, h2]
  rw [hE, map_smul, map_add, map_sub, map_smul, hK, hH, hL, hsum]
  simp only [smul_eq_mul]
  ring
