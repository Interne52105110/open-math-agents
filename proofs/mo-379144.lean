import OMAStatements.S_mo_379144
import Mathlib

/-!
The composite is a sum over the diagonal of `sign ((-n) * n) * w n * x`, and
`sign ((-n) * n) = sign n` since `(-n) * n` is even exactly when `n` is. The summand
depends only on the degree, so the sum over the sigma type gives `b n` copies per degree.
-/

theorem OMA.solution : type_of% @OMA.S_mo_379144.main := by
  intro K _ S b w x I deg
  have hs : ∀ n : ℤ, OMA.S_mo_379144.sign ((-n) * n) = OMA.S_mo_379144.sign n := by
    intro n
    simp only [OMA.S_mo_379144.sign, Int.even_mul, even_neg, or_self]
  have key : OMA.S_mo_379144.cap K I (OMA.S_mo_379144.braid K I deg
      (OMA.S_mo_379144.weighted K I deg w (OMA.S_mo_379144.cup K I x))) =
      ∑ n : ↥S, ∑ _j : Fin (b n),
        ((OMA.S_mo_379144.sign n.val * w n.val : ℤ) : K) * x := by
    simp only [OMA.S_mo_379144.cap, OMA.S_mo_379144.braid, OMA.S_mo_379144.weighted,
      OMA.S_mo_379144.cup]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [deg, hs, if_true, Int.cast_mul]
    ring
  rw [key]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Int.cast_sum, Finset.sum_mul, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  push_cast
  ring
