import OMAStatements.S_mo_383363
import Mathlib

/-!
The statement is false. For a nontrivial `k`, the power series `∑ₙ y^(-n) x^n` is not in the image
of `canonicalMap k`: if `canonicalMap k p` equals it, then for every `n` the coefficient of `y^(-n)`
in `p` is nonzero, so the finite support of `p` would contain every `-n`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383363.main) := by
  rintro ⟨k, _, _, hs⟩
  obtain ⟨p, hp⟩ := hs (PowerSeries.mk fun n : ℕ =>
    AddMonoidAlgebra.ofCoeff (Finsupp.single (-(n:ℤ)) (1:k)))
  have h2 : ∀ n : ℕ, Finsupp.mapRange (PowerSeries.coeff (R := k) n) (map_zero _) p.coeff =
      Finsupp.single (-(n:ℤ)) 1 := by
    intro n
    have h1 := congrArg (PowerSeries.coeff n) hp
    unfold OMA.S_mo_383363.canonicalMap at h1
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk] at h1
    exact congrArg AddMonoidAlgebra.coeff h1
  have h3 : ∀ n : ℕ, (fun n : ℕ => -(n:ℤ)) n ∈ (p.coeff.support : Set ℤ) := by
    intro n
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0
    have h4 := DFunLike.congr_fun (h2 n) (-(n:ℤ))
    rw [Finsupp.mapRange_apply, Finsupp.single_eq_same, h0, map_zero] at h4
    exact zero_ne_one h4
  exact Set.infinite_of_injective_forall_mem
    (fun a b hab => Nat.cast_injective (neg_injective hab)) h3 p.coeff.support.finite_toSet
