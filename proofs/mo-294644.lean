import OMAStatements.S_mo_294644
import Mathlib

/-!
The coefficient of `X ^ k` in `(X + 1) ^ i` is `i.choose k`, which gives the first formula. For the
second claim take `a i = 1` and `k = 0`: the constant coefficient of `∑ i < n, (X + 1) ^ i` is `n`,
which is not eventually constant.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_294644.main := by
  have key : ∀ (a : ℕ → ℕ) (n k : ℕ),
      (∑ i ∈ Finset.range n, C (a i) * ((X : ℕ[X]) + 1) ^ i).coeff k =
        ∑ i ∈ Finset.range n, a i * i.choose k := by
    intro a n k
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_one_pow, Nat.cast_id]
  constructor
  · intro r D a lam k
    exact key (fun i => a i lam) D k
  · intro h
    obtain ⟨b, hb⟩ := h (fun _ => 1)
    obtain ⟨N, hN⟩ := hb 0
    have e1 : b 0 = ∑ i ∈ Finset.range N, (fun _ => 1) i * i.choose 0 :=
      (hN N le_rfl).symm.trans (key (fun _ => 1) N 0)
    have e2 : b 0 = ∑ i ∈ Finset.range (N + 1), (fun _ => 1) i * i.choose 0 :=
      (hN (N + 1) (Nat.le_succ N)).symm.trans (key (fun _ => 1) (N + 1) 0)
    simp at e1 e2
    omega
