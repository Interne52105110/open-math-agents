import OMAStatements.S_mo_410490
import Mathlib

/-!
Rank 2 with g 2 = 1 and all other g i = 0. The recursion becomes
c (n+2) (T^(q^(n+2)) - T) = c n ^ (q^2), with c 0 = 1 and c 1 = 0, so every odd
coefficient vanishes.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_410490.main := by
  intro F _ _
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hD : ∀ m : ℕ, m ≠ 1 →
      (algebraMap F[X] (RatFunc F) X) ^ m - algebraMap F[X] (RatFunc F) X ≠ 0 := by
    intro m hm
    rw [← map_pow, ← map_sub]
    refine (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr ?_
    intro h
    have h1 := Polynomial.ext_iff.mp h 1
    rw [coeff_sub, coeff_X_pow, coeff_X_one, if_neg (Ne.symm hm), coeff_zero] at h1
    simp at h1
  obtain ⟨c, hc0, hc1, hc2⟩ : ∃ c : ℕ → RatFunc F, c 0 = 1 ∧ c 1 = 0 ∧ ∀ n, c (n + 2) =
      c n ^ (Fintype.card F ^ 2) / ((algebraMap F[X] (RatFunc F) X) ^ (Fintype.card F ^ (n + 2))
        - algebraMap F[X] (RatFunc F) X) :=
    ⟨fun n => (Nat.rec (motive := fun _ => RatFunc F × RatFunc F) (1, 0)
      (fun n pn => (pn.2, pn.1 ^ (Fintype.card F ^ 2) /
        ((algebraMap F[X] (RatFunc F) X) ^ (Fintype.card F ^ (n + 2))
          - algebraMap F[X] (RatFunc F) X))) n).1, rfl, rfl, fun _ => rfl⟩
  have hodd : ∀ k, c (2 * k + 1) = 0 := by
    intro k
    induction k with
    | zero => exact hc1
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, hc2, ih,
        zero_pow (pow_ne_zero 2 (by omega)), zero_div]
  refine ⟨2, fun i => if i = 2 then 1 else 0, c, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_410490.ModuleData
    exact ⟨by norm_num, by simp, by simp, fun i hi => if_neg (by omega)⟩
  · unfold OMA.S_mo_410490.ExpCoefficients
    refine ⟨hc0, ?_⟩
    intro n
    match n with
    | 0 => simp [hc0]
    | 1 =>
      rw [hc1, zero_mul, mul_zero, zero_add, eq_comm]
      apply Finset.sum_eq_zero
      intro i hi
      have hi2 : i ≠ 2 := by
        simp at hi
        omega
      simp [hi2]
    | n + 2 =>
      rw [Finset.sum_eq_single 2]
      · beta_reduce
        rw [if_pos rfl, map_one, one_mul, show n + 2 - 2 = n by omega, hc2]
        have hne := hD (Fintype.card F ^ (n + 2))
          (one_lt_pow₀ hq (by omega)).ne'
        linear_combination (c n ^ (Fintype.card F ^ 2)) * (mul_inv_cancel₀ hne)
      · intro i _ hi
        beta_reduce
        rw [if_neg hi, map_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_range.mpr (by omega)⟩) h
  · exact Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k + 1)
      (fun a b h => by simpa using h) (fun k => hodd k)
