import OMAStatements.S_mo_290654
import Mathlib

/-!
Take a half as the distinguished weight, and append n unit weights.
The resulting values interpolate a monic polynomial whose root multiset
encodes the genera through distinct powers of two.
-/

open OMA.S_mo_290654 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_290654.main := by
  have pw (x : ℚ) (g : ℕ) : ratPow x g = x ^ g := by
    induction g with
    | zero => rw [ratPow, pow_zero]
    | succ g ih => rw [ratPow, ih, pow_succ]
  let a := fun g : ℕ => (1/2 : ℚ) * 2 ^ g
  have inj : Function.Injective a := by
    intro i j h
    exact (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective
      (mul_left_cancel₀ (by norm_num : (1/2 : ℚ) ≠ 0) h)
  refine ⟨⟨1/2, by norm_num, ?_⟩, ?_, ?_⟩
  · intro i j h
    norm_num [frobGenus, ratSum, pw] at h
    exact h
  · intro θ h
    simp [frobSurface, frobGenus, ratSum, ratProd, pw, h]
    field_simp
  · intro l m h g
    let W := fun n => (1/2 : ℚ) :: List.replicate n (1 : ℚ)
    have gen (n i : ℕ) : frobGenus (W n) i = a i + n := by
      have aux : ratSum ((List.replicate n (1 : ℚ)).map
          (fun θ => θ * ratPow θ⁻¹ i)) = (n : ℚ) := by
        induction n with
        | zero => simp [ratSum]
        | succ n ih =>
          rw [List.replicate_succ, List.map_cons, ratSum, ih]
          simp [pw, add_comm]
      unfold frobGenus W
      rw [List.map_cons, ratSum, aux]
      norm_num [pw, a]
    let b := fun i => -a i
    let P := fun t : List ℕ =>
      (((t : Multiset ℕ).map b).map (fun x => X - C x)).prod
    have ev (n : ℕ) (t : List ℕ) : (P t).eval (n : ℚ) = frobSurface (W n) t := by
      induction t with
      | nil => simp [P, frobSurface, ratProd]
      | cons i t ih =>
        have step : P (i :: t) = (X - C (b i)) * P t := by simp [P]
        rw [step, eval_mul, ih, eval_sub, eval_X, eval_C]
        unfold frobSurface
        rw [List.map_cons, ratProd, gen]
        simp [b, add_comm]
    have eq : P l = P m := by
      apply eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
      rintro _ ⟨n, rfl⟩
      change (P l).eval (n : ℚ) = (P m).eval (n : ℚ)
      rw [ev, ev]
      apply h
      intro θ ht
      simp only [W, List.mem_cons, List.mem_replicate] at ht
      rcases ht with rfl | ⟨_, rfl⟩ <;> norm_num
    have root := congrArg Polynomial.roots eq
    unfold P at root
    rw [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at root
    have same := Multiset.map_injective (show Function.Injective b from
      fun _ _ he => inj (neg_injective he)) root
    exact (Multiset.coe_eq_coe.mp same).count_eq g
