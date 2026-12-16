import OMAStatements.S_mo_158286
import Mathlib

/-!
Telescope monomial differences, then cancel variable differences to
certify the operator laws and the small Schubert polynomials.
-/

set_option maxHeartbeats 2500000 in
open OMA.S_mo_158286 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_158286.main := by
  classical
  have fund (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) (f : MvPolynomial (Fin n) ℤ) :
      (X i - X ⟨i.val + 1, hi⟩) * dividedDiff i hi f = f - actAdj i hi f := by
    let j : Fin n := ⟨i.val + 1, hi⟩
    have ij : i ≠ j := by simp [j, Fin.ext_iff]
    let s := Equiv.swap i j
    have mono (d : Fin n →₀ ℕ) :
        (X i - X j) * dividedDiffMonomial i hi d =
          monomial d (1 : ℤ) - rename s (monomial d 1) := by
      let m := fun a b => (monomial ((d.update i a).update j b) (1 : ℤ))
      have xi (a b) : X i * m a b = m (a+1) b := by
        unfold m X
        rw [monomial_mul, one_mul]
        apply congrArg (fun u => monomial u (1 : ℤ))
        ext t
        by_cases h : t = i
        · subst t; simp [ij, add_comm]
        · by_cases k : t = j
          · subst t; simp [ij.symm]
          · simp [h, k]
      have xj (a b) : X j * m a b = m a (b+1) := by
        unfold m X
        rw [monomial_mul, one_mul]
        apply congrArg (fun u => monomial u (1 : ℤ))
        ext t
        by_cases h : t = j
        · subst t; simp [add_comm]
        · simp [h]
      have start : m (d i) (d j) = monomial d 1 := by simp [m]
      have stop : m (d j) (d i) = rename s (monomial d 1) := by
        rw [rename_monomial]
        unfold m
        apply congrArg (fun u => monomial u (1 : ℤ))
        ext t
        rw [Finsupp.mapDomain_equiv_apply]
        by_cases h : t = i
        · subst t; simp [s, ij]
        by_cases k : t = j
        · subst t; simp [s]
        simp [s, h, k, Equiv.swap_apply_of_ne_of_ne h k]
      rw [← stop, ← start]
      change (X i - X j) * (if d j < d i then
        ∑ r ∈ Finset.range (d i - d j), m (d i - 1 - r) (d j + r)
        else if d i < d j then
        -∑ r ∈ Finset.range (d j - d i), m (d i + r) (d j - 1 - r) else 0) = _
      split_ifs with h k
      · rw [Finset.mul_sum]
        let F := fun r => m (d i - r) (d j + r)
        have e : F (d i - d j) = m (d j) (d i) := by unfold F; congr 1 <;> omega
        rw [← e, show m (d i) (d j) = F 0 from rfl, ← Finset.sum_range_sub' F]
        refine Finset.sum_congr rfl fun r hr => ?_
        simp only [Finset.mem_range] at hr
        rw [sub_mul, xi, xj]
        unfold F
        rw [show d i - 1 - r + 1 = d i - r by omega, show d i - 1 - r = d i - (r+1) by omega, add_assoc]
      · rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        let F := fun r => m (d i + r) (d j - r)
        have e : F (d j - d i) = m (d j) (d i) := by unfold F; congr 1 <;> omega
        rw [← e, show m (d i) (d j) = F 0 from rfl, ← Finset.sum_range_sub' F]
        refine Finset.sum_congr rfl fun r hr => ?_
        simp only [Finset.mem_range] at hr
        rw [sub_mul, xi, xj, neg_sub]
        unfold F
        rw [show d j - 1 - r + 1 = d j - r by omega, show d j - 1 - r = d j - (r+1) by omega, add_assoc]
      · rw [show d i = d j by omega, sub_self, mul_zero]
    change (X i - X j) * dividedDiff i hi f = f - rename s f
    unfold dividedDiff
    rw [Finset.mul_sum]
    conv_rhs => rw [← support_sum_monomial_coeff f, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_left_comm, mono, mul_sub, C_mul_monomial, mul_one, rename_monomial,
      rename_monomial, C_mul_monomial, mul_one]
  have nz {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
      (X i - X ⟨i.val + 1, hi⟩ : MvPolynomial (Fin n) ℤ) ≠ 0 :=
    sub_ne_zero.mpr (X_injective.ne (by simp [Fin.ext_iff]))
  have ker (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) (f : MvPolynomial (Fin n) ℤ) :
      dividedDiff i hi f = 0 ↔ actAdj i hi f = f := by
    rw [← mul_right_inj' (nz i hi), fund, mul_zero, sub_eq_zero, eq_comm]
  have inv (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) (f : MvPolynomial (Fin n) ℤ) :
      actAdj i hi (dividedDiff i hi f) = dividedDiff i hi f := by
    have e := congrArg (rename (R := ℤ) (swapAdj i hi)) (fund n i hi f)
    simp only [actAdj, swapAdj, map_mul, map_sub, rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_right, rename_rename, show ∀ x y : Fin n, Equiv.swap x y ∘ Equiv.swap x y = id from fun x y => by funext t; simp, rename_id_apply] at e
    apply mul_left_cancel₀ (nz i hi)
    rw [fund]
    unfold actAdj swapAdj
    linear_combination -e
  have prod (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) (f g : MvPolynomial (Fin n) ℤ) :
      dividedDiff i hi (f*g) = dividedDiff i hi f * g + actAdj i hi f * dividedDiff i hi g := by
    apply mul_left_cancel₀ (nz i hi)
    rw [fund, mul_add, ← mul_assoc, fund, mul_left_comm _ (actAdj i hi f), fund]
    unfold actAdj
    rw [map_mul]
    ring
  refine ⟨⟨fund, ker, fun n i hi f => (ker _ _ _ _).mpr (inv n i hi f), prod, ?_, ?_, ?_⟩, ?_⟩
  · intro n i hi f g h
    rw [prod, (ker _ _ _ _).mpr h, h, zero_mul, zero_add]
  · intro n i j hi hj h f
    let a : Fin n := ⟨i.val+1, hi⟩
    let b : Fin n := ⟨j.val+1, hj⟩
    have e : Equiv.swap i a ∘ Equiv.swap j b = Equiv.swap j b ∘ Equiv.swap i a := by
      have h₁ : i ≠ j := by omega
      have h₂ : i ≠ b := by simp only [b, ne_eq, Fin.ext_iff]; omega
      have h₃ : a ≠ j := by simp only [a, ne_eq, Fin.ext_iff]; omega
      have h₄ : a ≠ b := by simp only [a, b, ne_eq, Fin.ext_iff]; omega
      funext t
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs <;> grind
    have u := congrArg (rename (R := ℤ) (Equiv.swap i a)) (fund n j hj f)
    have v := congrArg (rename (R := ℤ) (Equiv.swap j b)) (fund n i hi f)
    simp only [map_mul, map_sub, rename_X,
      Equiv.swap_apply_of_ne_of_ne (show j ≠ i by omega) (show j ≠ a by simp only [a, ne_eq, Fin.ext_iff]; omega),
      Equiv.swap_apply_of_ne_of_ne (show (⟨j.val+1,hj⟩ : Fin n) ≠ i by simp only [ne_eq, Fin.ext_iff]; omega)
        (show (⟨j.val+1,hj⟩ : Fin n) ≠ a by simp only [a, ne_eq, Fin.ext_iff]; omega)] at u
    simp only [map_mul, map_sub, rename_X,
      Equiv.swap_apply_of_ne_of_ne (show i ≠ j by omega) (show i ≠ b by simp only [b, ne_eq, Fin.ext_iff]; omega),
      Equiv.swap_apply_of_ne_of_ne (show (⟨i.val+1,hi⟩ : Fin n) ≠ j by simp only [ne_eq, Fin.ext_iff]; omega)
        (show (⟨i.val+1,hi⟩ : Fin n) ≠ b by simp only [b, ne_eq, Fin.ext_iff]; omega)] at v
    apply mul_left_cancel₀ (nz j hj)
    apply mul_left_cancel₀ (nz i hi)
    rw [mul_left_comm, fund, fund, mul_sub, mul_sub, fund, fund]
    unfold actAdj swapAdj at u v ⊢
    unfold a at u e
    unfold b at v e
    rw [u, v, rename_rename, rename_rename, e]
    ring
  · intro n i hi hj f
    let j : Fin n := ⟨i.val+1,hi⟩
    let k : Fin n := ⟨i.val+2,hj⟩
    have ij : i ≠ j := by simp [j, Fin.ext_iff]
    have ik : i ≠ k := by simp [k, Fin.ext_iff]
    have jk : j ≠ k := by simp [j, k, Fin.ext_iff]
    have triple (A B : MvPolynomial (Fin n) ℤ)
        (s t : MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ)
        (D E : MvPolynomial (Fin n) ℤ → MvPolynomial (Fin n) ℤ)
        (ds : ∀ g, A * D g = g - s g) (dt : ∀ g, B * E g = g - t g)
        (hs : s B = A+B) (ht : t A = A+B) (ha : s A = -A)
        (hd : s (D f) = D f) :
        (A+B) * (B * (A * D (E (D f)))) =
          f - s f - t f + t (s f) + s (t f) - s (t (s f)) := by
      have u := congrArg s (dt (D f))
      rw [map_mul, hs, map_sub, hd] at u
      have v := congrArg t (ds f)
      rw [map_mul, ht, map_sub] at v
      have w := congrArg s v
      rw [map_mul, map_add, ha, hs, map_sub] at w
      rw [ds, mul_sub, dt, mul_sub, mul_left_comm _ B, u]
      linear_combination ds f - v + w
    have bra : Equiv.swap i j ∘ (Equiv.swap j k ∘ Equiv.swap i j) =
        Equiv.swap j k ∘ (Equiv.swap i j ∘ Equiv.swap j k) := by
      funext x
      by_cases a : x = i
      · subst x; simp [Equiv.swap_apply_of_ne_of_ne ij ik, Equiv.swap_apply_of_ne_of_ne ik.symm jk.symm]
      by_cases b : x = j
      · subst x; simp [Equiv.swap_apply_of_ne_of_ne ij ik, Equiv.swap_apply_of_ne_of_ne ik.symm jk.symm]
      by_cases c : x = k
      · subst x; simp [Equiv.swap_apply_of_ne_of_ne ij ik, Equiv.swap_apply_of_ne_of_ne ik.symm jk.symm]
      simp [Equiv.swap_apply_of_ne_of_ne a b, Equiv.swap_apply_of_ne_of_ne b c]
    have h : j.val+1 < n := hj
    have e₁ : rename (Equiv.swap i j) (X j - X k : MvPolynomial (Fin n) ℤ) =
        X i - X j + (X j - X k) := by
      rw [map_sub, rename_X, rename_X, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne ik.symm jk.symm]; ring
    have e₂ : rename (Equiv.swap j k) (X i - X j : MvPolynomial (Fin n) ℤ) =
        X i - X j + (X j - X k) := by
      rw [map_sub, rename_X, rename_X, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne ij ik]; ring
    have l := triple (X i - X j) (X j - X k) (rename (Equiv.swap i j))
      (rename (Equiv.swap j k)) _ _ (fund n i hi) (fund n j h) e₁ e₂
      (by simp [neg_sub]) (inv n i hi f)
    rw [add_comm] at e₁ e₂
    have r := triple (X j - X k) (X i - X j) (rename (Equiv.swap j k))
      (rename (Equiv.swap i j)) _ _ (fund n j h) (fund n i hi) e₂ e₁
      (by simp [neg_sub]) (inv n j h f)
    have ne : (X i - X j + (X j - X k) : MvPolynomial (Fin n) ℤ) ≠ 0 := by
      rw [sub_add_sub_cancel]; exact sub_ne_zero.mpr (X_injective.ne ik)
    apply mul_left_cancel₀ (nz i hi)
    apply mul_left_cancel₀ (nz j h)
    apply mul_left_cancel₀ ne
    rw [l, add_comm (X i - X j), mul_left_comm (X j - X k), r]
    simp only [rename_rename, bra]
    ring
  · have cert {n : ℕ} (i : Fin n) (hi : i.val+1 < n) (f g : MvPolynomial (Fin n) ℤ)
        (e : f - actAdj i hi f = (X i - X ⟨i.val+1,hi⟩) * g) : dividedDiff i hi f = g :=
      by
        apply mul_left_cancel₀ (nz i hi)
        rw [fund]
        exact e
    have ha : (d4_0 staircase4) = X 0^2*X 1^2*X 2 := by
      refine cert (0 : Fin 4) (by decide) staircase4 (X 0^2*X 1^2*X 2) ?_
      rw [staircase4]
      simp only [actAdj, swapAdj, map_pow, map_mul, rename_X]
      change (X 0^3*X 1^2*X 2) - (X 1^3*X 0^2*X 2) = (X 0 - X 1 : MvPolynomial (Fin 4) ℤ) * (X 0^2*X 1^2*X 2)
      ring
    have hb : (d4_1 staircase4) = X 0^3*X 1*X 2 := by
      refine cert (1 : Fin 4) (by decide) staircase4 (X 0^3*X 1*X 2) ?_
      rw [staircase4]
      simp only [actAdj, swapAdj, map_pow, map_mul, rename_X]
      change (X 0^3*X 1^2*X 2) - (X 0^3*X 2^2*X 1) = (X 1 - X 2 : MvPolynomial (Fin 4) ℤ) * (X 0^3*X 1*X 2)
      ring
    have hc : (d4_0 (d4_1 staircase4)) = (X 0^2*X 1+X 0*X 1^2)*X 2 := by
      refine cert (0 : Fin 4) (by decide) (d4_1 staircase4) ((X 0^2*X 1+X 0*X 1^2)*X 2) ?_
      rw [hb]
      simp only [actAdj, swapAdj, map_pow, map_mul, rename_X]
      change (X 0^3*X 1*X 2) - (X 1^3*X 0*X 2) = (X 0 - X 1 : MvPolynomial (Fin 4) ℤ) * ((X 0^2*X 1+X 0*X 1^2)*X 2)
      ring
    have h3241 : S4_3241 = X 0^2*X 1*X 2 := by
      refine cert (1 : Fin 4) (by decide) (d4_0 staircase4) (X 0^2*X 1*X 2) ?_
      rw [ha]
      simp only [actAdj, swapAdj, map_pow, map_mul, rename_X]
      change (X 0^2*X 1^2*X 2) - (X 0^2*X 2^2*X 1) = (X 1 - X 2 : MvPolynomial (Fin 4) ℤ) * (X 0^2*X 1*X 2)
      ring
    have h3412 : S4_3412 = X 0^2*X 1^2 := by
      refine cert (2 : Fin 4) (by decide) (d4_0 staircase4) (X 0^2*X 1^2) ?_
      rw [ha]
      simp only [actAdj, swapAdj, map_pow, map_mul, rename_X]
      change (X 0^2*X 1^2*X 2) - (X 0^2*X 1^2*X 3) = (X 2 - X 3 : MvPolynomial (Fin 4) ℤ) * (X 0^2*X 1^2)
      ring
    have h4213 : S4_4213 = X 0^3*X 1 := by
      refine cert (2 : Fin 4) (by decide) (d4_1 staircase4) (X 0^3*X 1) ?_
      rw [hb]
      simp only [actAdj, swapAdj, map_pow, map_mul, rename_X]
      change (X 0^3*X 1*X 2) - (X 0^3*X 1*X 3) = (X 2 - X 3 : MvPolynomial (Fin 4) ℤ) * (X 0^3*X 1)
      ring
    have h3214 : S4_3214 = X 0^2*X 1 := by
      refine cert (2 : Fin 4) (by decide) S4_3241 (X 0^2*X 1) ?_
      rw [h3241]
      simp only [actAdj, swapAdj, map_pow, map_mul, rename_X]
      change (X 0^2*X 1*X 2) - (X 0^2*X 1*X 3) = (X 2 - X 3 : MvPolynomial (Fin 4) ℤ) * (X 0^2*X 1)
      ring
    have h2341 : S4_2341 = X 0*X 1*X 2 := by
      refine cert (0 : Fin 4) (by decide) S4_3241 (X 0*X 1*X 2) ?_
      rw [h3241]
      simp only [actAdj, swapAdj, map_pow, map_mul, rename_X]
      change (X 0^2*X 1*X 2) - (X 1^2*X 0*X 2) = (X 0 - X 1 : MvPolynomial (Fin 4) ℤ) * (X 0*X 1*X 2)
      ring
    have h2413 : S4_2413 = X 0^2*X 1+X 0*X 1^2 := by
      refine cert (2 : Fin 4) (by decide) (d4_0 (d4_1 staircase4)) (X 0^2*X 1+X 0*X 1^2) ?_
      rw [hc]
      simp only [actAdj, swapAdj, map_pow, map_mul, map_add, rename_X]
      change ((X 0^2*X 1+X 0*X 1^2)*X 2) - ((X 0^2*X 1+X 0*X 1^2)*X 3) = (X 2 - X 3 : MvPolynomial (Fin 4) ℤ) * (X 0^2*X 1+X 0*X 1^2)
      ring
    have h3142 : S4_3142 = X 0^2*(X 1+X 2) := by
      refine cert (1 : Fin 4) (by decide) S4_3412 (X 0^2*(X 1+X 2)) ?_
      rw [h3412]
      simp only [actAdj, swapAdj, map_pow, map_mul, rename_X]
      change (X 0^2*X 1^2) - (X 0^2*X 2^2) = (X 1 - X 2 : MvPolynomial (Fin 4) ℤ) * (X 0^2*(X 1+X 2))
      ring
    have h4123 : S4_4123 = X 0^3 := by
      refine cert (1 : Fin 4) (by decide) S4_4213 (X 0^3) ?_
      rw [h4213]
      simp only [actAdj, swapAdj, map_pow, map_mul, rename_X]
      change (X 0^3*X 1) - (X 0^3*X 2) = (X 1 - X 2 : MvPolynomial (Fin 4) ℤ) * (X 0^3)
      ring
    have h2314 : S4_2314 = X 0*X 1 := by
      refine cert (0 : Fin 4) (by decide) S4_3214 (X 0*X 1) ?_
      rw [h3214]
      simp only [actAdj, swapAdj, map_pow, map_mul, rename_X]
      change (X 0^2*X 1) - (X 1^2*X 0) = (X 0 - X 1 : MvPolynomial (Fin 4) ℤ) * (X 0*X 1)
      ring
    have h3124 : S4_3124 = X 0^2 := by
      refine cert (1 : Fin 4) (by decide) S4_3214 (X 0^2) ?_
      rw [h3214]
      simp only [actAdj, swapAdj, map_pow, map_mul, rename_X]
      change (X 0^2*X 1) - (X 0^2*X 2) = (X 1 - X 2 : MvPolynomial (Fin 4) ℤ) * (X 0^2)
      ring
    have h1423 : S4_1423 = X 0^2+X 0*X 1+X 1^2 := by
      refine cert (0 : Fin 4) (by decide) S4_4123 (X 0^2+X 0*X 1+X 1^2) ?_
      rw [h4123]
      simp only [actAdj, swapAdj, map_pow, rename_X]
      change (X 0^3) - (X 1^3) = (X 0 - X 1 : MvPolynomial (Fin 4) ℤ) * (X 0^2+X 0*X 1+X 1^2)
      ring
    have h2143 : S4_2143 = X 0^2+X 0*X 1+X 0*X 2 := by
      refine cert (1 : Fin 4) (by decide) S4_2413 (X 0^2+X 0*X 1+X 0*X 2) ?_
      rw [h2413]
      simp only [actAdj, swapAdj, map_pow, map_mul, map_add, rename_X]
      change (X 0^2*X 1+X 0*X 1^2) - (X 0^2*X 2+X 0*X 2^2) = (X 1 - X 2 : MvPolynomial (Fin 4) ℤ) * (X 0^2+X 0*X 1+X 0*X 2)
      ring
    have h1324 : S4_1324 = X 0+X 1 := by
      refine cert (0 : Fin 4) (by decide) S4_3124 (X 0+X 1) ?_
      rw [h3124]
      simp only [actAdj, swapAdj, map_pow, rename_X]
      change (X 0^2) - (X 1^2) = (X 0 - X 1 : MvPolynomial (Fin 4) ℤ) * (X 0+X 1)
      ring
    have h2134 : S4_2134 = X 0 := by
      refine cert (1 : Fin 4) (by decide) S4_2314 (X 0) ?_
      rw [h2314]
      simp only [actAdj, swapAdj, map_mul, rename_X]
      change (X 0*X 1) - (X 0*X 2) = (X 1 - X 2 : MvPolynomial (Fin 4) ℤ) * (X 0)
      ring
    constructor
    · rw [h2134, h1324, h2314, h3124, h1423, h2143, h2341, h2413, h3142, h4123,
        h3241, h3412, h4213]
      exact ⟨by ring, by ring, by ring, by ring⟩
    have h231 : S3_231 = X 0*X 1 := by
      refine cert (0 : Fin 3) (by decide) S3_321 (X 0*X 1) ?_
      rw [S3_321, staircase3]
      simp only [actAdj, swapAdj, map_pow, map_mul, rename_X]
      change (X 0^2*X 1) - (X 1^2*X 0) = (X 0 - X 1 : MvPolynomial (Fin 3) ℤ) * (X 0*X 1)
      ring
    have h312 : S3_312 = X 0^2 := by
      refine cert (1 : Fin 3) (by decide) S3_321 (X 0^2) ?_
      rw [S3_321, staircase3]
      simp only [actAdj, swapAdj, map_pow, map_mul, rename_X]
      change (X 0^2*X 1) - (X 0^2*X 2) = (X 1 - X 2 : MvPolynomial (Fin 3) ℤ) * (X 0^2)
      ring
    have h213 : S3_213 = X 0 := by
      refine cert (1 : Fin 3) (by decide) S3_231 (X 0) ?_
      rw [h231]
      simp only [actAdj, swapAdj, map_mul, rename_X]
      change (X 0*X 1) - (X 0*X 2) = (X 1 - X 2 : MvPolynomial (Fin 3) ℤ) * (X 0)
      ring
    have h132 : S3_132 = X 0+X 1 := by
      refine cert (0 : Fin 3) (by decide) S3_312 (X 0+X 1) ?_
      rw [h312]
      simp only [actAdj, swapAdj, map_pow, rename_X]
      change (X 0^2) - (X 1^2) = (X 0 - X 1 : MvPolynomial (Fin 3) ℤ) * (X 0+X 1)
      ring
    have h123 : S3_123 = 1 := by
      refine cert (0 : Fin 3) (by decide) S3_213 (1) ?_
      rw [h213]
      simp only [actAdj, swapAdj, rename_X]
      change (X 0) - (X 1) = (X 0 - X 1 : MvPolynomial (Fin 3) ℤ) * (1)
      ring
    intro a b c d e f h
    rw [h123, h213, h132, h231, h312, S3_321, staircase3] at h
    have v0 := congrArg (eval (fun t : Fin 3 => if t = 0 then (0 : ℤ) else 0)) h
    have v1 := congrArg (eval (fun t : Fin 3 => if t = 0 then (1 : ℤ) else 0)) h
    have v2 := congrArg (eval (fun t : Fin 3 => if t = 0 then (-1 : ℤ) else 0)) h
    have v3 := congrArg (eval (fun t : Fin 3 => if t = 0 then (0 : ℤ) else 1)) h
    have v4 := congrArg (eval (fun t : Fin 3 => if t = 0 then (1 : ℤ) else 1)) h
    have v5 := congrArg (eval (fun t : Fin 3 => if t = 0 then (-1 : ℤ) else 1)) h
    norm_num at v0 v1 v2 v3 v4 v5
    omega
