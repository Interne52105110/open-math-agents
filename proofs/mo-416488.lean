import OMAStatements.S_mo_416488
import Mathlib

/-!
Part 1: if `R[T;T⁻¹]` were finite over `R[X]`, Nakayama applied to `⊤ = (X) • ⊤` (as `T` is a
unit) gives `r ≡ 1 mod X` with `r • 1 = 0`, so `r = 0` and `X ∣ -1`, impossible. A linear map
`φ` is multiplication by `φ 1`: write `x = f * T^(-n)` and use `T^n • φ(T^(-n)) = φ 1`.
Right multiplication is linear.
Part 2: the degree `0` component is a linear equivalence, the other summands being trivial.
Part 3: finite products of spaces of linear maps between finite-dimensional spaces; outside the
range every target space is trivial.
Part 4: `H = PUnit` together with Part 1 for `R = k[X]`.
-/

open OMA.S_mo_416488 Polynomial LaurentPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_416488.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ _
    have hsmul : ∀ (a : R[X]) (x : R[T;T⁻¹]), a • x = toLaurent a * x := fun _ _ => rfl
    have hnotfin : ¬ Module.Finite R[X] R[T;T⁻¹] := by
      intro hfin
      obtain ⟨r, hr1, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
        (Ideal.span {(X : R[X])}) (⊤ : Submodule R[X] R[T;T⁻¹]) hfin.fg_top (by
          intro x _
          have hx : x = (X : R[X]) • (T (-1) * x) := by
            rw [hsmul, Polynomial.toLaurent_X, ← mul_assoc, ← T_add, add_neg_cancel, T_zero,
              one_mul]
          rw [hx]
          exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial)
      have h1 := hr0 1 trivial
      rw [hsmul, mul_one] at h1
      have hr : r = 0 := Polynomial.toLaurent_injective (by rw [h1, map_zero])
      rw [hr, zero_sub, Ideal.mem_span_singleton, Polynomial.X_dvd_iff] at hr1
      simp at hr1
    have hmul : ∀ φ : R[T;T⁻¹] →ₗ[R[X]] R[T;T⁻¹], ∃! c : R[T;T⁻¹], ∀ x, φ x = x * c := by
      intro φ
      refine ⟨φ 1, ?_, ?_⟩
      · intro x
        induction x using LaurentPolynomial.induction_on_mul_T with
        | mul_T f n =>
          have key : φ 1 = T n * φ (T (-(n : ℤ))) := by
            have h : (1 : R[T;T⁻¹]) = (X ^ n : R[X]) • T (-(n : ℤ)) := by
              rw [hsmul, Polynomial.toLaurent_X_pow, ← T_add, add_neg_cancel, T_zero]
            rw [h, map_smul, hsmul, Polynomial.toLaurent_X_pow]
          have e : φ (toLaurent f * T (-(n : ℤ))) = toLaurent f * φ (T (-(n : ℤ))) := by
            rw [← hsmul f (T (-(n : ℤ))), map_smul, hsmul]
          rw [e, key, mul_assoc, ← mul_assoc (T (-(n : ℤ))), ← T_add, neg_add_cancel, T_zero,
            one_mul]
      · intro c hc
        have h := hc 1
        rw [one_mul] at h
        exact h.symm
    exact ⟨hnotfin, hmul, fun c => ⟨LinearMap.mulRight R[X] c, fun _ => rfl⟩⟩
  · intro k _ H _ _ hfin hsub0 hneg q
    let A : (DirectSum ℕ (fun n : ℕ => H (-(n : ℤ)) q)) →ₗ[k] H 0 q :=
      DirectSum.component k ℕ (fun n : ℕ => H (-(n : ℤ)) q) 0
    let B : H 0 q →ₗ[k] (DirectSum ℕ (fun n : ℕ => H (-(n : ℤ)) q)) :=
      DirectSum.lof k ℕ (fun n : ℕ => H (-(n : ℤ)) q) 0
    have hAB : ∀ v, A (B v) = v := fun v =>
      DirectSum.component.lof_self (M := fun n : ℕ => H (-(n : ℤ)) q) k 0 v
    have hBA : ∀ x, B (A x) = x := by
      intro x
      apply DirectSum.ext_component k
      intro i
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h
        exact DirectSum.component.lof_self (M := fun n : ℕ => H (-(n : ℤ)) q) k 0 _
      · have := hneg i h q
        exact Subsingleton.elim _ _
    let e : (DirectSum ℕ (fun n : ℕ => H (-(n : ℤ)) q)) ≃ₗ[k] H 0 q :=
      LinearEquiv.ofLinearMap A B (LinearMap.ext hAB) (LinearMap.ext hBA)
    have := hfin q
    refine ⟨⟨e⟩, LinearEquiv.finiteDimensional e.symm, fun hq => ?_⟩
    have := hsub0 q hq
    exact e.toEquiv.subsingleton
  · intro k _ a b P _ _ _ hsub m
    refine ⟨inferInstance, ?_, ?_⟩
    · intro hm
      constructor
      intro f g
      funext i
      apply LinearMap.ext
      intro x
      have hi := Finset.mem_Icc.mp i.2
      have := hsub (i.1 + m) (by rw [Finset.mem_Icc]; omega)
      exact Subsingleton.elim _ _
    · intro hm
      constructor
      intro f g
      funext i
      apply LinearMap.ext
      intro x
      have hi := Finset.mem_Icc.mp i.2
      have := hsub (i.1 + m) (by rw [Finset.mem_Icc]; omega)
      exact Subsingleton.elim _ _
  · intro k _ R
    refine ⟨fun _ _ => PUnit, fun _ _ => inferInstance, fun _ _ => inferInstance, ?_, ?_, ?_, ?_⟩
    · intro q
      have : Subsingleton (DirectSum ℕ (fun n : ℕ => (fun _ _ => PUnit) (-(n : ℤ)) q)) :=
        ⟨fun x y => DirectSum.ext_component k fun _ => Subsingleton.elim _ _⟩
      exact Module.Finite.of_finite
    · intro q _
      exact ⟨fun x y => DirectSum.ext_component k fun _ => Subsingleton.elim _ _⟩
    · have hsmul : ∀ (a : R[X]) (x : R[T;T⁻¹]), a • x = toLaurent a * x := fun _ _ => rfl
      intro φ
      refine ⟨φ 1, ?_, ?_⟩
      · intro x
        induction x using LaurentPolynomial.induction_on_mul_T with
        | mul_T f n =>
          have key : φ 1 = T n * φ (T (-(n : ℤ))) := by
            have h : (1 : R[T;T⁻¹]) = (X ^ n : R[X]) • T (-(n : ℤ)) := by
              rw [hsmul, Polynomial.toLaurent_X_pow, ← T_add, add_neg_cancel, T_zero]
            rw [h, map_smul, hsmul, Polynomial.toLaurent_X_pow]
          have e : φ (toLaurent f * T (-(n : ℤ))) = toLaurent f * φ (T (-(n : ℤ))) := by
            rw [← hsmul f (T (-(n : ℤ))), map_smul, hsmul]
          rw [e, key, mul_assoc, ← mul_assoc (T (-(n : ℤ))), ← T_add, neg_add_cancel, T_zero,
            one_mul]
      · intro c hc
        have h := hc 1
        rw [one_mul] at h
        exact h.symm
    · have hsmul : ∀ (a : R[X]) (x : R[T;T⁻¹]), a • x = toLaurent a * x := fun _ _ => rfl
      intro hfin
      obtain ⟨r, hr1, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
        (Ideal.span {(X : R[X])}) (⊤ : Submodule R[X] R[T;T⁻¹]) hfin.fg_top (by
          intro x _
          have hx : x = (X : R[X]) • (T (-1) * x) := by
            rw [hsmul, Polynomial.toLaurent_X, ← mul_assoc, ← T_add, add_neg_cancel, T_zero,
              one_mul]
          rw [hx]
          exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial)
      have h1 := hr0 1 trivial
      rw [hsmul, mul_one] at h1
      have hr : r = 0 := Polynomial.toLaurent_injective (by rw [h1, map_zero])
      rw [hr, zero_sub, Ideal.mem_span_singleton, Polynomial.X_dvd_iff] at hr1
      simp at hr1
