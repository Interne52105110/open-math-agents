import OMAStatements.S_mo_371757
import Mathlib

/-!
Part 1: substitution `T ↦ a T` (i.e. `p ↦ p.comp (C a * X)`) maps `R[J t]` into `R[(aJ) t]`;
it is injective since `R` is a domain and surjective since the target is generated in degree one.
Part 2: the center is `(xy, y²)`, its radical is the prime `(y)`. Two homogeneous relevant primes over
the origin are the kernels of `p ↦ Σ [s^{2n}] f_n(c s, s) U^n` for `c = 0, 1`; this map is built as
`(f(cs,s)) ↦ ι⁻¹` with `ι : W ↦ s² U`, followed by `s ↦ 0`.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_371757.main := by
  refine ⟨fun R _ _ a ha J => ?_, fun k _ => ?_⟩
  · have hco : ∀ p : R[X], ∀ n : ℕ, (aeval (C a * X) p).coeff n = p.coeff n * a ^ n := by
      intro p n
      rw [← comp_eq_aeval, comp_C_mul_X_coeff]
    let f : reesAlgebra J →ₐ[R] reesAlgebra (Ideal.span ({a} : Set R) * J) :=
      ((aeval (C a * X)).comp (reesAlgebra J).val).codRestrict _ (fun p =>
        (mem_reesAlgebra_iff _ _).mpr fun n => by
          show (aeval (C a * X) p.val).coeff n ∈ (Ideal.span ({a} : Set R) * J) ^ n
          rw [hco, mul_pow, Ideal.span_singleton_pow, Ideal.mem_span_singleton_mul]
          exact ⟨p.val.coeff n, p.prop n, mul_comm _ _⟩)
    have hinj : Function.Injective f := by
      intro p q h
      apply Subtype.ext
      ext n : 1
      have h2 : (aeval (C a * X) p.val).coeff n = (aeval (C a * X) q.val).coeff n := by
        change ((f p).val).coeff n = ((f q).val).coeff n
        rw [h]
      rw [hco, hco] at h2
      exact mul_right_cancel₀ (pow_ne_zero n ha) h2
    have hsurj : Function.Surjective f := by
      intro q
      have hle : reesAlgebra (Ideal.span ({a} : Set R) * J) ≤
          ((aeval (C a * X)).comp (reesAlgebra J).val).range := by
        rw [← adjoin_monomial_eq_reesAlgebra (Ideal.span ({a} : Set R) * J)]
        apply Algebra.adjoin_le
        rintro _ ⟨r, hr, rfl⟩
        obtain ⟨j, hj, rfl⟩ := Ideal.mem_span_singleton_mul.mp hr
        refine (AlgHom.mem_range _).mpr
          ⟨⟨monomial 1 j, reesAlgebra.monomial_mem.mpr (by rwa [pow_one])⟩, ?_⟩
        ext n : 1
        change (aeval (C a * X) (monomial 1 j)).coeff n = (monomial 1 (a * j)).coeff n
        rw [hco]
        rcases eq_or_ne n 1 with rfl | hn
        · rw [coeff_monomial, coeff_monomial, if_pos rfl, if_pos rfl, pow_one, mul_comm]
        · rw [coeff_monomial, coeff_monomial, if_neg hn.symm, if_neg hn.symm, zero_mul]
      obtain ⟨p, hp⟩ := (AlgHom.mem_range _).mp (hle q.prop)
      exact ⟨p, Subtype.ext hp⟩
    exact ⟨AlgEquiv.ofBijective f ⟨hinj, hsurj⟩, fun p n => hco p.val n⟩
  · have gen : ∀ a : k[X][X], a ≠ 0 → ∀ J : Ideal k[X][X], OMA.S_mo_371757.CartierScaling a J := by
      intro a ha J
      have hco : ∀ p : k[X][X][X], ∀ n : ℕ, (aeval (C a * X) p).coeff n = p.coeff n * a ^ n := by
        intro p n
        rw [← comp_eq_aeval, comp_C_mul_X_coeff]
      let f : reesAlgebra J →ₐ[k[X][X]] reesAlgebra (Ideal.span ({a} : Set k[X][X]) * J) :=
        ((aeval (C a * X)).comp (reesAlgebra J).val).codRestrict _ (fun p =>
          (mem_reesAlgebra_iff _ _).mpr fun n => by
            show (aeval (C a * X) p.val).coeff n ∈ (Ideal.span ({a} : Set k[X][X]) * J) ^ n
            rw [hco]
            refine (mul_pow (Ideal.span ({a} : Set k[X][X])) J n).ge ?_
            rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton_mul]
            exact ⟨p.val.coeff n, p.prop n, mul_comm _ _⟩)
      have hinj : Function.Injective f := by
        intro p q h
        apply Subtype.ext
        ext n : 1
        have h2 : (aeval (C a * X) p.val).coeff n = (aeval (C a * X) q.val).coeff n := by
          change ((f p).val).coeff n = ((f q).val).coeff n
          rw [h]
        rw [hco, hco] at h2
        exact mul_right_cancel₀ (pow_ne_zero n ha) h2
      have hsurj : Function.Surjective f := by
        intro q
        have hle : reesAlgebra (Ideal.span ({a} : Set k[X][X]) * J) ≤
            ((aeval (C a * X)).comp (reesAlgebra J).val).range := by
          rw [← adjoin_monomial_eq_reesAlgebra (Ideal.span ({a} : Set k[X][X]) * J)]
          apply Algebra.adjoin_le
          rintro _ ⟨r, hr, rfl⟩
          obtain ⟨j, hj, rfl⟩ := Ideal.mem_span_singleton_mul.mp hr
          refine (AlgHom.mem_range _).mpr
            ⟨⟨monomial 1 j, reesAlgebra.monomial_mem.mpr (by rwa [pow_one])⟩, ?_⟩
          ext n : 1
          change (aeval (C a * X) (monomial 1 j)).coeff n = (monomial 1 (a * j)).coeff n
          rw [hco]
          rcases eq_or_ne n 1 with rfl | hn
          · rw [coeff_monomial, coeff_monomial, if_pos rfl, if_pos rfl, pow_one, mul_comm]
          · rw [coeff_monomial, coeff_monomial, if_neg hn.symm, if_neg hn.symm, zero_mul]
        obtain ⟨p, hp⟩ := (AlgHom.mem_range _).mp (hle q.prop)
        exact ⟨p, Subtype.ext hp⟩
      exact ⟨AlgEquiv.ofBijective f ⟨hinj, hsurj⟩, fun p n => hco p.val n⟩
    delta OMA.S_mo_371757.center OMA.S_mo_371757.line OMA.S_mo_371757.origin
      OMA.S_mo_371757.x OMA.S_mo_371757.y OMA.S_mo_371757.IsBlowupPoint
    have hc : (Ideal.span {C X} * Ideal.span {X, C X} : Ideal k[X][X]) =
        Ideal.span {X * C X, C X ^ 2} := by
      apply le_antisymm
      · rw [Ideal.mul_le]
        intro r hr s hs
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
        obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp hs
        exact Ideal.mem_span_pair.mpr ⟨c * u, c * v, by ring⟩
      · rw [Ideal.span_le]
        rintro _ (rfl | rfl)
        · rw [mul_comm]
          exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.subset_span (by simp))
        · rw [pow_two]
          exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.subset_span (by simp))
    have hprime : (Ideal.span {(C X : k[X][X])}).IsPrime :=
      (Ideal.span_singleton_prime (C_ne_zero.mpr X_ne_zero)).mpr (prime_C_iff.mpr prime_X)
    have hrad : (Ideal.span {C X} * Ideal.span {X, C X} : Ideal k[X][X]).radical =
        Ideal.span {C X} := by
      apply le_antisymm
      · exact (Ideal.IsPrime.radical_le_iff hprime).mpr Ideal.mul_le_left
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact ⟨2, by rw [hc]; exact Ideal.subset_span (by simp)⟩
    refine ⟨hc, hrad, gen _ (C_ne_zero.mpr X_ne_zero) _, ?_⟩
    rw [hc]
    set I : Ideal k[X][X] := Ideal.span {X * C X, C X ^ 2} with hI
    let ι : k[X][X] →+* k[X][X] := compRingHom (C (X ^ 2) * X)
    have hιco : ∀ (p : k[X][X]) (m : ℕ), (ι p).coeff m = p.coeff m * (X ^ 2) ^ m :=
      fun _ _ => comp_C_mul_X_coeff
    have hι : Function.Injective ι := by
      intro p q h
      ext n : 1
      have h2 : (ι p).coeff n = (ι q).coeff n := by rw [h]
      rw [hιco, hιco] at h2
      exact mul_right_cancel₀ (pow_ne_zero n (pow_ne_zero 2 X_ne_zero)) h2
    have hrange : ∀ Q : k[X][X], (∀ n, (X ^ 2 : k[X]) ^ n ∣ Q.coeff n) → Q ∈ ι.range := by
      intro Q hQ
      choose g hg using hQ
      refine RingHom.mem_range.mpr ⟨∑ n ∈ Finset.range (Q.natDegree + 1), monomial n (g n), ?_⟩
      ext m : 1
      rw [hιco, finsetSum_coeff]
      simp only [coeff_monomial]
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rw [hg m, mul_comm]
      · rw [zero_mul, coeff_eq_zero_of_natDegree_lt]
        rw [Finset.mem_range, not_lt] at h
        omega
    have hdiv : ∀ c : k, ∀ n : ℕ, ∀ f ∈ I ^ n, (X ^ 2 : k[X]) ^ n ∣ (evalRingHom (C c * X)) f := by
      intro c n f hf
      have h1 : Ideal.map (evalRingHom (C c * X)) I ≤ Ideal.span {(X ^ 2 : k[X])} := by
        rw [hI, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨g, hg, rfl⟩
        rcases hg with rfl | rfl
        · exact Ideal.mem_span_singleton'.mpr
            ⟨C c, by rw [coe_evalRingHom, eval_mul, eval_X, eval_C]; ring⟩
        · exact Ideal.mem_span_singleton'.mpr
            ⟨1, by rw [coe_evalRingHom, eval_pow, eval_C, one_mul]⟩
      have h2 := Ideal.pow_right_mono h1 n
        (show (evalRingHom (C c * X)) f ∈ (Ideal.map (evalRingHom (C c * X)) I) ^ n by
          rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hf)
      rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
    have hR : ∀ c : k, ∀ p : reesAlgebra I, (p.val).map (evalRingHom (C c * X)) ∈ ι.range :=
      fun c p => hrange _ (fun n => by rw [coeff_map]; exact hdiv c n _ (p.prop n))
    let Φ : k → (reesAlgebra I →+* k[X]) := fun c =>
      (mapRingHom (evalRingHom (0 : k))).comp
        ((RingEquiv.ofLeftInverse (Function.leftInverse_invFun hι)).symm.toRingHom.comp
          (((mapRingHom (evalRingHom (C c * X))).comp (reesAlgebra I).val.toRingHom).codRestrict
            ι.range (hR c)))
    have KF : ∀ c : k, ∀ p : reesAlgebra I, ∀ n : ℕ,
        (Φ c p).coeff n = (((p.val).map (evalRingHom (C c * X))).coeff n).coeff (2 * n) := by
      intro c p n
      have hιq : ι ((RingEquiv.ofLeftInverse (Function.leftInverse_invFun hι)).symm
          ⟨(p.val).map (evalRingHom (C c * X)), hR c p⟩) = (p.val).map (evalRingHom (C c * X)) :=
        congrArg Subtype.val
          ((RingEquiv.ofLeftInverse (Function.leftInverse_invFun hι)).apply_symm_apply
            ⟨_, hR c p⟩)
      show (Polynomial.map (evalRingHom (0 : k))
        ((RingEquiv.ofLeftInverse (Function.leftInverse_invFun hι)).symm
          ⟨(p.val).map (evalRingHom (C c * X)), hR c p⟩)).coeff n = _
      generalize (RingEquiv.ofLeftInverse (Function.leftInverse_invFun hι)).symm
        ⟨(p.val).map (evalRingHom (C c * X)), hR c p⟩ = q at hιq ⊢
      rw [← hιq, hιco, ← pow_mul, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, coeff_map,
        coe_evalRingHom, coeff_zero_eq_eval_zero]
    have hhom : ∀ c : k, ∀ p ∈ RingHom.ker (Φ c), ∀ n : ℕ,
        OMA.S_mo_371757.component p n ∈ RingHom.ker (Φ c) := by
      intro c p hp n
      rw [RingHom.mem_ker] at hp ⊢
      ext m : 1
      rw [KF, coeff_zero]
      show ((Polynomial.map (evalRingHom (C c * X)) (monomial n (p.val.coeff n))).coeff m).coeff
        (2 * m) = 0
      rw [map_monomial, coeff_monomial]
      split_ifs with h
      · rw [← h]
        have h3 : (Φ c p).coeff n = 0 := by rw [hp, coeff_zero]
        rw [KF, coeff_map] at h3
        exact h3
      · rw [coeff_zero]
    have hcomap : ∀ c : k, ∀ f : k[X][X],
        Φ c (algebraMap k[X][X] (reesAlgebra I) f) = C ((f.eval (C c * X)).coeff 0) := by
      intro c f
      ext m : 1
      rw [KF]
      show ((Polynomial.map (evalRingHom (C c * X)) (C f)).coeff m).coeff (2 * m) = _
      rw [map_C, coeff_C, coeff_C]
      split_ifs with h
      · rw [h, mul_zero, coe_evalRingHom]
      · rw [coeff_zero]
    have hcom : ∀ c : k, (RingHom.ker (Φ c)).comap (algebraMap k[X][X] (reesAlgebra I)) =
        Ideal.span {X, C X} := by
      intro c
      have he : ∀ g : k[X][X], (g.eval (C c * X)).coeff 0 = (g.coeff 0).coeff 0 := by
        intro g
        conv_lhs => rw [← X_mul_divX_add g]
        rw [eval_add, eval_mul, eval_X, eval_C, coeff_add, mul_right_comm, coeff_mul_X_zero,
          zero_add]
      ext f
      rw [Ideal.mem_comap, RingHom.mem_ker, hcomap, C_eq_zero, he]
      constructor
      · intro h
        obtain ⟨g, hg⟩ := X_dvd_iff.mpr h
        refine Ideal.mem_span_pair.mpr ⟨divX f, C g, ?_⟩
        conv_rhs => rw [← X_mul_divX_add f, hg, C_mul]
        ring
      · intro hf
        obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp hf
        rw [coeff_add, coeff_mul_X_zero, coeff_mul_C, zero_add, coeff_mul_X_zero]
    let m1 : reesAlgebra I := ⟨monomial 1 (X * C X), reesAlgebra.monomial_mem.mpr (by
      rw [pow_one, hI]; exact Ideal.subset_span (by simp))⟩
    let m2 : reesAlgebra I := ⟨monomial 1 (C X ^ 2), reesAlgebra.monomial_mem.mpr (by
      rw [pow_one, hI]; exact Ideal.subset_span (by simp))⟩
    have hc1 : OMA.S_mo_371757.component m1 1 = m1 := Subtype.ext (by
      show monomial 1 ((monomial 1 (X * C X)).coeff 1) = monomial 1 (X * C X)
      rw [coeff_monomial, if_pos rfl])
    have hc2 : OMA.S_mo_371757.component m2 1 = m2 := Subtype.ext (by
      show monomial 1 ((monomial 1 (C X ^ 2)).coeff 1) = monomial 1 (C X ^ 2)
      rw [coeff_monomial, if_pos rfl])
    have F1 : ∀ c : k, (Φ c m1).coeff 1 = c := by
      intro c
      rw [KF]
      show ((Polynomial.map (evalRingHom (C c * X)) (monomial 1 (X * C X))).coeff 1).coeff 2 = c
      rw [map_monomial, coeff_monomial, if_pos rfl, coe_evalRingHom, eval_mul, eval_X, eval_C,
        mul_assoc, ← pow_two, coeff_C_mul_X_pow, if_pos rfl]
    have F2 : ∀ c : k, (Φ c m2).coeff 1 = 1 := by
      intro c
      rw [KF]
      show ((Polynomial.map (evalRingHom (C c * X)) (monomial 1 (C X ^ 2))).coeff 1).coeff 2 = 1
      rw [map_monomial, coeff_monomial, if_pos rfl, coe_evalRingHom, eval_pow, eval_C,
        coeff_X_pow_self]
    have F3 : Φ 0 m1 = 0 := by
      ext m : 1
      rw [KF, coeff_zero]
      show ((Polynomial.map (evalRingHom (C (0 : k) * X)) (monomial 1 (X * C X))).coeff m).coeff
        (2 * m) = 0
      rw [map_monomial, coeff_monomial]
      split_ifs
      · rw [coe_evalRingHom, eval_mul, eval_X, eval_C, C_0, zero_mul, zero_mul, coeff_zero]
      · rw [coeff_zero]
    refine ⟨RingHom.ker (Φ 0), RingHom.ker (Φ 1),
      ⟨RingHom.ker_isPrime _, hhom 0, m2, 1, one_pos, ?_⟩,
      ⟨RingHom.ker_isPrime _, hhom 1, m1, 1, one_pos, ?_⟩, ?_, hcom 0, hcom 1⟩
    · rw [hc2, RingHom.mem_ker]
      intro h
      have h' := F2 0
      rw [h, coeff_zero] at h'
      exact zero_ne_one h'
    · rw [hc1, RingHom.mem_ker]
      intro h
      have h' := F1 1
      rw [h, coeff_zero] at h'
      exact zero_ne_one h'
    · intro h
      have h1 : m1 ∈ RingHom.ker (Φ 0) := RingHom.mem_ker.mpr F3
      rw [h, RingHom.mem_ker] at h1
      have h' := F1 1
      rw [h1, coeff_zero] at h'
      exact zero_ne_one h'
