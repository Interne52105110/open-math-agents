import OMAStatements.S_mo_422918
import Mathlib

/-!
All four parts are elementary algebra.
1. A chart polynomial has the shape `X₀² + X₂ R`; at a point with `x₀ = x₂ = 0` it vanishes,
   and its partial derivatives evaluate to `∂ᵢX₂ · R`, so singularity means `R = 0` there.
2. Over an algebraically closed field: the pencil through a point is `u A(w) + v B(w)`;
   each member is a nonzero form (else `A`, `B` have a common zero) and factors via a root;
   a repeated member has zero discriminant, and the discriminant of `A + d B` is a quadratic
   in `d` which is not identically zero (else an explicit common zero exists, using `2 ≠ 0`).
3. Direct derivative computations.
4. `x² = -uA - vB`, and `v = -B⁻¹ (x² + uA)`.
-/

open OMA.S_mo_422918 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_422918.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ A B sl sd H J z d
    have key : ∀ (R : MvPolynomial (Fin 4) K) (pt : Fin 4 → K), pt 0 = 0 → pt 2 = 0 →
        (singular (X 0 ^ 2 + X 2 * R) pt ↔ eval pt R = 0) := by
      intro R pt h0 h2
      constructor
      · rintro ⟨_, hd⟩
        have := hd 2
        simpa [h2] using this
      · intro hR
        refine ⟨by simp [h0, h2], fun i => ?_⟩
        simp [h0, h2, hR]
    cases sl <;> cases sd <;>
      refine (key _ _ (by simp) (by simp)).trans (iff_of_eq (congrArg (fun w => w = 0) ?_)) <;>
      simp [binaryChart, Binary.val, Binary.pencil] <;> ring
  · intro K _ _ A B hnc
    have hroot : ∀ a b c : K, a ≠ 0 → ∃ r, a * r ^ 2 + b * r + c = 0 := by
      intro a b c ha
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root
        (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c)
        (by rw [Polynomial.degree_quadratic ha]; norm_num)
      have h := hr.eq_zero
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at h
      exact ⟨r, h⟩
    have hzero : ∀ q : Binary K, ∃ Y Z : K, (Y ≠ 0 ∨ Z ≠ 0) ∧ q.val Y Z = 0 := by
      intro q
      by_cases ha : q.a = 0
      · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
        show q.a * 1 ^ 2 + q.b * 1 * 0 + q.c * 0 ^ 2 = 0
        rw [ha]
        ring
      · obtain ⟨r, hr⟩ := hroot q.a q.b q.c ha
        refine ⟨r, 1, Or.inr one_ne_zero, ?_⟩
        show q.a * r ^ 2 + q.b * r * 1 + q.c * 1 ^ 2 = 0
        linear_combination hr
    refine ⟨?_, ?_, ?_⟩
    · intro Y Z hYZ
      refine ⟨B.val Y Z, -A.val Y Z, ?_, ?_⟩
      · rcases hnc Y Z hYZ with h | h
        · exact Or.inr (neg_ne_zero.mpr h)
        · exact Or.inl h
      · intro u v
        have hp : (A.pencil B u v).val Y Z = u * A.val Y Z + v * B.val Y Z := by
          simp only [Binary.val, Binary.pencil]
          ring
        rw [hp]
        constructor <;> intro h <;> linear_combination -h
    · intro s t hst
      set q := A.pencil B s t with hqdef
      by_cases hq : q.a = 0 ∧ q.b = 0 ∧ q.c = 0
      · exfalso
        have hpv : ∀ Y Z, s * A.val Y Z + t * B.val Y Z = 0 := by
          intro Y Z
          obtain ⟨h1, h2, h3⟩ := hq
          rw [hqdef] at h1 h2 h3
          simp only [Binary.pencil] at h1 h2 h3
          simp only [Binary.val]
          linear_combination Y ^ 2 * h1 + Y * Z * h2 + Z ^ 2 * h3
        rcases hst with hs | ht
        · obtain ⟨Y, Z, hYZ, hB⟩ := hzero B
          have hA : A.val Y Z = 0 := by
            have := hpv Y Z
            rw [hB, mul_zero, add_zero] at this
            exact (mul_eq_zero.mp this).resolve_left hs
          rcases hnc Y Z hYZ with h | h
          · exact h hA
          · exact h hB
        · obtain ⟨Y, Z, hYZ, hA⟩ := hzero A
          have hB : B.val Y Z = 0 := by
            have := hpv Y Z
            rw [hA, mul_zero, zero_add] at this
            exact (mul_eq_zero.mp this).resolve_left ht
          rcases hnc Y Z hYZ with h | h
          · exact h hA
          · exact h hB
      · by_cases ha : q.a = 0
        · refine ⟨0, 1, q.b, q.c, Or.inr one_ne_zero, ?_, ?_⟩
          · by_contra h
            exact hq ⟨ha, not_not.mp (fun h' => h (Or.inl h')),
              not_not.mp (fun h' => h (Or.inr h'))⟩
          · intro Y Z
            show q.a * Y ^ 2 + q.b * Y * Z + q.c * Z ^ 2 = _
            rw [ha]
            ring
        · obtain ⟨r, hr⟩ := hroot q.a q.b q.c ha
          refine ⟨1, -r, q.a, q.b + q.a * r, Or.inl one_ne_zero, Or.inl ha, ?_⟩
          intro Y Z
          show q.a * Y ^ 2 + q.b * Y * Z + q.c * Z ^ 2 = _
          linear_combination Z ^ 2 * hr
    · intro h2
      have hrep : ∀ q : Binary K, Repeated q → q.disc = 0 := by
        rintro q ⟨a, b, c, d, _, _, hq, had⟩
        have h10 := hq 1 0
        have h01 := hq 0 1
        have h11 := hq 1 1
        simp only [Binary.val] at h10 h01 h11
        simp only [Binary.disc]
        linear_combination (q.b + a * d + b * c) * (h11 - h10 - h01) - 4 * q.c * h10
          - 4 * a * c * h01 + (a * d - b * c) * had
      have hP : (Polynomial.C (B.b ^ 2 - 4 * B.a * B.c) * Polynomial.X ^ 2 +
          Polynomial.C (2 * A.b * B.b - 4 * A.a * B.c - 4 * B.a * A.c) * Polynomial.X +
          Polynomial.C (A.b ^ 2 - 4 * A.a * A.c)) ≠ 0 := by
        intro hP0
        have e : ∀ x : K, (B.b ^ 2 - 4 * B.a * B.c) * x ^ 2 +
            (2 * A.b * B.b - 4 * A.a * B.c - 4 * B.a * A.c) * x +
            (A.b ^ 2 - 4 * A.a * A.c) = 0 := by
          intro x
          have := congrArg (Polynomial.eval x) hP0
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero] at this
          exact this
        have hc0 : A.b ^ 2 - 4 * A.a * A.c = 0 := by linear_combination e 0
        have h2c : (2 : K) * (B.b ^ 2 - 4 * B.a * B.c) = 0 := by
          linear_combination e 1 + e (-1) - 2 * hc0
        have hc2 : B.b ^ 2 - 4 * B.a * B.c = 0 := (mul_eq_zero.mp h2c).resolve_left h2
        have hc1 : 2 * A.b * B.b - 4 * A.a * B.c - 4 * B.a * A.c = 0 := by
          linear_combination e 1 - hc0 - hc2
        by_cases haa : A.a = 0
        · by_cases hac : A.c = 0
          · have hb : A.b = 0 := by
              have : A.b ^ 2 = 0 := by linear_combination hc0 + 4 * A.c * haa
              exact (pow_eq_zero_iff two_ne_zero).mp this
            obtain ⟨Y, Z, hYZ, hB⟩ := hzero B
            have hA : A.val Y Z = 0 := by
              show A.a * Y ^ 2 + A.b * Y * Z + A.c * Z ^ 2 = 0
              rw [haa, hb, hac]
              ring
            rcases hnc Y Z hYZ with h | h
            · exact h hA
            · exact h hB
          · have hA : A.val (2 * A.c) (-A.b) = 0 := by
              show A.a * (2 * A.c) ^ 2 + A.b * (2 * A.c) * (-A.b) + A.c * (-A.b) ^ 2 = 0
              linear_combination (-A.c) * hc0
            have hB : B.val (2 * A.c) (-A.b) = 0 := by
              show B.a * (2 * A.c) ^ 2 + B.b * (2 * A.c) * (-A.b) + B.c * (-A.b) ^ 2 = 0
              linear_combination (-A.c) * hc1 + B.c * hc0
            rcases hnc (2 * A.c) (-A.b) (Or.inl (mul_ne_zero h2 hac)) with h | h
            · exact h hA
            · exact h hB
        · have hA : A.val (-A.b) (2 * A.a) = 0 := by
            show A.a * (-A.b) ^ 2 + A.b * (-A.b) * (2 * A.a) + A.c * (2 * A.a) ^ 2 = 0
            linear_combination (-A.a) * hc0
          have hB : B.val (-A.b) (2 * A.a) = 0 := by
            show B.a * (-A.b) ^ 2 + B.b * (-A.b) * (2 * A.a) + B.c * (2 * A.a) ^ 2 = 0
            linear_combination B.a * hc0 - A.a * hc1
          rcases hnc (-A.b) (2 * A.a) (Or.inr (mul_ne_zero h2 haa)) with h | h
          · exact h hA
          · exact h hB
      refine (((Polynomial.finite_setOfPred_isRoot hP).image some).insert none).subset ?_
      intro p hp
      cases p with
      | none => exact Set.mem_insert _ _
      | some d =>
        refine Set.mem_insert_of_mem _ ⟨d, ?_, rfl⟩
        have hd : (A.pencil B 1 d).disc = 0 := hrep _ hp
        simp only [Binary.disc, Binary.pencil] at hd
        show Polynomial.eval d _ = 0
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        linear_combination hd
  · intro K _ p
    have e0 : eval p (affineChart true : MvPolynomial (Fin 4) K) = p 0 ^ 2 - p 3 * p 2 := by
      simp [affineChart]
    have e2 : eval p (pderiv 2 (affineChart true : MvPolynomial (Fin 4) K)) = -p 3 := by
      simp [affineChart]
    have e3 : eval p (pderiv 3 (affineChart true : MvPolynomial (Fin 4) K)) = -p 2 := by
      simp [affineChart]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, hd⟩
      have := hd 2
      simp [affineChart] at this
    · constructor
      · rintro ⟨h0, hd⟩
        have hp3 : p 3 = 0 := by
          have := hd 2
          rw [e2] at this
          exact neg_eq_zero.mp this
        have hp2 : p 2 = 0 := by
          have := hd 3
          rw [e3] at this
          exact neg_eq_zero.mp this
        have hp0 : p 0 ^ 2 = 0 := by
          rw [e0, hp3, hp2] at h0
          linear_combination h0
        exact ⟨(pow_eq_zero_iff two_ne_zero).mp hp0, hp2, hp3⟩
      · rintro ⟨hp0, hp2, hp3⟩
        refine ⟨by rw [e0, hp0, hp2]; ring, fun i => ?_⟩
        simp [affineChart, hp0, hp2, hp3]
  · intro R _ x u v A B h
    have mem : ∀ a b z : R, (∃ c e, c * a + e * b = z) →
        z ∈ (Ideal.span ({a, b} : Set R) : Set R) :=
      fun a b z hz => SetLike.mem_coe.mpr (Ideal.mem_span_pair.mpr hz)
    constructor
    · intro hB
      obtain ⟨Bi, hBi⟩ := hB.exists_left_inv
      apply le_antisymm <;> rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      · exact ⟨mem _ _ _ ⟨1, 0, by ring⟩,
          mem _ _ _ ⟨-(Bi * A), -Bi, by linear_combination (-Bi) * h + v * hBi⟩⟩
      · exact ⟨mem _ _ _ ⟨1, 0, by ring⟩, mem _ _ _ ⟨-A, -B, by linear_combination (-1 : R) * h⟩⟩
    · intro hA
      obtain ⟨Ai, hAi⟩ := hA.exists_left_inv
      apply le_antisymm <;> rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      · exact ⟨mem _ _ _ ⟨-(Ai * B), -Ai, by linear_combination (-Ai) * h + u * hAi⟩,
          mem _ _ _ ⟨1, 0, by ring⟩⟩
      · exact ⟨mem _ _ _ ⟨0, 1, by ring⟩, mem _ _ _ ⟨-A, -B, by linear_combination (-1 : R) * h⟩⟩
