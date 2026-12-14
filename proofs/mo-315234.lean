import OMAStatements.S_mo_315234
import Mathlib

/-!
The actions cancel by applying the inverse on numerators and denominators.
A projective prime is determined by its homogeneous elements, whose membership
is unchanged by unit scaling. Substitution of negative X realizes this scaling.
-/

open OMA.S_mo_315234 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_315234.main := by
  have scaleFix (S : Type) [CommRing S] (A : ℕ → S → Prop)
      (u : Sˣ) (σ : S ≃+* S) (hσ : IsGradedAut A σ)
      (hs : ∀ d a, A d a → σ a = (u : S) ^ d * a) :
      (∀ P : ProjPt A, projMap A σ hσ P = P) ∧
      (∀ (d m : ℕ) (f a : S), A d f → A (m * d) a → f ^ m * σ a = (σ f) ^ m * a) := by
    constructor
    · intro P
      let Q := projMap A σ hσ P
      have same (d : ℕ) (a : S) (ha : A d a) : Q.val a ↔ P.val a := by
        change P.val (σ a) ↔ _
        rw [hs d a ha]
        have mul := P.property.2.2.1
        refine ⟨fun h => ?_, mul _ _⟩
        have h' := mul (↑(u⁻¹) ^ d : S) _ h
        rwa [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul] at h'
      apply Subtype.ext
      funext a
      apply propext
      change Q.val a ↔ P.val a
      rw [Q.property.2.2.2.2.2.1 a, P.property.2.2.2.2.2.1 a]
      exact exists_congr fun l => and_congr_right fun _ =>
        forall_congr' fun x => forall_congr' fun _ => same x.1 x.2.1 x.2.2
    · intro d m f a hf ha
      rw [hs _ _ ha, hs _ _ hf, Nat.mul_comm m d, pow_mul, mul_pow]
      ring
  refine ⟨?_, ?_, ?_, scaleFix, ?_⟩
  · intro S _ A φ ψ hφ hψ
    refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
    intro P
    apply Subtype.ext
    funext a
    change P.val (φ (φ.symm a)) = P.val a
    rw [φ.apply_symm_apply]
  · intro S _ A φ hφ d k f x y
    unfold FracEq
    apply exists_congr
    intro r
    conv_lhs => rw [← φ.injective.eq_iff]
    simp only [map_mul, map_pow, map_sub, map_zero, mapFrac]
  · intro S _ A φ hφ k
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro s
      apply Subtype.ext
      funext d f hd hf
      apply Subtype.ext
      simp [pullbackSec, mapFrac]
      have aux (g : S) (hg : A d g) (e : g = f) :
          (s.val d g hd hg).val = (s.val d f hd hf).val := by
        subst g
        rfl
      exact aux _ _ (φ.symm_apply_apply f)
    · intro ψ hψ inj he a ha
      exact congrArg Subtype.val (inj ⟨φ a, (hφ k a).mp ha⟩ ⟨ψ a, (hψ k a).mp ha⟩
        (he (canonSec A k ⟨a, ha⟩)))
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨fun d => ⟨0, (map_zero (monomial d)).symm⟩, ?_, ?_,
        ⟨1, monomial_zero_one.symm⟩, ?_⟩
      · rintro d _ _ ⟨c, rfl⟩ ⟨e, rfl⟩
        exact ⟨c + e, (map_add (monomial d) c e).symm⟩
      · rintro d _ ⟨c, rfl⟩
        exact ⟨-c, (map_neg (monomial d) c).symm⟩
      · rintro d m _ _ ⟨c, rfl⟩ ⟨e, rfl⟩
        exact ⟨c * e, monomial_mul_monomial d m c e⟩
    · refine ⟨⟨fun p => p = 0, rfl, ?_, ?_, one_ne_zero, fun _ _ => mul_eq_zero.mp,
        ?_, ⟨1, X, le_rfl, ⟨1, monomial_one_one_eq_X.symm⟩, X_ne_zero⟩⟩⟩
      · rintro _ _ rfl rfl
        exact add_zero _
      · rintro r _ rfl
        exact mul_zero r
      · intro p
        constructor
        · intro hp
          exact ⟨[], hp, by simp⟩
        · rintro ⟨l, rfl, hl⟩
          apply List.sum_eq_zero
          intro a ha
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          exact hl x hx
    · let σ : ℤ[X] ≃+* ℤ[X] := algEquivAevalNegX.toRingEquiv
      have mono (d : ℕ) (c : ℤ) :
          σ (monomial d c) = monomial d ((-1) ^ d * c) := by
        change aeval (-X : ℤ[X]) _ = _
        rw [aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_neg, map_one,
          neg_eq_neg_one_mul (X : ℤ[X]), mul_pow]
        change C c * _ = _
        ring
      have graded : IsGradedAut polyGrading σ := by
        have forward (d : ℕ) (p : ℤ[X]) (hp : polyGrading d p) : polyGrading d (σ p) := by
          obtain ⟨c, rfl⟩ := hp
          exact ⟨_, mono d c⟩
        intro d p
        refine ⟨forward d p, fun h => ?_⟩
        have inv : σ (σ p) = p := by
          change aeval (-X : ℤ[X]) (aeval (-X : ℤ[X]) p) = p
          rw [← comp_eq_aeval, ← comp_eq_aeval]
          exact comp_neg_X_comp_neg_X p
        rw [← inv]
        exact forward d (σ p) h
      refine ⟨σ, graded, ?_, scaleFix _ _ (-1) σ graded ?_⟩
      · intro h
        have hx : σ X = X := DFunLike.congr_fun h X
        change aeval (-X : ℤ[X]) X = X at hx
        rw [aeval_X] at hx
        have bad := congrArg (fun p : ℤ[X] => p.coeff 1) hx
        norm_num at bad
      · rintro d _ ⟨c, rfl⟩
        rw [mono, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
          map_mul, map_pow, map_neg, map_one]
        change _ = (-1 : ℤ[X]) ^ d * _
        ring
