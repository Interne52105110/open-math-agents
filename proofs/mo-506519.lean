import OMAStatements.S_mo_506519
import Mathlib

/-!
A derivation `d` corresponds to the algebra hom `a ↦ (a, d a)` into the dual numbers, and an
algebra hom `s` with first component the identity gives back the derivation `a ↦ (s a).snd`
(the Leibniz rule is the second component of `s (a * b) = s a * s b`). The pointed version is
the same with first component `p a`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_506519.main := by
  intro k A _ _ _
  constructor
  · refine ⟨{ toFun := fun d => ⟨{
                toFun := fun a => TrivSqZeroExt.inl a + TrivSqZeroExt.inr (d a),
                map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_,
                commutes' := ?_ }, ?_⟩,
              invFun := fun s => Derivation.mk'
                { toFun := fun a => (s.1 a).snd, map_add' := ?_, map_smul' := ?_ } ?_,
              left_inv := ?_,
              right_inv := ?_ }⟩
    · refine TrivSqZeroExt.ext ?_ ?_ <;> simp
    · intro a b
      refine TrivSqZeroExt.ext ?_ ?_
      · simp
      · simp [Derivation.leibniz]
        ring
    · refine TrivSqZeroExt.ext ?_ ?_ <;> simp
    · intro a b
      refine TrivSqZeroExt.ext ?_ ?_
      · simp
      · simp
    · intro r
      refine TrivSqZeroExt.ext ?_ ?_ <;> simp [TrivSqZeroExt.algebraMap_eq_inl']
    · intro a
      simp
    · intro a b
      simp
    · intro r a
      simp
    · intro a b
      show (s.1 (a * b)).snd = a • (s.1 b).snd + b • (s.1 a).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, s.2 a, s.2 b]
      simp
      ring
    · intro d
      ext a
      simp
    · rintro ⟨s, hs⟩
      apply Subtype.ext
      refine AlgHom.ext fun a => TrivSqZeroExt.ext ?_ ?_
      · simp [hs a]
      · simp
  · intro p
    have h0 : ∀ D : OMA.S_mo_506519.PointDerivation k A p, D.toFun 0 = 0 := fun D => by
      simpa using D.map_smul' 0 0
    have h1 : ∀ D : OMA.S_mo_506519.PointDerivation k A p, D.toFun 1 = 0 := fun D => by
      simpa using D.leibniz' 1 1
    have hal : ∀ (D : OMA.S_mo_506519.PointDerivation k A p) (r : k),
        D.toFun (algebraMap k A r) = 0 := fun D r => by
      rw [Algebra.algebraMap_eq_smul_one, D.map_smul', h1 D, mul_zero]
    have hext : ∀ D D' : OMA.S_mo_506519.PointDerivation k A p, D.toFun = D'.toFun → D = D' := by
      intro D D' h
      cases D
      cases D'
      cases h
      rfl
    refine ⟨{ toFun := fun D => ⟨{
                toFun := fun a => TrivSqZeroExt.inl (p a) + TrivSqZeroExt.inr (D.toFun a),
                map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_,
                commutes' := ?_ }, ?_⟩,
              invFun := fun s => ⟨fun a => (s.1 a).snd, ?_, ?_, ?_⟩,
              left_inv := ?_,
              right_inv := ?_ }⟩
    · refine TrivSqZeroExt.ext ?_ ?_ <;> simp [h1 D]
    · intro a b
      refine TrivSqZeroExt.ext ?_ ?_
      · simp
      · simp [D.leibniz']
        ring
    · refine TrivSqZeroExt.ext ?_ ?_ <;> simp [h0 D]
    · intro a b
      refine TrivSqZeroExt.ext ?_ ?_
      · simp
      · simp [D.map_add']
    · intro r
      refine TrivSqZeroExt.ext ?_ ?_ <;> simp [hal D, TrivSqZeroExt.algebraMap_eq_inl']
    · intro a
      simp
    · intro a b
      simp
    · intro r a
      simp
    · intro a b
      rw [map_mul, TrivSqZeroExt.snd_mul, s.2 a, s.2 b]
      simp
      ring
    · intro D
      apply hext
      funext a
      simp
    · rintro ⟨s, hs⟩
      apply Subtype.ext
      refine AlgHom.ext fun a => TrivSqZeroExt.ext ?_ ?_
      · simp [hs a]
      · simp
