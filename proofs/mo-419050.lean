import OMAStatements.S_mo_419050
import Mathlib

/-!
Extend the coordinates linearly on the basis. The equations say that
this map kills the range, so it descends uniquely to the quotient.
-/

open OMA.S_mo_419050 in
theorem OMA.solution : type_of% @OMA.S_mo_419050.main := by
  intro R D E I J _ _ _ _ _ _ _ a b d S _ _
  have aux : ∀ (T : Type) [CommRing T] [Algebra R T]
      (q : (E ⧸ d.range) →ₗ[R] T), cuts a b d (coords b d.range q) := by
    intro T _ _ q k
    let f := q.comp d.range.mkQ
    have h := congrArg f (b.sum_repr (d (a k)))
    rw [map_sum] at h
    simp only [map_smul, Algebra.smul_def] at h
    have hz : d.range.mkQ (d (a k)) = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨_, rfl⟩
    exact h.trans (by rw [show f (d (a k)) = q (d.range.mkQ (d (a k))) from rfl, hz, map_zero])
  refine ⟨?_, ?_, ?_⟩
  · intro j u hu
    constructor
    · intro hc
      let f := b.constr R u
      have hf : f.comp d = 0 := by
        apply a.ext
        intro k
        change f (d (a k)) = 0
        rw [← b.sum_repr (d (a k)), map_sum]
        simp only [map_smul, f, Module.Basis.constr_basis, Algebra.smul_def]
        exact hc k
      have hk : d.range ≤ f.ker := by
        rintro _ ⟨x, rfl⟩
        exact DFunLike.congr_fun hf x
      let q := d.range.liftQ f hk
      have hq : coords b d.range q = u := by
        funext i
        change f (b i) = u i
        exact b.constr_basis R u i
      refine ⟨q, ⟨by rw [hq, hu], hq⟩, ?_⟩
      intro p hp
      have he : p.comp d.range.mkQ = q.comp d.range.mkQ := by
        apply b.ext
        intro i
        exact congrFun (hp.2.trans hq.symm) i
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := d.range.mkQ_surjective x
      exact DFunLike.congr_fun he y
    · rintro ⟨q, ⟨_, rfl⟩, _⟩
      exact aux S q
  · intro T _ _ f q
    exact ⟨rfl, aux T (f.toLinearMap.comp q)⟩
  · intro q k v hv
    exact ⟨hv, rfl, aux S (v • q)⟩