import OMAStatements.S_mo_362553
import Mathlib

/-!
Integral matrices preserve the integer lattice. Descend their additive maps
to the quotient and use the inverse matrix to obtain the inverse map.
-/

open OMA.S_mo_362553 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_362553.main := by
  intro n
  let G := GeneralLinearGroup (Fin n) ℤ
  let L (A : G) : (Fin n → ℝ) →+ (Fin n → ℝ) :=
    { toFun := linearAction A
      map_zero' := by simp [linearAction]
      map_add' := fun x y => mulVec_add _ x y }
  have stable (A : G) : intLattice n ≤ (intLattice n).comap (L A) := by
    intro x hx
    change ∀ i, ∃ k : ℤ, x i = k at hx
    choose z hz using hx
    have e : x = (Int.castRingHom ℝ) ∘ z := funext hz
    subst x
    intro i
    exact ⟨(A.val *ᵥ z) i, (RingHom.map_mulVec (Int.castRingHom ℝ) A.val z i).symm⟩
  let F (A : G) : Torus n →+ Torus n :=
    QuotientAddGroup.map (intLattice n) (intLattice n) (L A) (stable A)
  have one (x : Torus n) : F 1 x = x := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    change QuotientAddGroup.mk (((Int.castRingHom ℝ).mapMatrix (1 : Matrix (Fin n) (Fin n) ℤ)) *ᵥ x) = _
    rw [map_one, one_mulVec]
  have comp (A B : G) (x : Torus n) : F (A * B) x = F A (F B x) := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    change QuotientAddGroup.mk (((Int.castRingHom ℝ).mapMatrix (A.val * B.val)) *ᵥ x) = _
    rw [map_mul, ← mulVec_mulVec]
    rfl
  let φ (A : G) : Torus n ≃+ Torus n :=
    { F A with
      invFun := F A⁻¹
      left_inv := fun x => by change F A⁻¹ (F A x) = x; rw [← comp, inv_mul_cancel, one]
      right_inv := fun x => by change F A (F A⁻¹ x) = x; rw [← comp, mul_inv_cancel, one] }
  refine ⟨φ, AddEquiv.ext one, fun A B => AddEquiv.ext (comp A B), fun _ _ => rfl, ?_⟩
  intro A
  apply (QuotientAddGroup.isQuotientMap_mk (intLattice n)).continuous_iff.mpr
  change Continuous (QuotientAddGroup.mk (s := intLattice n) ∘ linearAction A)
  apply (QuotientAddGroup.isQuotientMap_mk (intLattice n)).continuous.comp
  unfold linearAction Matrix.mulVec dotProduct
  fun_prop
