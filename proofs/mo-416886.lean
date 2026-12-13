import OMAStatements.S_mo_416886
import Mathlib

/-!
The action trivializes the bundle by transporting the vector to the given
coset. Differentiate the three affine factors and lift the quotient component
of the differential before correcting its second component.
-/

open OMA.S_mo_416886 in
theorem OMA.solution : type_of% @OMA.S_mo_416886.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ K V _
    let F : AssocBundle G K V → (G ⧸ K) × V :=
      Quotient.lift (fun p : G × V => (QuotientGroup.mk p.1, p.1 • p.2)) (by
        intro p q h
        obtain ⟨k, hk, hv⟩ := h
        apply Prod.ext
        · change (p.1 : G ⧸ K) = q.1
          rw [QuotientGroup.eq, ← hk, inv_mul_cancel_left]
          exact k.property
        · change p.1 • p.2 = q.1 • q.2
          rw [← hk, ← hv, mul_smul, smul_inv_smul])
    have hi : Function.Injective F := by
      intro x y
      induction x using Quotient.inductionOn with
      | _ p =>
        induction y using Quotient.inductionOn with
        | _ q =>
          intro e
          have he : (p.1 : G ⧸ K) = q.1 := congrArg Prod.fst e
          have hv : p.1 • p.2 = q.1 • q.2 := congrArg Prod.snd e
          apply Quotient.sound
          refine ⟨⟨p.1⁻¹ * q.1, QuotientGroup.eq.mp he⟩, mul_inv_cancel_left _ _, ?_⟩
          change (p.1⁻¹ * q.1)⁻¹ • p.2 = q.2
          rw [mul_inv_rev, inv_inv, mul_smul, hv, inv_smul_smul]
    have hs : Function.Surjective F := by
      rintro ⟨x, v⟩
      obtain ⟨g, rfl⟩ := Quotient.exists_rep x
      exact ⟨Quotient.mk _ (g, g⁻¹ • v), Prod.ext rfl (smul_inv_smul g v)⟩
    exact ⟨Equiv.ofBijective F ⟨hi, hs⟩, fun _ _ => rfl⟩
  · intro A _ _ g X U V
    have d (Z : A) : HasDerivAt (fun t : ℝ => t • Z) Z 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const Z
    have h := ((((hasDerivAt_const (0 : ℝ) (g : A)).mul
      ((hasDerivAt_const (0 : ℝ) (1 : A)).add (d U))).mul
      ((hasDerivAt_const (0 : ℝ) X).add (d V))).mul
      ((hasDerivAt_const (0 : ℝ) (1 : A)).sub (d U))).mul
      (hasDerivAt_const (0 : ℝ) ((g⁻¹ : Aˣ) : A))
    convert h using 1
    · rfl
    · simp
      noncomm_ring
  · intro L _ _ K T X
    let D : (L × L) →ₗ[ℝ] (L ⧸ K) × L :=
      { toFun := fun p => (K.mkQ p.1, T (⁅p.1, X⁆ + p.2))
        map_add' := by
          intro a b
          simp [add_lie, add_left_comm, add_comm]
        map_smul' := by
          intro r a
          simp [smul_lie, smul_add] }
    refine ⟨D, fun _ _ => rfl, ?_, ?_⟩
    · rintro ⟨x, y⟩
      obtain ⟨z, rfl⟩ := K.mkQ_surjective x
      refine ⟨(z, T.symm y - ⁅z, X⁆), Prod.ext rfl ?_⟩
      change T (⁅z, X⁆ + (T.symm y - ⁅z, X⁆)) = y
      rw [add_comm, sub_add_cancel, T.apply_symm_apply]
    · intro a b
      change (K.mkQ a, T (⁅a, X⁆ + b)) = ((0 : L ⧸ K), (0 : L)) ↔ _
      rw [Prod.mk.injEq, show K.mkQ a = 0 ↔ a ∈ K from Submodule.Quotient.mk_eq_zero K, T.map_eq_zero_iff, add_comm, add_eq_zero_iff_eq_neg]
