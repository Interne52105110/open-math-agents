import OMAStatements.S_mo_107820
import Mathlib

/-! The first two differentials are `(a, _) ↦ a` and `(_, b) ↦ -b`. Both tensor maps of the third are
zero while the target `ℚ ⊗ ℚ` is not trivial (the multiplication map sends `1 ⊗ 1` to `1`). The last
two differentials are maps between one-point spaces. -/

theorem OMA.solution : type_of% @OMA.S_mo_107820.main := by
  have hsub : ∀ t : TensorProduct ℚ (PUnit : Type) (PUnit : Type), t = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul x y => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨a, u⟩ ⟨a', u'⟩ h
    have h' : a - 0 = a' - 0 := h
    rw [sub_zero, sub_zero] at h'
    exact Prod.ext h' (Subsingleton.elim _ _)
  · intro c
    exact ⟨(c, PUnit.unit), sub_zero c⟩
  · rintro ⟨u, b⟩ ⟨u', b'⟩ h
    have h' : (0 : ℚ) - b = 0 - b' := h
    rw [zero_sub, zero_sub, neg_inj] at h'
    exact Prod.ext (Subsingleton.elim _ _) h'
  · intro c
    exact ⟨(PUnit.unit, -c), by show (0 : ℚ) - -c = c; ring⟩
  · intro hs
    obtain ⟨x, hx⟩ := hs (TensorProduct.tmul ℚ (1 : ℚ) (1 : ℚ))
    have h0 : (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (0 : (PUnit : Type) →ₗ[ℚ] ℚ)) x.1
        - (TensorProduct.map (0 : (PUnit : Type) →ₗ[ℚ] ℚ) (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) x.2
        = TensorProduct.tmul ℚ (1 : ℚ) (1 : ℚ) := hx
    rw [TensorProduct.map_zero_right, TensorProduct.map_zero_left] at h0
    simp only [LinearMap.zero_apply, sub_zero] at h0
    have h1 := congrArg (TensorProduct.lid ℚ ℚ) h0
    simp at h1
  · intro a b _
    exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · intro c
    exact ⟨(PUnit.unit, PUnit.unit), Subsingleton.elim _ _⟩
  · intro a b _
    exact Prod.ext ((hsub a.1).trans (hsub b.1).symm) ((hsub a.2).trans (hsub b.2).symm)
  · intro c
    exact ⟨(0, 0), (hsub _).trans (hsub c).symm⟩
