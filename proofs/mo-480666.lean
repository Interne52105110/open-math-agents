import OMAStatements.S_mo_480666
import Mathlib

/-!
Over the reals a vector killed by every linear functional is zero, and a nonzero multiple of a
vector vanishes only when the vector does; so both sign conditions and the functional condition
all say that the vector is zero. For the incidence vector, evaluating at the head gives
`1 - 0 = 0` when the tail differs from the head, which is impossible; when they agree the two
indicator functions cancel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_480666.main := by
  constructor
  · intro E V _ _ v e
    have key : (∀ F : V →ₗ[ℝ] ℝ, F (v e) = 0) ↔ v e = 0 :=
      Module.forall_dual_apply_eq_zero_iff ℝ (v e)
    rw [key]
    exact ⟨⟨fun ⟨c, hc, h⟩ => (smul_eq_zero.mp h).resolve_left hc.ne',
        fun h => ⟨1, one_pos, by rw [h, smul_zero]⟩⟩,
      ⟨fun ⟨c, hc, h⟩ => (smul_eq_zero.mp h).resolve_left hc.ne,
        fun h => ⟨-1, by norm_num, by rw [h, smul_zero]⟩⟩⟩
  · intro ι _ tail head
    constructor
    · intro h
      by_contra hne
      have h1 := congrFun h head
      simp [OMA.S_mo_480666.incidence, show ¬ head = tail from fun h' => hne h'.symm] at h1
    · rintro rfl
      exact sub_self _
