import OMAStatements.S_mo_487411
import Mathlib

/-!
Put `i e = e • 1`. The compatibility rule with `a = b = 1` shows that `i` is multiplicative. With
`(1, e, t, 1)` and `(e, 1, 1, t)` it gives `t * (e • 1) = e • t = (e • 1) * t`, so the image of `i`
is central.
-/

theorem OMA.solution : type_of% @OMA.S_mo_487411.main := by
  intro E T _ _ _ h
  refine ⟨{ toFun := fun e => e • (1 : T)
            map_one' := one_smul E 1
            map_mul' := fun e f => ?_ }, fun e => rfl, ?_⟩
  · have h1 := h e f 1 1
    rw [one_mul] at h1
    exact h1.symm
  · rintro _ ⟨e, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro t
    show t * (e • (1 : T)) = (e • (1 : T)) * t
    have h1 := h 1 e t 1
    have h2 := h e 1 1 t
    rw [one_smul, one_mul, mul_one] at h1
    rw [one_smul, mul_one, one_mul] at h2
    rw [h1, h2]
