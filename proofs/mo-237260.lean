import OMAStatements.S_mo_237260
import Mathlib

/-!
Use the reverse triangle inequality on the complement, then decompose each kernel vector.
-/

theorem OMA.solution : type_of% @OMA.S_mo_237260.main := by
  intro E F G _ _ _ _ _ _ S A P B c ε D L _ hc hk hd ha hp
  have bound : ∀ x ∈ B, (c - ε) * ‖x‖ ≤ ‖L x‖ := by
    intro x hx
    change _ ≤ ‖D x + P (S x)‖
    linarith [ha x hx, hp x hx, norm_sub_le (D x + P (S x)) (P (S x)),
      congrArg norm (add_sub_cancel_right (D x) (P (S x)))]
  have inj : ∀ x ∈ B, L x = 0 → x = 0 := by
    intro x hx h
    by_contra hn
    have hb := bound x hx
    rw [h, norm_zero] at hb
    exact (mul_pos (sub_pos.mpr hc) (norm_pos_iff.mpr hn)).not_ge hb
  have sub : LinearMap.ker D ≤ LinearMap.ker L := by
    rw [hk]
    intro x hx
    exact LinearMap.mem_ker.mpr (by simp [L, LinearMap.mem_ker.mp hx])
  refine ⟨le_antisymm ?_ sub, bound, inj⟩
  intro x hx
  obtain ⟨a, ha', b, hb, rfl⟩ := hd x
  rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.mp (sub ha'), zero_add] at hx
  rwa [inj b hb hx, add_zero]
