import OMAStatements.S_mo_75941
import Mathlib

/-!
Conjugations compose and invert, so the elements preserving the function form a subgroup.
-/

theorem OMA.solution : type_of% @OMA.S_mo_75941.main := by
  intro G α _ N hN θ h
  let c (g : G) (x : N) : N := ⟨g * x.val * g⁻¹, hN.conj_mem _ x.property g⟩
  have cm (g k : G) (x : N) : c (g * k) x = c g (c k x) := by
    apply Subtype.ext
    simp [c, mul_assoc]
  have co (x : N) : c 1 x = x := by
    apply Subtype.ext
    simp [c]
  let I : Subgroup G := {
    carrier := {g | ∀ x : N, θ (c g x) = θ x}
    one_mem' := fun x => congrArg θ (co x)
    mul_mem' := by
      intro g k hg hk x
      rw [cm, hg, hk]
    inv_mem' := by
      intro g hg x
      exact (hg (c g⁻¹ x)).symm.trans (by rw [← cm, mul_inv_cancel, co]) }
  exact ⟨I, fun _ => Iff.rfl, fun g hg x => h x ⟨g, hg⟩⟩
