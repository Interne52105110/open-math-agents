import OMAStatements.S_mo_229423
import Mathlib

/-!
The commutator is constant on the collapsed wedge. Descend it by the quotient topology.
-/

open OMA.S_mo_229423 in
theorem OMA.solution : type_of% @OMA.S_mo_229423.main := by
  intro G _ _ _
  have hc : Continuous (OMA.S_mo_229423.commutator G) := by
    unfold OMA.S_mo_229423.commutator
    fun_prop
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro x y
    simp [OMA.S_mo_229423.commutator, mul_assoc]
  · intro x y
    change x * y * x⁻¹ * y⁻¹ = 1 ↔ x * y = y * x
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  · have hw (p : G × G) (h : p.1 = 1 ∨ p.2 = 1) : OMA.S_mo_229423.commutator G p = 1 := by
      rcases h with h | h <;> simp [OMA.S_mo_229423.commutator, h]
    have hr : ∀ p q, (wedgeSetoid G).r p q → OMA.S_mo_229423.commutator G p = OMA.S_mo_229423.commutator G q := by
      intro p q h
      rcases h with rfl | ⟨hp, hq⟩
      · rfl
      · rw [hw p hp, hw q hq]
    refine ⟨Quotient.lift (OMA.S_mo_229423.commutator G) hr, ⟨?_, fun _ => rfl⟩, ?_⟩
    · exact continuous_quot_lift _ hc
    · intro g hg
      funext x
      exact Quotient.inductionOn x hg.2
