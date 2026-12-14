import OMAStatements.S_mo_198920
import Mathlib

/-!
With a trivial endpoint, the kernel or range condition reduces to triviality of a map. The kernel of abelianization in the symmetric group contains a nonidentity commutator.
-/

open OMA.S_mo_198920 in
theorem OMA.solution : type_of% @OMA.S_mo_198920.main := by
  have fast (A B C : Type) [Group A] [Group B] [Group C] [Subsingleton C]
      (α : A →* B) (β : B →* C) : IsFast α β ↔ ∀ a, α a = 1 := by
    constructor
    · intro h a
      change a ∈ α.ker
      rw [← show (β.comp α).ker = α.ker from h]
      exact MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
    · intro h
      exact SetLike.ext fun a => iff_of_true
        (MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)) (MonoidHom.mem_ker.mpr (h a))
  refine ⟨fast, ?_, ?_⟩
  · intro A B C _ _ _ _ α β
    constructor
    · intro h b
      have hb : β b ∈ β.range := ⟨b, rfl⟩
      rw [← show (β.comp α).range = β.range from h] at hb
      obtain ⟨a, ha⟩ := hb
      exact ha.symm.trans ((congrArg (β.comp α) (Subsingleton.elim a 1)).trans (map_one _))
    · intro h
      apply SetLike.ext
      intro c
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨α a, rfl⟩
      · rintro ⟨b, rfl⟩
        exact ⟨1, (map_one _).trans (h b).symm⟩
  · let B := Equiv.Perm (Fin 3)
    let p : B →* Abelianization B := Abelianization.of
    let α := p.ker.subtype
    refine ⟨↥p.ker, B, inferInstance, inferInstance, α, (fast _ _ _ _ _).mpr ?_, ?_⟩
    · intro x
      refine QuotientGroup.induction_on x ?_
      intro y
      exact (Abelianization.map_of α y).trans y.property
    · intro hf
      let a : B := Equiv.swap 0 1
      let b : B := Equiv.swap 1 2
      have hc : a * b * (b * a)⁻¹ ∈ p.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, mul_comm (p b), mul_inv_cancel]
      have he := (fast _ _ _ _ _).mp hf ⟨_, hc⟩
      have hab : a * b = b * a := mul_inv_eq_one.mp he
      have h0 := congrArg (fun σ : B => σ (0 : Fin 3)) hab
      exact (by decide : (1 : Fin 3) ≠ 2) h0
