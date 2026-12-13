import OMAStatements.S_mo_49479
import Mathlib

/-!
Upper unipotent matrices multiply by adding the off-diagonal entries.
Reading back that entry gives injectivity and the converse criterion.
-/

theorem OMA.solution : type_of% @OMA.S_mo_49479.main := by
  have make (G R : Type) [Group G] [CommRing R] (ψ : G → R)
      (h : ψ 1 = 0) (p : ∀ g h, ψ (g * h) = ψ g + ψ h) :
      ∃ ρ : G →* Matrix.SpecialLinearGroup (Fin 2) R,
        ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) R) = !![1, ψ g; 0, 1] := by
    refine ⟨{ toFun := fun g => ⟨!![1, ψ g; 0, 1], by simp [Matrix.det_fin_two]⟩
              map_one' := ?_
              map_mul' := ?_ }, fun _ => rfl⟩
    · apply Subtype.ext
      change !![1, ψ 1; 0, 1] = (1 : Matrix (Fin 2) (Fin 2) R)
      rw [h, Matrix.one_fin_two]
    · intro a b
      apply Subtype.ext
      change !![1, ψ (a * b); 0, 1] =
        !![1, ψ a; 0, 1] * !![1, ψ b; 0, 1]
      simp [p, add_comm]
  constructor
  · intro R _
    obtain ⟨φ, h⟩ := make (Multiplicative R) R Multiplicative.toAdd rfl (fun _ _ => rfl)
    refine ⟨φ, ?_, fun a => h _, ?_⟩
    · intro a b e
      have he := h a
      rw [e, h] at he
      exact Multiplicative.toAdd.injective
        (congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) he.symm)
    · intro a n
      rw [← map_pow, h, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
  · intro G R _ _ ψ
    refine ⟨?_, fun h => make G R ψ h.1 h.2⟩
    rintro ⟨ρ, h⟩
    constructor
    · have he := h 1
      rw [map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_fin_two] at he
      exact congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) he.symm
    · intro a b
      have he := h (a * b)
      rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, h, h, Matrix.mul_fin_two] at he
      simpa [add_comm] using congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) he.symm
