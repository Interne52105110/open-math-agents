import OMAStatements.S_mo_175940
import Mathlib

/-!
Over a field, two coordinate vectors cannot embed linearly in an ideal.
Scaling each by the image of the other would give equal vectors.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_175940.main) := by
  intro h
  let K := ULift ℚ
  obtain ⟨I, _, ⟨e⟩⟩ := (h K K).1 (K × K)
  let x : K × K := (1, 0)
  let y : K × K := (0, 1)
  have he : (e y : K) • x = (e x : K) • y := by
    apply e.injective
    rw [map_smul, map_smul]
    exact Subtype.ext (mul_comm _ _)
  have hy : (e y : K) = 0 := by
    simpa [x, y] using congrArg Prod.fst he
  have hz : y = 0 := e.injective (by rw [map_zero]; exact Subtype.ext hy)
  simp [y] at hz
