import OMAStatements.S_mo_270145
import Mathlib

/-!
False as stated: in a preadditive category the zero natural transformation `𝟭 C ⟶ 𝟭 C`
exists, so if `End (𝟭 C)` is a subsingleton then `𝟙 X = 0` for every object `X`,
i.e. every object is zero.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270145.main) := by
  rintro ⟨C, _, _, ⟨X, hX⟩, hs⟩
  let z : 𝟭 C ⟶ 𝟭 C :=
    { app := fun _ => 0
      naturality := by intros; simp }
  have he : 𝟙 (𝟭 C) = z := Subsingleton.elim _ _
  have h2 : 𝟙 X = 0 := NatTrans.congr_app he X
  exact hX ((IsZero.iff_id_eq_zero X).mpr h2)
