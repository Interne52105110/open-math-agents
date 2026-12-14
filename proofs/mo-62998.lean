import OMAStatements.S_mo_62998
import Mathlib

/-!
On the zero dimensional vector group the zero pairing is positive definite.
The prescribed form is zero, so uniqueness of the coefficient fails.
-/

open OMA.S_mo_62998 in
open scoped Manifold ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62998.main) := by
  intro h
  let E := Fin 0 → ℝ
  let _ : Group E := inferInstanceAs (Group (Multiplicative E))
  let _ : LieGroup 𝓘(ℝ, E) ∞ E :=
    { toIsManifold := inferInstance
      contMDiff_mul := contMDiff_fst.add contMDiff_snd
      contMDiff_inv := contMDiff_id.neg }
  have hz (u : LieAlg E E) : u = 0 := by
    change (u : E) = (0 : E)
    exact @Subsingleton.elim E inferInstance _ _
  obtain ⟨α, ha, hc, hu⟩ := h E E 0 (by intros; rfl)
    (fun u hn => (hn (hz u)).elim) (by simp)
  have he : α = 0 := by
    funext x
    ext v
    simpa using ha x v
  subst α
  obtain ⟨r, hr, huniq⟩ := hu 0 hc
  have hall (s : ℝ) : Exact ((0 : Form E E 3) - s • (0 : Form E E 3)) := by
    simpa using hr
  exact zero_ne_one ((huniq 0 (hall 0)).trans (huniq 1 (hall 1)).symm)
