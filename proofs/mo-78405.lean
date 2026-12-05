import OMAStatements.S_mo_78405
import Mathlib

/-!
The one-crossing curl is a planar knot diagram, so it is the diagram of some object. Its
oriented smoothing is oriented, so the third condition makes it the diagram of an object too,
hence a knot; but the smoothing has two components (the strand successor fixes both incoming
ends), a contradiction. All finite facts are checked by `decide +kernel`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_78405.main := by
  rintro ⟨C, _, diagram, hknot, hsurj, hsmooth⟩
  have key : ∀ D : OMA.S_mo_78405.Diagram, D.planarKnot →
      (∃ c : Fin D.n, D.resolution c = none ∧ (D.smooth c false).oriented ∧
        ¬ (D.smooth c false).knot) → False := by
    rintro D hP ⟨c, hc, hO, hK⟩
    obtain ⟨X, rfl⟩ := hsurj D hP
    obtain ⟨Y, hY, -⟩ := hsmooth X c false hc hO
    exact hK (hY ▸ hknot Y)
  exact key ⟨1, Equiv.prodCongr (Equiv.refl (Fin 1)) Fin.revPerm,
      fun d => decide (d.2.val < 2), fun _ => true, fun _ => none⟩
    (by
      unfold OMA.S_mo_78405.Diagram.planarKnot OMA.S_mo_78405.Diagram.oriented
        OMA.S_mo_78405.Diagram.knot
      decide +kernel)
    ⟨⟨0, Nat.one_pos⟩, rfl,
      by
        unfold OMA.S_mo_78405.Diagram.oriented
        decide +kernel,
      by
        unfold OMA.S_mo_78405.Diagram.knot
        decide +kernel⟩
