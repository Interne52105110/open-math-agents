import OMAStatements.S_mo_202983
import Mathlib

/-!
If F were represented by M, the sections a and b would correspond to maps X ⟶ M. By naturality
their restrictions to each U x agree, so the maps agree at every point x, hence are equal, and
then a = b.
-/

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_202983.main := by
  rintro F X a b U hU hab hne ⟨M, ⟨e⟩⟩
  apply hne
  have key : e.hom.app (op X) a = e.hom.app (op X) b := by
    apply TopCat.ext
    intro x
    let ι : TopCat.of (U x) ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    have h1 := NatTrans.naturality_apply e.hom ι.op a
    have h2 := NatTrans.naturality_apply e.hom ι.op b
    have h3 : (yoneda.obj M).map ι.op (e.hom.app (op X) a) =
        (yoneda.obj M).map ι.op (e.hom.app (op X) b) :=
      h1.symm.trans ((congrArg (e.hom.app _) (hab x)).trans h2)
    have h4 : ι ≫ e.hom.app (op X) a = ι ≫ e.hom.app (op X) b := h3
    exact ConcreteCategory.congr_hom h4 ⟨x, hU x⟩
  calc a = e.inv.app _ (e.hom.app _ a) := (Iso.hom_inv_id_app_apply e (op X) a).symm
    _ = e.inv.app _ (e.hom.app _ b) := by rw [key]
    _ = b := Iso.hom_inv_id_app_apply e (op X) b
