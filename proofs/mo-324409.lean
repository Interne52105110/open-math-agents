import OMAStatements.S_mo_324409
import Mathlib

/-!
Use simplicity and the commutativity criterion for alternating groups. The stabilizer is the image of the alternating group on the five remaining points.
-/

theorem OMA.solution : type_of% @OMA.S_mo_324409.main := by
  have nc (n : ℕ) (hn : 3 < n) : ∃ g h : alternatingGroup (Fin n), g * h ≠ h * g := by
    by_contra! h
    have he := alternatingGroup.isMulCommutative_iff_card_le_three.mp
      (isMulCommutative_iff.mpr h)
    simp at he
    exact hn.not_ge he
  refine ⟨alternatingGroup.isSimpleGroup (by simp), nc 6 (by decide),
    alternatingGroup.isSimpleGroup (by simp), nc 5 (by decide), ?_⟩
  let s := (Finset.univ : Finset (Fin 6)).erase 0
  have eq : MulAction.stabilizer (alternatingGroup (Fin 6)) (0 : Fin 6) =
      (alternatingGroup.ofSubtype s).range := by
    ext g
    rw [alternatingGroup.mem_range_ofSubtype_iff, MulAction.mem_stabilizer_iff]
    change (g : Equiv.Perm (Fin 6)) 0 = 0 ↔ _
    simp [s, Finset.subset_iff, Equiv.Perm.mem_support]
    grind
  let e : s ≃ Fin 5 := Fintype.equivFinOfCardEq (by simp [s])
  exact ⟨(MulEquiv.subgroupCongr eq).trans
    ((MonoidHom.ofInjective (alternatingGroup.ofSubtype_injective (s := s))).symm.trans
      e.altCongrHom)⟩
