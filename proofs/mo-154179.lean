import OMAStatements.S_mo_154179
import Mathlib

/-!
A polynomial in the old variables recovers the added coordinate from its
kernel. Count ideals by finite generating sets and vary a nonzero vector.
-/

open OMA.S_mo_154179 MvPolynomial Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_154179.main := by
  intro k A _ _ _ n x sur hx V graph ideal
  have inj : Function.Injective ideal := by
    intro a b e
    obtain ⟨p, hp⟩ := sur a.val
    have mem : X none - rename some p ∈ ideal a := by
      rw [show ideal a = RingHom.ker (aeval (R := k) (graph a)) from rfl,
        RingHom.mem_ker, map_sub, aeval_X, aeval_rename]
      exact sub_eq_zero.mpr hp.symm
    rw [e, show ideal b = RingHom.ker (aeval (R := k) (graph b)) from rfl,
      RingHom.mem_ker, map_sub, aeval_X, aeval_rename] at mem
    exact Subtype.ext (hp.symm.trans (sub_eq_zero.mp mem).symm)
  refine ⟨?_, inj, ?_⟩
  · intro a
    constructor
    · intro y
      obtain ⟨p, rfl⟩ := sur y
      exact ⟨rename some p, by rw [aeval_rename]; rfl⟩
    · have eq : Submodule.span k (Set.range (graph a)) = V := by
        apply le_antisymm
        · apply Submodule.span_le.mpr
          rintro _ ⟨i, rfl⟩
          cases i with
          | none => exact a.property
          | some i => exact Submodule.subset_span (Set.mem_range_self i)
        · apply Submodule.span_mono
          rintro _ ⟨i, rfl⟩
          exact ⟨some i, rfl⟩
      intro d
      rw [eq]
      exact ⟨rfl, rfl⟩
  · intro hk S hs
    let P := MvPolynomial (Option (Fin (n+1))) k
    apply le_antisymm
    · have onto : Function.Surjective (fun t : Finset P => Ideal.span (t : Set P)) := by
        intro I
        exact IsNoetherian.noetherian I
      calc
        _ ≤ #(Ideal P) := mk_le_of_injective Subtype.val_injective
        _ ≤ #(Finset P) := mk_le_of_surjective onto
        _ = #P := mk_finset_of_infinite P
        _ ≤ #k := MvPolynomial.cardinalMk_le_max.trans
          (sup_le (sup_le le_rfl (mk_le_aleph0.trans (aleph0_le_mk k))) (aleph0_le_mk k))
    · obtain ⟨j, hj⟩ := hx
      let v : V := ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩
      let f : k → S := fun c => ⟨ideal (c • v), hs (Set.mem_range_self _)⟩
      apply mk_le_of_injective (f := f)
      intro c d h
      have e : c • v = d • v := inj (congrArg Subtype.val h)
      exact smul_left_injective k hj (congrArg Subtype.val e)
