import OMAStatements.S_mo_215162
import Mathlib

/-!
Fullness propagates support bounds and finite Ext. Induct along the sequence
to get finite Ext from the curve, then choose a scalar which is not an
eigenvalue. Exactness forces the corresponding fiber Ext to vanish.
-/

open OMA.S_mo_215162 in
theorem OMA.solution : type_of% @OMA.S_mo_215162.main := by
  intro X T _ D n s
  have total (hc : ∀ i, IsCompact (D.supp (s i))) (full : Full D s) :
      IsCompact (Set.univ : Set X) := by
    let U := ⋃ i, D.supp (s i)
    have sub : ∀ E, D.supp E ⊆ U :=
      full (fun E => D.supp E ⊆ U)
        (fun i => Set.subset_iUnion (fun j => D.supp (s j)) i)
        (fun E i h => (D.shiftSupp E i).trans h)
        (fun E F r h => (D.retractSupp E F r).trans h)
        (fun A B C t h k => (D.triangleSupp A B C t).trans (Set.union_subset h k))
    have hu : U = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨E, h⟩ := D.point x
      exact sub E h
    rw [← hu]
    exact isCompact_iUnion hc
  refine ⟨total, ?_⟩
  intro H diag orth full
  have compact (i : Fin n) : IsCompact (D.supp (s i)) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have fin : ∀ A, FiniteDimensional ℂ (H.H A (s i)) := by
        apply full (fun A => FiniteDimensional ℂ (H.H A (s i)))
        · intro j
          rcases lt_trichotomy j i with h | rfl | h
          · exact H.proper _ _ (ih j h)
          · exact FiniteDimensional.of_injective (diag j).some.toLinearMap (diag j).some.injective
          · let _ := orth i j h
            infer_instance
        · intro A k h
          let e := (H.shift A (s i) k).some
          exact FiniteDimensional.of_injective e.toLinearMap e.injective
        · intro A B r h
          obtain ⟨f, hf⟩ := H.retract A B (s i) r
          exact FiniteDimensional.of_injective f hf
        · intro A B C t h k
          obtain ⟨f, g, hg⟩ := H.triangle A B C (s i) t
          have hk : LinearMap.ker g = LinearMap.range f := by
            ext x
            exact hg x
          have : Module.Finite ℂ (LinearMap.ker g) := by
            rw [hk]
            infer_instance
          obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.ker g)
          let p := (LinearMap.ker g).projectionOnto K hK
          apply FiniteDimensional.of_injective (p.prod g)
          apply (injective_iff_map_eq_zero _).mpr
          intro x hx
          have hg0 : g x = 0 := congrArg Prod.snd hx
          have hp0 : p x = 0 := congrArg Prod.fst hx
          let y : LinearMap.ker g := ⟨x, hg0⟩
          have hy : p y = y := Submodule.projectionOnto_apply_left hK y
          exact congrArg Subtype.val (hy.symm.trans hp0)
      by_contra hn
      obtain ⟨C, Z, p, sub, pt, seq⟩ := H.curve _ hn
      obtain ⟨u, hu⟩ := seq (s i)
      have := fin C
      obtain ⟨a, ha⟩ := u.finite_hasEigenvalue.exists_notMem
      have hin : Function.Injective (u - a • 1 : Module.End ℂ (H.H C (s i))) := by
        apply LinearMap.ker_eq_bot.mp
        change ¬ u.HasEigenvalue a at ha
        rw [Module.End.hasEigenvalue_iff] at ha
        apply eq_bot_iff.mpr
        intro x hx
        rw [← (show u.eigenspace a = ⊥ from not_ne_iff.mp ha)]
        apply Module.End.mem_eigenspace_iff.mpr
        change u x - a • x = 0 at hx
        exact sub_eq_zero.mp hx
      have sur := (LinearMap.injective_iff_surjective).mp hin
      obtain ⟨g, h, fg, gh, hf⟩ := hu a
      obtain ⟨hp, hz, hzfin⟩ := pt a
      have := H.overlap _ _ _ hzfin hz (sub hp)
      obtain ⟨w, hw⟩ := exists_ne (0 : H.H (Z a) (s i))
      have hw0 : h w = 0 := hin (((hf _).mpr ⟨w, rfl⟩).trans (map_zero _).symm)
      obtain ⟨v, rfl⟩ := (gh w).mp hw0
      exact hw ((fg v).mpr (sur v))
  exact ⟨compact, total compact full⟩
