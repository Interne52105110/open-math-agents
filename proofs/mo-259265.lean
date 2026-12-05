import OMAStatements.S_mo_259265
import Mathlib

/-!
The differences of the local lifts lie in the kernel since both restrict the same global section of Q.
The cocycle identity is an abelian group identity. The class vanishes iff the local lifts can be
corrected by kernel elements so as to agree on overlaps; then they glue to a global lift, whose image
equals q by uniqueness of gluing in Q. Conversely a global lift gives the correcting kernel elements.
-/

theorem OMA.solution : type_of% @OMA.S_mo_259265.main := by
  intro X _ F Q p hp ι U cover q s lift K B d
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    show d i j ∈ (p (U i ⊓ U j)).ker
    rw [AddMonoidHom.mem_ker]
    show p _ (F.res inf_le_right (s j) - F.res inf_le_left (s i)) = 0
    rw [map_sub, ← hp, ← hp, lift, lift, Q.comp_res, Q.comp_res]
    exact sub_self _
  · intro i j k
    abel
  · rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨a, ha⟩
      have ha' : ∀ i j, F.res inf_le_right (a j).val - F.res inf_le_left (a i).val =
          F.res inf_le_right (s j) - F.res inf_le_left (s i) :=
        fun i j => congrFun (congrFun ha i) j
      let s' : ∀ i, F.A (U i) := fun i => s i - (a i).val
      have hagree : ∀ i j, F.res (inf_le_left : U i ⊓ U j ≤ U i) (s' i) =
          F.res (inf_le_right : U i ⊓ U j ≤ U j) (s' j) := by
        intro i j
        show F.res _ (s i - (a i).val) = F.res _ (s j - (a j).val)
        rw [map_sub, map_sub]
        have h := ha' i j
        rw [sub_eq_sub_iff_add_eq_add] at h ⊢
        rw [add_comm]
        exact h
      obtain ⟨t, ht, -⟩ := F.glue ⊤ U (fun _ => le_top) cover s' hagree
      obtain ⟨t', -, huniq⟩ := Q.glue ⊤ U (fun _ => le_top) cover (fun _ => Q.res le_top q)
        (fun i j => by rw [Q.comp_res, Q.comp_res])
      have e1 : p ⊤ t = t' := huniq _ (fun i => by
        rw [hp, ht i]
        show p (U i) (s i - (a i).val) = _
        rw [map_sub, lift, AddMonoidHom.mem_ker.mp (a i).property, sub_zero])
      have e2 : q = t' := huniq q (fun _ => rfl)
      exact ⟨t, e1.trans e2.symm⟩
    · rintro ⟨t, ht⟩
      refine ⟨fun i => ⟨s i - F.res le_top t, ?_⟩, ?_⟩
      · show s i - F.res le_top t ∈ (p (U i)).ker
        rw [AddMonoidHom.mem_ker, map_sub, lift, ← hp, ht, sub_self]
      · funext i j
        show F.res inf_le_right (s j - F.res le_top t) - F.res inf_le_left (s i - F.res le_top t) =
          F.res inf_le_right (s j) - F.res inf_le_left (s i)
        rw [map_sub, map_sub, F.comp_res, F.comp_res]
        abel
