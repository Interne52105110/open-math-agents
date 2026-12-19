import OMAStatements.S_mo_369153
import Mathlib

/-!
The two gluing equations force opposite inequalities on the degrees.
Above any proposed bound the diagonal term still separates zero and the given unit.
-/

open OMA.S_mo_369153 in
theorem OMA.solution : type_of% @OMA.S_mo_369153.main := by
  intro R _ u hu
  have eq {d e} (a : ChartIso (R := R) d e) : d = e := by
    have h := a.glue d
    have k := a.invGlue e
    rw [sub_self] at h k
    exact le_antisymm (le_of_not_gt fun h' => a.aUnit (h.trans (a.bZero _ (by omega))))
      (le_of_not_gt fun h' => a.invAUnit (k.trans (a.invBZero _ (by omega))))
  refine ⟨?_, ?_, fun _ _ h x => x.property h, ?_, ?_⟩
  · intro d e a
    obtain rfl := eq a
    have h (i) : a.a i = a.b i := by simpa using a.glue (i+d)
    refine ⟨rfl,h 0,?_⟩
    intro i hi
    rcases lt_or_gt_of_ne hi with hn | hp
    · exact ⟨a.aZero _ hn,(h i).symm.trans (a.aZero _ hn)⟩
    · exact ⟨(h i).trans (a.bZero _ hp),a.bZero _ hp⟩
  · exact ⟨fun {_ _} a _ x => ⟨x.val, fun h => x.property (fun e => h (e.trans (eq a)))⟩,
      fun _ _ _ => rfl, fun _ _ _ _ _ => Subtype.ext rfl⟩
  · exact fun _ => ⟨fun x => ⟨x,fun h => (h rfl).elim⟩,fun _ => rfl⟩
  · rintro B H small ⟨f,inj⟩
    let j (x : R) : Term R (B+1) (B+1) := ⟨x,fun h => (h rfl).elim⟩
    exact hu (congrArg Subtype.val (inj _ _ (j u) (j 0) (small _ _ (by omega) _ _)))
