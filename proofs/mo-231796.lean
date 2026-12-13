import OMAStatements.S_mo_231796
import Mathlib

/-!
Recover the common index at the empty stage and its bit at the singleton stage. Outside any finite stage two distinct bits become indistinguishable.
-/

open OMA.S_mo_231796 in
theorem OMA.solution : type_of% @OMA.S_mo_231796.main := by
  let put (p : ℕ × Bool) (J : Finset ℕ) : C J :=
    ⟨(p.1, if p.1 ∈ J then p.2 else false), fun h => by simp [h]⟩
  let build (p : ℕ × Bool) : LimC := ⟨put p, by
    intro J K h
    apply Subtype.ext
    by_cases hj : p.1 ∈ J
    · simp [transition, put, hj, h hj]
    · simp [transition, put, hj]⟩
  let n (x : LimC) := (x.val ∅).val.1
  let get (x : LimC) := (n x, (x.val {n x}).val.2)
  have hn (x : LimC) (J : Finset ℕ) : (x.val J).val.1 = n x :=
    congrArg (fun y : C ∅ => y.val.1) (x.property (Finset.empty_subset J))
  have hl (x : LimC) : build (get x) = x := by
    apply Subtype.ext
    funext J
    apply Subtype.ext
    apply Prod.ext
    · exact (hn x J).symm
    · change (if n x ∈ J then (x.val {n x}).val.2 else false) = (x.val J).val.2
      split
      next h =>
        have e := congrArg (fun y : C {n x} => y.val.2)
          (x.property (Finset.singleton_subset_iff.mpr h))
        simpa [transition, hn] using e.symm
      next h => exact ((x.val J).property (by rwa [hn])).symm
  have hr (p) : get (build p) = p := by simp [get, n, build, put]
  refine ⟨⟨get, build, hl, hr⟩, fun J x => hn x J, ?_⟩
  rintro ⟨J, f, _, hf⟩
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset J
  have eq : limProj J (build (k, true)) = limProj J (build (k, false)) := by
    apply Subtype.ext
    simp [limProj, build, put, hk]
  have h : (k, true) = (k, false) :=
    (hr _).symm.trans ((hf _).symm.trans ((congrArg f eq).trans ((hf _).trans (hr _))))
  simp at h
