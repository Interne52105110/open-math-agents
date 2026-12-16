import OMAStatements.S_mo_336670
import Mathlib

/-!
A resolution step subtracts the kernel class by the exact sequence relation.
On natural numbers with additive sequences, the identity invariant detects
the class of one even though the zero invariant vanishes.
-/

open OMA.S_mo_336670 in
theorem OMA.solution : type_of% @OMA.S_mo_336670.main := by
  have unique (E : ExactCat) (f g : QMor E E.zero E.zero) : f = g := by
    have canon (a : QMor E E.zero E.zero) : a = qMonoZero E E.zero := by
      rcases a with ⟨m, k, c, he, hm⟩
      obtain ⟨rfl, rfl⟩ := E.ses_zero_zero m c hm
      obtain ⟨rfl, _⟩ := E.ses_zero_zero k E.zero he
      rfl
    exact (canon f).trans (canon g).symm
  have vanish (M V : ExactCat) (r : QMap M V) (w : M.Obj → K0 V) (T : M.Obj)
      (hc : IsK0Compatible r w) (ht : r.obj T = V.zero) : w T = K0.zero V := by
    have eq : r.map (qEpiZero M T) = r.map (qMonoZero M T) := by
      generalize r.map (qEpiZero M T) = f
      generalize r.map (qMonoZero M T) = g
      revert f g
      rw [r.map_zero, ht]
      exact unique V
    rw [← hc T, eq]
    exact Quot.sound (K0Rel.cancel (r.map (qMonoZero M T)).ker)
  refine ⟨unique, ?_, vanish, ?_⟩
  · intro V M ι rk X res
    have mapped : K0.map ι (resolutionEuler res) = K0.of X := by
      induction res with
      | base P => rfl
      | @step K P X A hp hs res ih =>
        subst P
        have commute (x : K0 V) :
            K0.map ι (K0.sub (K0.of A) x) =
              K0.sub (K0.of (ι.obj A)) (K0.map ι x) := by
          induction x using Quot.ind with
          | _ l =>
            change Quot.mk (K0Rel M) ((ι.obj A, true) ::
              (signedNeg (E := V) l).map (fun p => (ι.obj p.1, p.2))) =
              Quot.mk (K0Rel M) ((ι.obj A, true) ::
              signedNeg (E := M) (l.map (fun p => (ι.obj p.1, p.2))))
            simp [signedNeg, Function.comp_def]
        rw [resolutionEuler, commute, ih]
        apply Quot.sound
        exact K0Rel.trans (K0Rel.app_right [(K, false)] (K0Rel.ses_rel hs))
          (K0Rel.trans (K0Rel.app_right [(K, false)] (K0Rel.swap (K, true) (X, true)))
            (K0Rel.app_left [(X, true)] (K0Rel.cancel K)))
    have natural (x : K0 V) :
        K0.evalInvariant (pullInvariant ι rk) x = K0.evalInvariant rk (K0.map ι x) := by
      induction x using Quot.ind with
      | _ l =>
        change evalSignedSum (pullInvariant ι rk) l =
          evalSignedSum rk (l.map (fun p => (ι.obj p.1, p.2)))
        induction l with
        | nil => rfl
        | cons p l ih =>
          rcases p with ⟨a, b⟩
          cases b
          · exact congrArg (fun n => -rk.val (ι.obj a) + n) ih
          · exact congrArg (fun n => rk.val (ι.obj a) + n) ih
    refine ⟨mapped, ?_⟩
    rw [natural, mapped]
    exact Int.add_zero _
  · let E : ExactCat := ⟨Nat, 0, fun a b c => b = a + c,
      fun x => (Nat.zero_add x).symm, fun _ => rfl, by intros; omega⟩
    let F : ExactFunctor E E := ⟨id, rfl, fun h => h⟩
    let z : AdditiveInvariant E := ⟨fun _ => 0, rfl, fun _ => rfl⟩
    let d : AdditiveInvariant E := ⟨Int.ofNat, rfl, by
      intro a b c h
      change b = a + c at h
      rw [h]
      rfl⟩
    let t : E.Obj := (1 : Nat)
    have nz : resolutionEuler (FiniteResolution.base (ι := F) t) ≠ K0.zero E := by
      intro h
      have bad := congrArg (K0.evalInvariant d) h
      exact (by decide : (1 : Int) ≠ 0) bad
    refine ⟨E, E, F, z, t, .base t, fun x => ⟨.base x⟩, rfl, rfl, nz, ?_⟩
    intro r w hc hw ht
    exact nz (hw.symm.trans (vanish E E r w t hc ht))
