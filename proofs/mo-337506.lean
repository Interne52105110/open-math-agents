import OMAStatements.S_mo_337506
import Mathlib

/-!
A homeomorphism of mapping spaces transports homotopies by acting on
their time slices. Apply this to uncurrying, then use naturality at the
circle slice to restrict the index equivalence.
-/

open OMA.S_mo_337506 in
theorem OMA.solution : type_of% @OMA.S_mo_337506.main := by
  intro aj X _ _ _
  let u : C(X, FredholmLoops) ≃ₜ C(X × Circle, Fredholm) := Homeomorph.curry.symm
  have forward (f g : C(X, FredholmLoops)) (h : f.Homotopic g) :
      (u f).Homotopic (u g) := by
    let e := u
    obtain ⟨H⟩ := h
    refine ⟨⟨((⟨e, e.continuous⟩ : C(_, _)).comp H.curry).uncurry, ?_, ?_⟩⟩
    · intro x
      change e (H.curry 0) x = _
      rw [H.curry_zero]
    · intro x
      change e (H.curry 1) x = _
      rw [H.curry_one]
  have backward (f g : C(X × Circle, Fredholm)) (h : f.Homotopic g) :
      (u.symm f).Homotopic (u.symm g) := by
    let e := u.symm
    obtain ⟨H⟩ := h
    refine ⟨⟨((⟨e, e.continuous⟩ : C(_, _)).comp H.curry).uncurry, ?_, ?_⟩⟩
    · intro x
      change e (H.curry 0) x = _
      rw [H.curry_zero]
    · intro x
      change e (H.curry 1) x = _
      rw [H.curry_one]
  let v : HomotopyClasses X FredholmLoops ≃ HomotopyClasses (X × Circle) Fredholm :=
    { toFun := Quot.lift (fun f => homotopyClass (u f))
        (fun f g h => Quot.sound (forward f g h))
      invFun := Quot.lift (fun f => homotopyClass (u.symm f))
        (fun f g h => Quot.sound (backward f g h))
      left_inv := by
        intro a
        refine Quot.inductionOn a ?_
        intro f
        exact congrArg homotopyClass (u.symm_apply_apply f)
      right_inv := by
        intro a
        refine Quot.inductionOn a ?_
        intro f
        exact congrArg homotopyClass (u.apply_symm_apply f) }
  let e := v.trans (aj.index (X × Circle))
  have hs (a : HomotopyClasses X FredholmLoops) :
      precompose (circleSlice X) (v a) = postcompose evaluateLoop a := by
    refine Quot.inductionOn a ?_
    intro f
    rfl
  have he (a : HomotopyClasses X FredholmLoops) :
      postcompose evaluateLoop a = homotopyClass (ContinuousMap.const X identityOperator) ↔
      PullsBack (circleSlice X) (e a) (zeroClass X) := by
    change _ ↔ PullsBack _ (aj.index _ (v a)) _
    rw [aj.index_pullback, hs, ← aj.index_identity X, (aj.index X).injective.eq_iff]
  exact ⟨e.subtypeEquiv he, fun _ _ => rfl⟩
