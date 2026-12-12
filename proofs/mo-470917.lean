import OMAStatements.S_mo_470917
import Mathlib

/-!
Multiply labels along the unique path to a root. Adjacent paths differ
by a single edge. For the quotient, normalize the group coordinate to
the identity and transport the fiber coordinate by the inverse action.
-/

open SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_mo_470917.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro V T ht G _ g hg
    obtain ⟨r⟩ := (isTree_iff_existsUnique_path.mp ht).1
    have paths (v : V) : ∃ p : T.Walk v r, p.IsPath ∧ ∀ q : T.Walk v r, q.IsPath → q = p :=
      ht.existsUnique_path v r
    choose p hp uniq using paths
    let w (v : V) := ((p v).darts.map (fun d => g d.fst d.snd)).prod
    refine ⟨w, ?_⟩
    intro u v h
    by_cases hu : u ∈ (p v).support
    · have a : (p v).takeUntil u hu = h.symm.toWalk :=
        (ht.existsUnique_path v u).unique ((hp v).takeUntil hu) h.symm.isPath_toWalk
      have b : (p v).dropUntil u hu = p u := uniq u _ ((hp v).dropUntil hu)
      have e : p v = Walk.cons h.symm (p u) := by
        rw [← (p v).take_spec hu, a, b]
        rfl
      have hw : w v = g v u * w u := by
        unfold w
        rw [e, Walk.darts_cons, List.map_cons, List.prod_cons]
      rw [hw, hg u v h, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    · have e : p u = Walk.cons h (p v) :=
        (uniq u _ ((Walk.cons_isPath_iff _ _).2 ⟨hp v, hu⟩)).symm
      have hw : w u = g u v * w v := by
        unfold w
        rw [e, Walk.darts_cons, List.map_cons, List.prod_cons]
      rw [hw, mul_inv_cancel_right]
  · intro G _ _ _ I g
    exact ⟨fun i => (PathConnectedSpace.joined (1 : G) (g i)).somePath⟩
  · intro B G P F _ _ _ π hi φ hb he s
    let f : Quotient s → B × F := Quotient.lift
      (fun a : P × F => (π a.1, (φ a.1).2⁻¹ • a.2)) (by
        rintro a b ⟨g, h, k⟩
        rw [← h, ← k, hi, he]
        simp [mul_smul])
    let j : B × F → Quotient s := fun a => Quotient.mk s (φ.symm (a.1, 1), a.2)
    have l : Function.LeftInverse j f := by
      intro q
      induction q using Quotient.inductionOn with
      | _ a =>
        apply Quotient.sound
        refine ⟨(φ a.1).2, ?_, ?_⟩
        · change (φ a.1).2 • φ.symm (π a.1, 1) = a.1
          apply φ.injective
          rw [he, φ.apply_symm_apply, ← hb]
          simp
        · exact smul_inv_smul _ _
    have r : Function.RightInverse j f := by
      rintro ⟨b,x⟩
      change (π (φ.symm (b,1)), (φ (φ.symm (b,1))).2⁻¹ • x) = (b,x)
      rw [← hb, φ.apply_symm_apply]
      simp
    exact ⟨⟨f, j, l, r⟩, fun _ _ => rfl⟩
