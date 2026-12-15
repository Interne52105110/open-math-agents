import OMAStatements.S_mo_21923
import Mathlib

/-!
Test equality by subtracting in each group. Exactness then detects both kernels.
Subtracting the section gives the form component of a lift.
-/

open OMA.S_mo_21923 in
theorem OMA.solution : type_of% @OMA.S_mo_21923.main := by
  have diff (G : AbGroup) (x y : G.Carrier) :
      G.add x (G.neg y) = G.zero ↔ x = y := by
    constructor
    · intro h
      have e := congrArg (fun z => G.add z y) h
      rwa [G.add_assoc, G.add_comm (G.neg y), G.add_neg_cancel, G.add_zero, G.zero_add] at e
    · rintro rfl
      exact G.add_neg_cancel _
  have inj (E : DiffKExactSeq) (h : ∀ w, E.a.toFun w = E.K_hat.zero)
      (u v) (e : E.I.toFun u = E.I.toFun v) : u = v := by
    apply (diff _ _ _).mp
    obtain ⟨w, hw⟩ := (E.exact_at_Khat (E.K_hat.add u (E.K_hat.neg v))).mp
      (by rw [E.I.map_add, E.I.map_neg, e, E.K_top.add_neg_cancel])
    exact hw.symm.trans (h w)
  have ker (E : DiffKExactSeq) (u v) :
      E.a.toFun u = E.a.toFun v ↔ ∃ x, E.ch.toFun x = E.Form.add u (E.Form.neg v) := by
    rw [← E.exact_at_Form, E.a.map_add, E.a.map_neg, diff]
  have dec (E : DiffKExactSeq) (s : AbHom E.K_top E.K_hat)
      (hs : ∀ y, E.I.toFun (s.toFun y) = y) (u) :
      ∃ y w, E.K_hat.add (s.toFun y) (E.a.toFun w) = u := by
    obtain ⟨w, hw⟩ := (E.exact_at_Khat
      (E.K_hat.add u (E.K_hat.neg (s.toFun (E.I.toFun u))))).mp
      (by rw [E.I.map_add, E.I.map_neg, hs, E.K_top.add_neg_cancel])
    exact ⟨E.I.toFun u, w, by rw [hw, E.K_hat.add_comm, E.K_hat.add_assoc,
      E.K_hat.add_comm (E.K_hat.neg _), E.K_hat.add_neg_cancel, E.K_hat.add_zero]⟩
  have uniq (E : DiffKExactSeq) (s : AbHom E.K_top E.K_hat)
      (hs : ∀ y, E.I.toFun (s.toFun y) = y) (y z u v) :
      E.K_hat.add (s.toFun y) (E.a.toFun u) = E.K_hat.add (s.toFun z) (E.a.toFun v) ↔
      y = z ∧ E.a.toFun u = E.a.toFun v := by
    have hz (w) := (E.exact_at_Khat (E.a.toFun w)).mpr ⟨w, rfl⟩
    constructor
    · intro e
      have he := congrArg E.I.toFun e
      rw [E.I.map_add, E.I.map_add, hs, hs, hz, hz, E.K_top.add_zero, E.K_top.add_zero] at he
      subst z
      refine ⟨rfl, ?_⟩
      have h := congrArg (fun x => E.K_hat.add (E.K_hat.neg (s.toFun y)) x) e
      rwa [← E.K_hat.add_assoc, ← E.K_hat.add_assoc, E.K_hat.add_comm (E.K_hat.neg _),
        E.K_hat.add_neg_cancel, E.K_hat.zero_add, E.K_hat.zero_add] at h
    · rintro ⟨rfl, h⟩
      rw [h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E h
    exact ⟨inj E (fun w => by rw [h w, E.a.map_zero]), E.I_surj⟩
  · intro E h
    exact ⟨fun u => (E.exact_at_Khat u).mp (h _), ker E⟩
  · intro E h s hs
    have ha (u v) (e : E.a.toFun u = E.a.toFun v) : u = v := by
      obtain ⟨x, hx⟩ := (ker E u v).mp e
      rw [h x, E.ch.map_zero] at hx
      exact (diff _ _ _).mp hx.symm
    refine ⟨ha, ?_, dec E s hs⟩
    intro y z u v e
    obtain ⟨a,b⟩ := (uniq E s hs y z u v).mp e
    exact ⟨a, ha u v b⟩
  · intro E
    constructor
    · intro h
      have ha (w) := (E.exact_at_Form w).mpr (h w)
      exact ⟨ha, inj E ha, E.I_surj⟩
    · intro s hs
      exact ⟨dec E s hs, fun y z u v => (uniq E s hs y z u v).trans
        (and_congr_right fun _ => ker E u v)⟩
