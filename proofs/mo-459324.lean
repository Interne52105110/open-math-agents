import OMAStatements.S_mo_459324
import Mathlib

/-!
(1) Proofs are triples (m, w, c) accepted by the verifier; the honest proof is (m, commit m).
(2) Serial composition: pairs of proofs agreeing on the middle point (pullback of spans).
(3) Independent composition: products of proofs.
Each fiber equivalence is given by repacking the data; binding follows componentwise.
-/

theorem OMA.solution : type_of% @OMA.S_mo_459324.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M C W commit verify hcommit
    refine ⟨{ P := {x : M × W × C // verify x.1 x.2.1 x.2.2 = true}
              msg := fun x => x.1.1
              dst := fun x => x.1.2.2
              honest := fun m => ⟨(m, commit m), hcommit m⟩
              correct := fun _ => rfl }, fun _ => rfl, ?_⟩
    intro m c
    unfold OMA.S_mo_459324.Fiber
    exact ⟨{ toFun := fun f => ⟨f.1.1.2.1, by
                obtain ⟨⟨⟨_, _, _⟩, hv⟩, hm, hc⟩ := f
                subst hm
                subst hc
                exact hv⟩,
             invFun := fun w => ⟨⟨(m, w.1, c), w.2⟩, rfl, rfl⟩,
             left_inv := by rintro ⟨⟨⟨_, _, _⟩, _⟩, rfl, rfl⟩; rfl,
             right_inv := by rintro ⟨_, _⟩; rfl }⟩
  · intro A B C S T
    refine ⟨{ P := {x : S.P × T.P // S.dst x.1 = T.msg x.2}
              msg := fun x => S.msg x.1.1
              dst := fun x => T.dst x.1.2
              honest := fun a => ⟨(S.honest a, T.honest (S.dst (S.honest a))), (T.correct _).symm⟩
              correct := fun a => S.correct a }, fun _ => rfl, ?_, ?_⟩
    · intro a c
      unfold OMA.S_mo_459324.Fiber
      exact ⟨{ toFun := fun f => ⟨S.dst f.1.1.1, ⟨f.1.1.1, f.2.1, rfl⟩, ⟨f.1.1.2, f.1.2.symm, f.2.2⟩⟩,
               invFun := fun g => ⟨⟨(g.2.1.1, g.2.2.1), g.2.1.2.2.trans g.2.2.2.1.symm⟩,
                 g.2.1.2.1, g.2.2.2.2⟩,
               left_inv := by rintro ⟨⟨⟨_, _⟩, _⟩, _, _⟩; rfl,
               right_inv := by rintro ⟨_, ⟨_, _, rfl⟩, ⟨_, _, _⟩⟩; rfl }⟩
    · intro hS hT
      unfold OMA.S_mo_459324.Binding at *
      intro p q h
      exact hS p.1.1 q.1.1 (p.2.trans ((hT p.1.2 q.1.2 h).trans q.2.symm))
  · intro A B C D S T
    refine ⟨{ P := S.P × T.P
              msg := fun x => (S.msg x.1, T.msg x.2)
              dst := fun x => (S.dst x.1, T.dst x.2)
              honest := fun x => (S.honest x.1, T.honest x.2)
              correct := fun x => Prod.ext (S.correct x.1) (T.correct x.2) }, fun _ => rfl, ?_, ?_⟩
    · intro x y
      unfold OMA.S_mo_459324.Fiber
      exact ⟨{ toFun := fun f => (⟨f.1.1, congrArg Prod.fst f.2.1, congrArg Prod.fst f.2.2⟩,
                 ⟨f.1.2, congrArg Prod.snd f.2.1, congrArg Prod.snd f.2.2⟩),
               invFun := fun g => ⟨(g.1.1, g.2.1), Prod.ext g.1.2.1 g.2.2.1, Prod.ext g.1.2.2 g.2.2.2⟩,
               left_inv := by rintro ⟨⟨_, _⟩, _, _⟩; rfl,
               right_inv := by rintro ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩; rfl }⟩
    · intro hS hT
      unfold OMA.S_mo_459324.Binding at *
      intro p q h
      exact Prod.ext (hS p.1 q.1 (congrArg Prod.fst h)) (hT p.2 q.2 (congrArg Prod.snd h))
