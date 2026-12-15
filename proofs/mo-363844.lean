import OMAStatements.S_mo_363844
import Mathlib

/-!
Track the index under rotation. Lift the pairing to both quotients
using the unit to keep the opposite component fixed.
-/

open OMA.S_mo_363844 in
theorem OMA.solution : type_of% @OMA.S_mo_363844.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B n
    refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro i x
      apply Prod.ext <;> funext j <;> dsimp only [cycPhi, face] <;> split_ifs <;> rfl
    · intro i x
      apply Prod.ext <;> funext j <;> dsimp only [cycPhi, degen] <;> split_ifs <;> rfl
    · intro x
      apply Prod.ext <;> funext j <;> dsimp only [cycPhi, cyclicOp] <;> split_ifs <;> rfl
    · intro x
      have rot (k : ℕ) (hk : k ≤ n+1) (j : Fin (n+1)) :
          cyclicPow A k x j =
          x ⟨if k ≤ j.val then j.val-k else j.val+n+1-k, by split <;> omega⟩ := by
        induction k generalizing j with
        | zero => simp [cyclicPow]
        | succ k ih =>
          rw [cyclicPow]
          unfold cyclicOp
          split <;> rw [ih (by omega)] <;> congr 1 <;> apply Fin.ext <;>
            dsimp only <;> split_ifs <;> omega
      funext j
      rw [rot _ le_rfl]
      congr 1
      apply Fin.ext
      dsimp only
      split <;> omega
  · intro A B
    let f : HH0 (tensorAlg A B) → HH0 A × HH0 B :=
      Quot.lift (fun x => (Quot.mk (HH0Rel A) x.1, Quot.mk (HH0Rel B) x.2)) (by
        rintro _ _ ⟨u,v,rfl,rfl⟩
        exact Prod.ext (Quot.sound ⟨u.1,v.1,rfl,rfl⟩) (Quot.sound ⟨u.2,v.2,rfl,rfl⟩))
    let g : A.Carrier → HH0 B → HH0 (tensorAlg A B) := fun a =>
      Quot.lift (fun b => Quot.mk (HH0Rel (tensorAlg A B)) (a,b)) (by
        rintro _ _ ⟨u,v,rfl,rfl⟩
        exact Quot.sound ⟨(a,u),(A.one,v),Prod.ext (A.mul_one a).symm rfl,
          Prod.ext (A.one_mul a).symm rfl⟩)
    let h : HH0 A → HH0 B → HH0 (tensorAlg A B) := Quot.lift g (by
      rintro _ _ ⟨u,v,rfl,rfl⟩
      funext b
      refine Quot.inductionOn b ?_
      intro y
      exact Quot.sound ⟨(u,y),(v,B.one),Prod.ext rfl (B.mul_one y).symm,
        Prod.ext rfl (B.one_mul y).symm⟩)
    refine ⟨f, ⟨fun p => h p.1 p.2, ?_, ?_⟩, fun _ _ => rfl⟩
    · intro x
      exact Quot.inductionOn x (fun _ => rfl)
    · rintro ⟨x,y⟩
      refine Quot.inductionOn x ?_
      intro a
      exact Quot.inductionOn y (fun _ => rfl)
  · refine ⟨⟨Bool → Bool, id, Function.comp, fun _ _ _ => rfl, fun _ => rfl,
        fun _ => rfl⟩, (fun _ => true), (fun _ => false), ?_⟩
    intro e
    exact Bool.noConfusion (congrFun e false)
