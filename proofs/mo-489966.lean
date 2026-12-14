import OMAStatements.S_mo_489966
import Mathlib

/-!
Choose representatives of the compatible components to obtain surjectivity.
Fullness lifts an isomorphism at each stage to a compatible one at the next.
-/

open CategoryTheory in
open OMA.S_mo_489966 in
theorem OMA.solution : type_of% @OMA.S_mo_489966.main := by
  intro G _ F
  classical
  have sur : Function.Surjective (OMA.S_mo_489966.compare G F) := by
    intro c
    let x := fun n => (c.val n).out
    have hx (n) : Quotient.mk (isoSetoid (G n)) (x n) = c.val n :=
      Quotient.out_eq _
    have ht (n) : Nonempty ((F n).obj (x (n+1)) ≅ x n) := by
      have e : Quotient.mk (isoSetoid (G n)) ((F n).obj (x (n+1))) = Quotient.mk _ (x n) := by
        change pi0Map (F n) (Quotient.mk _ (x (n+1))) = Quotient.mk _ (x n)
        rw [hx, hx, c.property n]
      exact Quotient.exact e
    exact ⟨Quotient.mk _ ⟨x, fun n => Classical.choice (ht n)⟩, Subtype.ext (funext hx)⟩
  refine ⟨sur, fun full => ⟨?_, sur⟩⟩
  intro a b
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      intro e
      have h0 : Nonempty (x.obj 0 ≅ y.obj 0) :=
        by
          have he : Quotient.mk (isoSetoid (G 0)) (x.obj 0) = Quotient.mk _ (y.obj 0) :=
            congrArg (fun c : LimPi0 G F => c.val 0) e
          exact Quotient.exact he
      let step := fun (n : ℕ) (u : x.obj n ≅ y.obj n) =>
        asIso ((F n).preimage ((x.trans n).hom ≫ u.hom ≫ (y.trans n).inv))
      let f : ∀ n, x.obj n ≅ y.obj n :=
        Nat.rec (motive := fun n => x.obj n ≅ y.obj n) (Classical.choice h0) step
      apply Quotient.sound
      refine ⟨⟨f, fun n => ?_⟩⟩
      change (F n).map (step n (f n)).hom ≫ _ = _
      simp [step]
