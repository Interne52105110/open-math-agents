import OMAStatements.S_mo_212081
import Mathlib

/-!
Keep the common base coordinate and add or negate the module coordinates. Distributivity gives multiplicativity.
-/

open OMA.S_mo_212081 in
open TrivSqZeroExt in
theorem OMA.solution : type_of% @OMA.S_mo_212081.main := by
  intro R M _ _ _ _ _
  let a : fiberProd R M →+* TrivSqZeroExt R M :=
    { toFun := fun p => (p.val.1.fst, p.val.1.snd + p.val.2.snd)
      map_zero' := TrivSqZeroExt.ext rfl (zero_add (0 : M))
      map_one' := TrivSqZeroExt.ext rfl (zero_add (0 : M))
      map_add' := by
        intro p q
        refine TrivSqZeroExt.ext rfl ?_
        change (p.val.1.snd + q.val.1.snd) + (p.val.2.snd + q.val.2.snd) =
          (p.val.1.snd + p.val.2.snd) + (q.val.1.snd + q.val.2.snd)
        abel
      map_mul' := by
        intro p q
        have hp : p.val.1.fst = p.val.2.fst := p.property
        have hq : q.val.1.fst = q.val.2.fst := q.property
        refine TrivSqZeroExt.ext rfl ?_
        change (p.val.1 * q.val.1).snd + (p.val.2 * q.val.2).snd =
          p.val.1.fst • (q.val.1.snd + q.val.2.snd) +
            MulOpposite.op q.val.1.fst • (p.val.1.snd + p.val.2.snd)
        simp only [snd_mul, hp, hq, smul_add]
        abel }
  let n : TrivSqZeroExt R M →+* TrivSqZeroExt R M :=
    { toFun := fun x => (x.fst, -x.snd)
      map_zero' := TrivSqZeroExt.ext rfl neg_zero
      map_one' := TrivSqZeroExt.ext rfl neg_zero
      map_add' := by
        intro x y
        refine TrivSqZeroExt.ext rfl ?_
        change -(x.snd + y.snd) = -x.snd + -y.snd
        abel
      map_mul' := by
        intro x y
        refine TrivSqZeroExt.ext rfl ?_
        change -(x.fst • y.snd + MulOpposite.op y.fst • x.snd) =
          x.fst • (-y.snd) + MulOpposite.op y.fst • (-x.snd)
        rw [smul_neg, smul_neg]
        abel }
  refine ⟨a, n, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro x
    exact TrivSqZeroExt.ext rfl (add_zero x.snd)
  · intro x _
    exact TrivSqZeroExt.ext rfl (add_neg_cancel x.snd)
  · intro x y h
    exact TrivSqZeroExt.ext h (add_comm x.snd y.snd)
