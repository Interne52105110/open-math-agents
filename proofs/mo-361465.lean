import OMAStatements.S_mo_361465
import Mathlib

/-!
Iterating successor gives a bijection from the naturals to each model. Induction gives preservation of the operations and uniqueness.
-/

open OMA.S_mo_361465 in
theorem OMA.solution : type_of% @OMA.S_mo_361465.main := by
  intro M N A B
  let f {X : Type} (P : FullPA X) (n : ℕ) : X := Nat.rec (motive := fun _ => X) P.zero (fun _ x => P.succ x) n
  have bij {X : Type} (P : FullPA X) : Function.Bijective (f P) := by
    constructor
    · intro m
      induction m with
      | zero =>
        intro n h
        cases n with
        | zero => rfl
        | succ n => exact (P.succ_ne_zero (f P n) h.symm).elim
      | succ m ih =>
        intro n h
        cases n with
        | zero => exact (P.succ_ne_zero (f P m) h).elim
        | succ n => exact congrArg Nat.succ (ih (P.succ_injective h))
    · apply P.induction (Set.range (f P)) ⟨0, rfl⟩
      rintro x ⟨n, rfl⟩
      exact ⟨n + 1, rfl⟩
  let e := (Equiv.ofBijective _ (bij A)).symm.trans (Equiv.ofBijective _ (bij B))
  have he (n : ℕ) : e (f A n) = f B n :=
    congrArg (Equiv.ofBijective _ (bij B)) ((Equiv.ofBijective _ (bij A)).symm_apply_apply n)
  have hz : e A.zero = B.zero := he 0
  have hs (x : M) : e (A.succ x) = B.succ (e x) := by
    obtain ⟨n, rfl⟩ := (bij A).2 x
    rw [he]
    exact he (n + 1)
  have ha (x y : M) : e (A.add x y) = B.add (e x) (e y) := by
    refine A.induction {z | e (A.add x z) = B.add (e x) (e z)} ?_ ?_ y
    · change e (A.add x A.zero) = B.add (e x) (e A.zero)
      rw [A.add_zero, hz, B.add_zero]
    · intro z ih
      change e (A.add x z) = B.add (e x) (e z) at ih
      change e (A.add x (A.succ z)) = B.add (e x) (e (A.succ z))
      rw [A.add_succ, hs, ih, hs, B.add_succ]
  constructor
  · refine ⟨⟨e, hz, hs, ha, ?_⟩⟩
    intro x
    refine A.induction {z | e (A.mul x z) = B.mul (e x) (e z)} ?_ ?_
    · change e (A.mul x A.zero) = B.mul (e x) (e A.zero)
      rw [A.mul_zero, hz, B.mul_zero]
    · intro z ih
      change e (A.mul x z) = B.mul (e x) (e z) at ih
      change e (A.mul x (A.succ z)) = B.mul (e x) (e (A.succ z))
      rw [A.mul_succ, ha, ih, hs, B.mul_succ]
  · intro u v
    refine A.induction {x | u.toEquiv x = v.toEquiv x} (u.map_zero.trans v.map_zero.symm) ?_
    intro x ih
    exact (u.map_succ x).trans ((congrArg B.succ ih).trans (v.map_succ x).symm)
