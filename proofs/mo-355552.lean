import OMAStatements.S_mo_355552
import Mathlib

/-!
Pointwise XOR cancels equal factors. Two constant true characters followed
by identities give a nontrivial list with trivial product.
-/

open OMA.S_mo_355552 in
theorem OMA.solution : type_of% @OMA.S_mo_355552.main := by
  have cancel : ∀ {m} (a : Fin m → Bool), charMul a a = charOne m := by
    intro m a
    funext i
    simp [charMul, charOne]
  have trivialProd : ∀ {m} (l : List (Fin m → Bool)), IsGloballyGeneric l →
      globalProd l = charOne m := by
    intro m l h
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [globalProd, h a (by simp), ih (fun b hb => h b (by simp [hb])), cancel]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro m
    refine ⟨cancel, ?_, ?_, trivialProd⟩
    · intro a b
      funext i
      exact Bool.xor_comm _ _
    · intro a b c
      funext i
      exact Bool.xor_assoc _ _ _
  · intro m n hm hn
    let a : Fin m → Bool := fun _ => true
    let l := List.replicate (n - 2) (charOne m)
    have hl : IsGloballyGeneric l := by
      intro b hb
      exact (List.mem_replicate.mp hb).2
    refine ⟨a :: a :: l, by simp [l]; omega, ?_, ?_⟩
    · unfold SatisfiesArthurMult
      rw [globalProd, globalProd, trivialProd l hl]
      funext i
      rfl
    · intro h
      have e : true = false := congrFun (h a (by simp)) ⟨0, hm⟩
      contradiction
  · intro l a _
    funext i
    exact Fin.elim0 i
  · intro m l hl hp
    match l with
    | [] => simp [IsGloballyGeneric]
    | [a] =>
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      funext i
      have e := congrFun hp i
      simpa [globalProd, charMul, charOne] using e
    | _ :: _ :: _ => simp at hl
  · intro m l
    refine ⟨cancel _, ?_⟩
    intro a h
    funext i
    have e : xor (a i) (globalProd l i) = false := congrFun h i
    cases ha : a i <;> cases hb : globalProd l i <;> simp_all
