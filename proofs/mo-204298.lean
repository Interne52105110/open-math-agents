import OMAStatements.S_mo_204298
import Mathlib

/-!
Cancel the inverse pairs in the two composites.
The remaining permutation identities are finite checks.
-/

open OMA.S_mo_204298 in
theorem OMA.solution : type_of% @OMA.S_mo_204298.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G m i U V h k u v x y
    unfold undo word
    constructor
    · rw [k, u, h, v]
    · rw [u, k, v, h]
  · intro A a n U V h k v x y
    unfold word
    rw [k, v, h]
  · decide
  · intro h
    have a : comm Z Zi 1 = 2 := rfl
    have b : comm Z Zi 2 = 1 := rfl
    have aux (f : PermWord) (ha : f 1 = 2) (hb : f 2 = 1)
        (hh : ∀ i, it f 3 i = i) : False := by
      have e := hh 1
      change f (f (f 1)) = 1 at e
      rw [ha,hb,ha] at e
      exact (by decide : (2 : Fin 5) ≠ 1) e
    exact aux _ a b h
