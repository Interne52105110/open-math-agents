import OMAStatements.S_mo_424416
import Mathlib

/-!
Expand both coordinates by bilinearity. Each coordinate of the Jacobi
sum is a signed sum of four Jacobi identities in the original ring.
-/

open OMA.S_mo_424416 in
theorem OMA.solution : type_of% @OMA.S_mo_424416.main := by
  intro L _ _ K P kk kp pp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    apply Prod.ext <;> simp only [cBracket, Prod.fst_add, Prod.snd_add, add_lie] <;> abel
  · intro a b c
    apply Prod.ext <;> simp only [cBracket, Prod.fst_add, Prod.snd_add, lie_add] <;> abel
  · intro r a b
    apply Prod.ext <;> simp [cBracket, smul_lie, smul_sub, smul_add]
  · intro r a b
    apply Prod.ext <;> simp [cBracket, lie_smul, smul_sub, smul_add]
  · rintro ⟨x,y⟩
    change (⁅x,x⁆ - ⁅y,y⁆, ⁅x,y⁆ + ⁅y,x⁆) = ((0 : L), (0 : L))
    rw [lie_self, lie_self, ← lie_skew y x, add_neg_cancel, sub_self]
  · rintro ⟨x,u⟩ ⟨y,v⟩ ⟨z,w⟩
    let j (a b c : L) := ⁅a,⁅b,c⁆⁆ + ⁅b,⁅c,a⁆⁆ + ⁅c,⁅a,b⁆⁆
    have hj (a b c : L) : j a b c = 0 := lie_jacobi a b c
    apply Prod.ext
    · trans j x y z - j x v w - j u y w - j u v z
      · simp only [cBracket, Prod.fst_add, lie_sub, lie_add, j]
        abel
      · simp [hj]
    · trans j x y w + j x v z + j u y z - j u v w
      · simp only [cBracket, Prod.snd_add, lie_sub, lie_add, j]
        abel
      · simp [hj]
  · intro a b ax ay bx by'
    refine ⟨K.sub_mem (kk _ ax _ bx) (pp _ ay _ by'), P.add_mem (kp _ ax _ by') ?_⟩
    rw [← lie_skew]
    exact P.neg_mem (kp _ bx _ ay)
