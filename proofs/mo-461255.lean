import OMAStatements.S_mo_461255
import Mathlib

/-!
The source spheres in the exact sequences have exponent two.
Double after each induction step, then map to the torsion-free target.
-/

open OMA.S_mo_461255 in
theorem OMA.solution : type_of% @OMA.S_mo_461255.main := by
  intro m n _ _ D f
  have mapN {A B : AbGroup} (g : AbHom A B) (k : ℕ) (x : A.G) :
      g.toFun (nsmul A k x) = nsmul B k (g.toFun x) := by
    induction k with
    | zero => exact g.map_zero
    | succ k ih => rw [nsmul, g.map_add, ih, nsmul]
  have double (A : AbGroup) (k : ℕ) (x : A.G) :
      nsmul A (k+k) x = A.add (nsmul A k x) (nsmul A k x) := by
    have aux (l : ℕ) : nsmul A (k+l) x = A.add (nsmul A k x) (nsmul A l x) := by
      induction l with
      | zero => exact (A.add_zero _).symm
      | succ l ih => rw [Nat.add_succ, nsmul, ih, A.add_assoc, nsmul]
    exact aux k
  have killed (j : ℕ) (x : (D.KSpQ j).G) :
      nsmul (D.KSpQ j) (2^j) x = (D.KSpQ j).zero := by
    induction j with
    | zero => exact D.base_zero _
    | succ j ih =>
      let d := 4*m + 4*(j+1) - 1
      have small : ∀ y : (piKO (d+6)).G,
          (piKO (d+6)).add y y = (piKO (d+6)).zero := by
        have h : (d+6)%8 = 1 ∨ (d+6)%8 = 5 := by dsimp [d]; omega
        unfold piKO
        rcases h with h | h <;> rw [h]
        · intro y
          change Bool at y
          cases y <;> rfl
        · intro y
          rfl
      obtain ⟨y,hy⟩ := (D.cofib_exact j).2 (nsmul _ (2^j) x)
        ((mapN (D.iMap j) _ x).trans (ih _))
      let e := D.sphere_bott d
      have ey : (D.KSpSphere d).add y y = (D.KSpSphere d).zero := by
        apply (show Function.LeftInverse e.invHom.toFun e.toHom.toFun from e.left_inv).injective
        rw [e.toHom.map_add, small, e.toHom.map_zero]
      rw [pow_succ, Nat.mul_two, double, ← hy, ← (D.qMap j).map_add, ey, (D.qMap j).map_zero]
  have iso : Nonempty (AbIso (D.KSpSphere (4*n+2)) abInt) := by
    have e := D.sphere_bott (4*n+2)
    have h : (4*n+2+6)%8 = 0 ∨ (4*n+2+6)%8 = 4 := by omega
    unfold piKO at e
    rcases h with h | h <;> rw [h] at e <;> exact ⟨e⟩
  refine ⟨killed _, iso, ?_⟩
  intro x
  obtain ⟨e⟩ := iso
  have intN (k : ℕ) (z : ℤ) : nsmul abInt k z = (k : ℤ) * z := by
    induction k with
    | zero => exact (zero_mul z).symm
    | succ k ih =>
      exact (congrArg (fun t : ℤ => t + z) ih).trans (by rw [Nat.cast_succ, add_mul, one_mul])
  have h := congrArg e.toHom.toFun (congrArg f.toFun (killed _ x))
  rw [mapN, f.map_zero, mapN, e.toHom.map_zero] at h
  let z : ℤ := e.toHom.toFun (f.toFun x)
  have hz : ((↑(2 ^ (n-m) : ℕ) : ℤ) * z) = 0 := (intN _ z).symm.trans h
  apply (show Function.LeftInverse e.invHom.toFun e.toHom.toFun from e.left_inv).injective
  rw [e.toHom.map_zero]
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)
