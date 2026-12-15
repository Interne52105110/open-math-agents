import OMAStatements.S_mo_352598
import Mathlib

/-!
Iterate the affine translation explicitly. Adding pairs of rows in the singularity
equations exposes factors of the shifted level. At level minus two use two kernel vectors.
-/

open OMA.S_mo_352598 in
theorem OMA.solution : type_of% @OMA.S_mo_352598.main := by
  have nc (l : Wt) : IsNonCritical l ↔ l.1 ≠ -2 := by
    constructor
    · intro h e
      apply h 1 one_ne_zero
      simp [bilin2, wtAdd, wtSmul, delta, rho, e]
    · intro h m hm
      have hk : l.1 + 2 ≠ 0 := by omega
      simp [bilin2, wtAdd, wtSmul, delta, rho, hk, hm]
  have tr (m : ℕ) (k l d : ℤ) :
      dotIterTrans m (k,l,d) =
      (k, l + 2 * (m : ℤ) * (k + 2), d - (m : ℤ) * m * (k + 2) - m * (l + 1)) := by
    have it (n : ℕ) (x y z : ℤ) : iterTrans n (x,y,z) =
        (x, y + 2 * (n : ℤ) * x, z - (n : ℤ) * n * x - n * y) := by
      induction n with
      | zero => simp [iterTrans]
      | succ n ih =>
        rw [iterTrans, ih]
        simp only [refl1, refl0, Prod.mk.injEq, Nat.cast_succ]
        exact ⟨trivial, by ring, by ring⟩
    unfold dotIterTrans
    dsimp only [wtAdd, rho]
    rw [it]
    simp only [wtSub, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  refine ⟨⟨by decide, nc, ?_, tr, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x y
    refine ⟨Prod.ext rfl (Prod.ext (neg_neg _) rfl), Prod.ext rfl (Prod.ext ?_ ?_), ?_, ?_⟩
    all_goals (dsimp [refl0, refl1, bilin2]; ring)
  · rintro ⟨k,l,d⟩ h m hm r e
    have hk : k ≠ -2 := (nc _).mp h
    rw [tr] at e
    have he := congrArg (fun x : Wt => x.2.1) e
    change l + 2 * (m : ℤ) * (k + 2) = l - r * 0 at he
    exact mul_ne_zero (show 2 * (m : ℤ) ≠ 0 by omega)
      (show k + 2 ≠ 0 by omega) (by linarith)
  · intro m
    rw [tr]
    simp [wtSub, wtSmul, delta]
  · rintro k l hk ⟨a,b⟩ h
    simp only [singOp1, Prod.mk.injEq] at h
    have hb := (mul_eq_zero.mp (show (k+2)*b = 0 by linarith)).resolve_left (by omega)
    subst b
    have ha : a = 0 := by linarith
    subst a
    rfl
  · rintro k l hk ⟨a,b,c,d,e,f⟩ h
    simp only [singOp2, Prod.mk.injEq] at h
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
    have hf := (mul_eq_zero.mp (show (2*k+4)*f = 0 by linarith)).resolve_left (by omega)
    subst f
    have he : e = 0 := by linarith
    subst e
    have hc : c = 4*b := by linarith
    have hd : d = 4*b := by linarith
    subst c
    subst d
    have hb := (mul_eq_zero.mp (show (4*k+8)*b = 0 by linarith)).resolve_left (by omega)
    subst b
    have ha : a = 0 := by linarith
    subst a
    rfl
  · exact fun h => (nc _).mp h rfl
  · exact ⟨(1,1), by decide, by decide⟩
  · refine ⟨(6,1,4,4,0,0), (-6,0,-6,-6,3,1), by decide, by decide, ?_⟩
    intro x y h
    simp [linComb6] at h
    omega
