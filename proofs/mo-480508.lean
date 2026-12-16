import OMAStatements.S_mo_480508
import Mathlib

/-!
The vectorized identity is fixed by conjugation and has an integral coordinate retraction.
Both determinants have degree zero, ruling out stability above dimension one.
-/

open OMA.S_mo_480508 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_480508.main := by
  intro X K L _ _ ι O h0 h1 deg hd n hn g
  constructor
  · intro hs
    by_contra hne
    have hc : 1 < Fintype.card (Fin n × Fin n) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      nlinarith [show 2 ≤ n by omega]
    let a : Fin n := ⟨0, hn⟩
    let B : Matrix (Fin n × Fin n) (Fin 1) K := Matrix.of fun i _ =>
      if i.2 = i.1 then 1 else 0
    specialize hs 1 (by decide) hc B (fun _ => 1)
    have hdet : (fun x => (adjoint (g x)).det) = fun _ => 1 := by
      funext x
      unfold adjoint
      rw [det_kronecker, det_transpose, ← mul_pow, ← det_mul, Units.inv_mul, det_one, one_pow]
    rw [hdet, hd] at hs
    have hfix (x : X) : adjoint (g x) * B.map (ι x) = B.map (ι x) := by
      ext i j
      have hv : (fun k => B.map (ι x) k j) = vec (1 : Matrix (Fin n) (Fin n) (L x)) := by
        funext k
        by_cases e : k.2 = k.1 <;> simp [B, vec, Matrix.one_apply, e]
      change (adjoint (g x) *ᵥ (fun k => B.map (ι x) k j)) i =
        (fun k => B.map (ι x) k j) i
      rw [hv, adjoint, kronecker_mulVec_vec, transpose_transpose, Matrix.mul_one, Units.mul_inv]
    have bad := hs (by
      intro x
      let D : Matrix (Fin 1) (Fin n × Fin n) (L x) :=
        Matrix.of fun _ i => if i = (a, a) then 1 else 0
      refine ⟨B.map (ι x), D, ?_, ?_, ?_, ?_⟩
      · intro i j
        by_cases e : i.2 = i.1
        · simpa [B, e] using h1 x
        · simpa [B, e] using h0 x
      · intro i j
        change O x (if j = (a, a) then 1 else 0)
        split
        · exact h1 x
        · exact h0 x
      · ext i j
        rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (a, a) (Finset.mem_univ _)]
        · simp [D, B, Matrix.one_apply, Subsingleton.elim i j]
        · intro b _ hb
          simp [D, hb]
      · rw [hfix, Units.val_one, Matrix.mul_one])
    simp [hd] at bad
  · rintro rfl r hr hlt
    simp at hlt
    omega
