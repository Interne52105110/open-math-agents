import OMAStatements.S_mo_281853
import Mathlib

/-!
Use orthogonal projection for the quotient. In three dimensions expand the
cross product identity and use the two normal coordinates as a linear equivalence.
-/

open OMA.S_mo_281853 in
theorem OMA.solution : type_of% @OMA.S_mo_281853.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n k L hk
    refine ⟨⟨(LinearEquiv.refl ℝ L).arrowCongr L.quotientEquivOrthogonal.toLinearEquiv⟩, ?_⟩
    have h := L.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, hk] at h
    rw [Module.finrank_linearMap, hk, show n - k = Module.finrank ℝ Lᗮ by omega]
  · intro K _ n t u a b ha hb
    have h : a = b := add_left_cancel (ha.trans hb.symm)
    subst b
    have e : (n : K) - t = a := by rw [← ha]; ring
    refine ⟨rfl, by rw [e], ?_⟩
    rw [Nat.cast_add, Nat.cast_one, ← ha]
    ring
  · intro T N ht hn ho
    let B := cross3 T N
    have bb : dot3 B B = 1 := by
      calc
        _ = dot3 T T * dot3 N N - dot3 T N ^ 2 := by simp [B, cross3, dot3]; ring
        _ = 1 := by simp [ht, hn, ho]
    have tb : dot3 T B = 0 := by simp [dot3, B, cross3]; ring
    have nb : dot3 N B = 0 := by simp [dot3, B, cross3]; ring
    have sym (u v) : dot3 u v = dot3 v u := by unfold dot3; ring
    have decomp (v) (hv : dot3 T v = 0) : v = dot3 v N • N + dot3 v B • B := by
      funext i
      have iden : dot3 v B * B i =
          v i * (dot3 T T * dot3 N N - dot3 T N ^ 2) -
          T i * (dot3 T v * dot3 N N - dot3 v N * dot3 T N) -
          N i * (dot3 v N * dot3 T T - dot3 T v * dot3 T N) := by
        fin_cases i <;> simp [dot3, B, cross3] <;> ring
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, iden, ht, hn, ho, hv]
      ring
    refine ⟨bb, tb, nb, decomp, ?_⟩
    let F : normalPlane T →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun v => ![dot3 v.val N, dot3 v.val B]
        map_add' := by
          intro u v
          funext i
          fin_cases i <;> simp [dot3] <;> ring
        map_smul' := by
          intro c v
          funext i
          fin_cases i <;> simp [dot3] <;> ring }
    refine ⟨LinearEquiv.ofBijective F ⟨?_, ?_⟩⟩
    · intro v w h
      have h₀ : dot3 v.val N = dot3 w.val N := congrFun h 0
      have h₁ : dot3 v.val B = dot3 w.val B := congrFun h 1
      apply Subtype.ext
      exact (decomp v.val v.property).trans (by rw [h₀, h₁]; exact (decomp w.val w.property).symm)
    · intro x
      have lin (u : Fin 3 → ℝ) :
          dot3 (x 0 • N + x 1 • B) u = x 0 * dot3 N u + x 1 * dot3 B u := by
        simp [dot3]
        ring
      have mem : dot3 T (x 0 • N + x 1 • B) = 0 := by
        rw [sym, lin, sym N T, sym B T, ho, tb]
        ring
      refine ⟨⟨_, mem⟩, ?_⟩
      funext i
      fin_cases i
      · change dot3 (x 0 • N + x 1 • B) N = x 0
        rw [lin, sym B N, nb, hn]
        ring
      · change dot3 (x 0 • N + x 1 • B) B = x 1
        rw [lin, nb, bb]
        ring
