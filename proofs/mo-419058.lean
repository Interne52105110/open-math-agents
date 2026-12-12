import OMAStatements.S_mo_419058
import Mathlib

/-!
The image of one would generate the ideal. As a nonunit divisor of X it would be
associated to X, yet it must also divide the nonzero constant polynomial C X.
-/

open OMA.S_mo_419058 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419058.main) := by
  intro h
  obtain ⟨e⟩ := h ℚ
  let p := (e 1).val
  have divides : ∀ f : ℚ[X][X], f ∈ originIdeal ℚ → p ∣ f := by
    intro f hf
    obtain ⟨q,hq⟩ := e.surjective ⟨f,hf⟩
    refine ⟨q, ?_⟩
    have he := e.map_smul q (1 : ℚ[X][X])
    rw [smul_eq_mul, mul_one, hq] at he
    rw [mul_comm]
    exact congrArg Subtype.val he
  have hn : ¬ IsUnit p := by
    intro hp
    have hu := (hp.map (evalRingHom (0 : ℚ[X]))).map (evalRingHom (0 : ℚ))
    change IsUnit ((p.eval 0).eval 0) at hu
    exact hu.ne_zero (e 1).property
  have hx := divides X (by change ((X : ℚ[X][X]).eval 0).eval 0 = 0; simp)
  have hc := divides (C X) (by change ((C X : ℚ[X][X]).eval 0).eval 0 = 0; simp)
  have hd := ((irreducible_X.dvd_iff.mp hx).resolve_left hn).dvd.trans hc
  have hz := X_dvd_iff.mp hd
  rw [coeff_C_zero] at hz
  exact X_ne_zero hz
