import OMAStatements.S_mo_466863
import Mathlib

/-!
Use one pole with scalar residue one. Its exponential is the identity,
so the multiplicative space has a point. Every additive representative
would have to be both one and zero.
-/

open OMA.S_mo_466863 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466863.main) := by
  intro H
  let A : Fin 1 → Mat 1 := fun _ => 1
  have hn : ∀ j, Nonresonant (A j) := by
    intro j a ha b hb k hk
    simp only [A, spectrum.one_eq, Set.mem_singleton_iff] at ha hb
    rw [ha, hb, sub_self] at hk
    exact_mod_cast hk.symm
  have he : localExponential (1 : Mat 1) = 1 := by
    unfold localExponential
    rw [← (Matrix.diagonal_one : (Matrix.diagonal fun _ : Fin 1 => (1 : ℂ)) = (1 : Mat 1)), ← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
    congr 1
    funext i
    change NormedSpace.exp ((2 * (Real.pi : ℂ) * Complex.I) * 1) = 1
    rw [mul_one, ← Complex.exp_eq_exp_ℂ, Complex.exp_two_pi_mul_I]
  obtain ⟨e⟩ := H 1 1 (by decide) (by decide) A hn
  have m : MultiplicativeTuples A := by
    refine ⟨fun _ => 1, fun j => ⟨1, ?_⟩, ?_⟩
    · simp [conjugate, A, he]
    · simp [List.ofFn_succ]
  have empty : ∀ x : AdditiveSpace A, False := by
    intro x
    refine Quot.inductionOn x ?_
    · intro b
      obtain ⟨g, hg⟩ := b.property.1 0
      have hb : (1 : Mat 1) = b.val 0 := by simpa only [conjugate, A, mul_one, Units.mul_inv] using hg
      have hz : b.val 0 = 0 := by simpa using b.property.2
      exact one_ne_zero (hb.trans hz)
  exact empty (e.symm (Quot.mk _ m))
